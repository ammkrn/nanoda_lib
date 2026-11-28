//! File-backed interning for the permanent expression DAG.
//!
//! Identical expressions receive one 31-bit index. A hash match always invokes
//! full `Expr` structural equality.
//!
//! Storage-integrity boundary:
//! - On Windows, each backing file is created exclusively (`create_new(true)`)
//!   with `share_mode(0)` so external processes cannot open or truncate it
//!   while mapped.
//! - On Unix/POSIX, the arena directory is created exclusively with mode `0700`,
//!   every backing file is created exclusively (`O_CREAT | O_EXCL`) with mode
//!   `0600`, and each backing file is unlinked from the filesystem namespace
//!   immediately after `mmap` succeeds while the open `File` descriptor keeps
//!   the inode alive for the lifetime of the mapping.
//! - `Drop` unmaps and closes all handles before removing created backing files
//!   and the empty arena directory (never recursive deletion).

use crate::expr::Expr;
use crate::util::{new_unique_index_set, UniqueIndexSet};
use memmap2::{MmapMut, MmapOptions};
use std::fs::{File, OpenOptions};
use std::io;
use std::marker::PhantomData;
use std::path::{Path, PathBuf};

/// Maximum number of expressions addressable by nanoda's 31-bit `ExprPtr`.
pub const MAX_DISK_EXPRS: usize = 1 << 31;

#[derive(Debug)]
struct Region {
    map: MmapMut,
    _file: File,
    path: PathBuf,
    len_bytes: u64,
    unlinked: bool,
}

impl Region {
    fn create(path: &Path, n: usize) -> io::Result<Self> {
        let len_bytes = u64::try_from(n)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "arena region size overflow"))?;
        let mut opts = OpenOptions::new();
        opts.create_new(true).read(true).write(true);
        #[cfg(windows)]
        {
            use std::os::windows::fs::OpenOptionsExt;
            opts.share_mode(0);
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.mode(0o600);
        }
        let file = opts.open(path)?;
        if let Err(e) = file.set_len(len_bytes) {
            drop(file);
            let _ = std::fs::remove_file(path);
            return Err(e);
        }
        // SAFETY: `file` was exclusively created, sized to `n` bytes, and stays open
        // for the entire lifetime of `map`. On Windows `share_mode(0)` denies external
        // access; on Unix the path is unlinked immediately below so no external opener
        // can obtain a descriptor to mutate or truncate the backing inode.
        let map = match unsafe { MmapOptions::new().len(n).map_mut(&file) } {
            Ok(m) => m,
            Err(e) => {
                drop(file);
                let _ = std::fs::remove_file(path);
                return Err(e);
            }
        };
        #[cfg(unix)]
        let unlinked = {
            std::fs::remove_file(path)?;
            true
        };
        #[cfg(not(unix))]
        let unlinked = false;

        Ok(Self { map, _file: file, path: path.to_path_buf(), len_bytes, unlinked })
    }
}

const BITS: usize = 18;
const NODES: usize = 1 << BITS;

#[derive(Debug)]
struct DiskBacking {
    dir: PathBuf,
    files: Vec<Region>,
    table: Option<Region>,
}

impl Drop for DiskBacking {
    fn drop(&mut self) {
        let mut paths_to_remove: Vec<PathBuf> = Vec::new();
        if let Some(table) = self.table.take() {
            if !table.unlinked {
                paths_to_remove.push(table.path.clone());
            }
            drop(table);
        }
        for region in self.files.drain(..) {
            if !region.unlinked {
                paths_to_remove.push(region.path.clone());
            }
            drop(region);
        }
        for p in paths_to_remove {
            let _ = std::fs::remove_file(p);
        }
        let _ = std::fs::remove_dir(&self.dir);
    }
}

#[derive(Debug)]
pub struct Disk<'a> {
    backing: DiskBacking,
    slots: usize,
    len: usize,
    phantom: PhantomData<Expr<'a>>,
}

impl<'a> Disk<'a> {
    pub fn new(dir: &Path) -> io::Result<Self> {
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            std::fs::DirBuilder::new().mode(0o700).create(dir)?;
        }
        #[cfg(not(unix))]
        {
            std::fs::create_dir(dir)?;
        }
        let slots = 1usize << 17;
        let table_path = dir.join(format!("hash-{slots}"));
        let table = match Region::create(&table_path, slots * 8) {
            Ok(t) => t,
            Err(e) => {
                let _ = std::fs::remove_dir(dir);
                return Err(e);
            }
        };
        Ok(Self {
            backing: DiskBacking { dir: dir.to_path_buf(), files: Vec::new(), table: Some(table) },
            slots,
            len: 0,
            phantom: PhantomData,
        })
    }

    pub fn mapped_bytes(&self) -> u64 {
        let table_bytes = self.backing.table.as_ref().map_or(0, |t| t.len_bytes);
        let slab_bytes: u64 = self.backing.files.iter().map(|r| r.len_bytes).sum();
        table_bytes.saturating_add(slab_bytes)
    }

    fn at(&self, i: usize) -> Option<&Expr<'a>> {
        if i >= self.len {
            return None;
        }
        let p = self.backing.files[i >> BITS].map.as_ptr().cast::<Expr<'a>>();
        // SAFETY: `mmap` page-aligns each slab (`align_of::<Expr>() <= 4096`), and
        // every index `< self.len` was initialized via `ptr::write` before `len` advanced.
        Some(unsafe { &*p.add(i & (NODES - 1)) })
    }

    fn slot_read(&self, k: usize) -> u64 {
        let table = self.backing.table.as_ref().expect("disk arena hash table missing");
        // SAFETY: `table` has `self.slots` aligned `u64` entries and `k < self.slots`.
        unsafe { *table.map.as_ptr().cast::<u64>().add(k) }
    }

    fn slot_write(&mut self, k: usize, v: u64) {
        let table = self.backing.table.as_mut().expect("disk arena hash table missing");
        // SAFETY: `table` has `self.slots` aligned `u64` entries and `k < self.slots`.
        unsafe { table.map.as_mut_ptr().cast::<u64>().add(k).write(v) }
    }

    fn entry(h: u64, i: usize) -> u64 {
        (h & 0xffff_ffff_0000_0000) | (i + 1) as u64
    }

    fn locate(&self, e: &Expr<'a>) -> Result<usize, usize> {
        let h = e.get_hash();
        let mut k = h as usize & (self.slots - 1);
        loop {
            let slot = self.slot_read(k);
            if slot == 0 {
                return Err(k);
            }
            let i = (slot as u32 as usize) - 1;
            if (slot >> 32) == (h >> 32) && self.at(i).expect("corrupt arena index") == e {
                return Ok(i);
            }
            k = (k + 1) & (self.slots - 1);
        }
    }

    fn grow(&mut self) -> io::Result<()> {
        let old = self.slots;
        let n = old
            .checked_mul(2)
            .ok_or_else(|| io::Error::new(io::ErrorKind::OutOfMemory, "disk arena hash table slot overflow"))?;
        let n_bytes = n
            .checked_mul(8)
            .ok_or_else(|| io::Error::new(io::ErrorKind::OutOfMemory, "disk arena hash table byte overflow"))?;
        let replacement = Region::create(&self.backing.dir.join(format!("hash-{n}")), n_bytes)?;
        let prev = self.backing.table.replace(replacement);
        self.slots = n;
        for i in 0..self.len {
            let h = self.at(i).expect("corrupt arena index").get_hash();
            let mut k = h as usize & (n - 1);
            while self.slot_read(k) != 0 {
                k = (k + 1) & (n - 1);
            }
            self.slot_write(k, Self::entry(h, i));
        }
        if let Some(old_region) = prev {
            let old_path = old_region.path.clone();
            let was_unlinked = old_region.unlinked;
            drop(old_region);
            if !was_unlinked {
                let _ = std::fs::remove_file(old_path);
            }
        }
        Ok(())
    }

    pub fn try_insert(&mut self, e: Expr<'a>) -> io::Result<(usize, bool)> {
        if self.len.saturating_mul(10) >= self.slots.saturating_mul(7) {
            self.grow()?;
        }
        match self.locate(&e) {
            Ok(i) => Ok((i, false)),
            Err(k) => {
                let i = self.len;
                if i >= MAX_DISK_EXPRS {
                    return Err(io::Error::new(
                        io::ErrorKind::Other,
                        format!("file-backed expression arena exceeded 31-bit limit ({MAX_DISK_EXPRS})"),
                    ));
                }
                if (i & (NODES - 1)) == 0 {
                    let slab_bytes = NODES
                        .checked_mul(std::mem::size_of::<Expr<'a>>())
                        .ok_or_else(|| io::Error::new(io::ErrorKind::OutOfMemory, "slab byte size overflow"))?;
                    let name = self.backing.dir.join(format!("expr-{}", self.backing.files.len()));
                    self.backing.files.push(Region::create(&name, slab_bytes)?);
                }
                let p = self.backing.files[i >> BITS].map.as_mut_ptr().cast::<Expr<'a>>();
                // SAFETY: slab holds `NODES` aligned `Expr` slots; index `i & (NODES-1)` is in bounds.
                unsafe { p.add(i & (NODES - 1)).write(e) };
                self.len += 1;
                self.slot_write(k, Self::entry(e.get_hash(), i));
                Ok((i, true))
            }
        }
    }
}

#[derive(Debug)]
pub enum ExprStore<'a> {
    Mem(UniqueIndexSet<Expr<'a>>),
    File(Box<Disk<'a>>),
}

impl<'a> ExprStore<'a> {
    pub(crate) fn memory() -> Self {
        Self::Mem(new_unique_index_set())
    }

    pub fn is_file_backed(&self) -> bool {
        matches!(self, Self::File(_))
    }

    pub fn mapped_bytes(&self) -> u64 {
        match self {
            Self::Mem(_) => 0,
            Self::File(d) => d.mapped_bytes(),
        }
    }

    pub fn len(&self) -> usize {
        match self {
            Self::Mem(m) => m.len(),
            Self::File(d) => d.len,
        }
    }

    pub fn get_index(&self, i: usize) -> Option<&Expr<'a>> {
        match self {
            Self::Mem(m) => m.get_index(i),
            Self::File(d) => d.at(i),
        }
    }

    pub fn get_index_of(&self, x: &Expr<'a>) -> Option<usize> {
        match self {
            Self::Mem(m) => m.get_index_of(x),
            Self::File(d) => d.locate(x).ok(),
        }
    }

    pub fn try_insert_full(&mut self, x: Expr<'a>) -> io::Result<(usize, bool)> {
        match self {
            Self::Mem(m) => Ok(m.insert_full(x)),
            Self::File(d) => d.try_insert(x),
        }
    }

    pub fn insert_full(&mut self, x: Expr<'a>) -> (usize, bool) {
        match self {
            Self::Mem(m) => m.insert_full(x),
            Self::File(d) => d.try_insert(x).expect("extend file-backed expression arena"),
        }
    }
}
