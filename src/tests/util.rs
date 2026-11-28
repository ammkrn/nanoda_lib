use crate::util::{Config, CowStr, ExportFile, ExprPtr, LevelPtr, TcCtx};
use rand::distr::Alphanumeric;
use rand::rngs::ThreadRng;
use std::error::Error;
use std::path::{Path, PathBuf};

pub(crate) fn test_export_file<A>(
    config_path: Option<&Path>,
    f: impl FnOnce(&ExportFile) -> A,
) -> Result<A, Box<dyn Error>> {
    let (export_file, _) = test_get_export_file(config_path)?;
    Ok(f(&export_file))
}

pub(crate) fn test_get_export_file<'p>(config_path: Option<&Path>) -> Result<(ExportFile<'p>, Vec<String>), Box<dyn Error>> {
    let config_file = match config_path {
        None => Config {
            export_file_path: Some(PathBuf::from("test_resources/Empty/export")),
            use_stdin: false,
            permitted_axioms: Some(Vec::new()),
            unpermitted_axiom_hard_error: true,
            nat_extension: false,
            string_extension: false,
            pp_declars: None,
            pp_options: crate::pretty_printer::PpOptions::default(),
            unknown_pp_declar_hard_error: true,
            pp_output_path: None,
            pp_to_stdout: false,
            num_threads: 1,
            print_success_message: true,
            print_axioms: true,
            unsafe_permit_all_axioms: false,
            axioms_json_path: None,
            disk_arena_dir: None,
            stack_size_bytes: crate::util::default_stack_size_bytes()
        },
        Some(config_path) => Config::try_from(config_path)?,
    };
    config_file.to_export_file()
}

#[allow(dead_code)]
pub(crate) fn test_export_file_should_panic<A>(config_path: Option<&Path>, f: impl FnOnce(&ExportFile) -> A) {
    // If there's an IO issue with actually getting the export file, we don't want
    // `should_panic` test to succeed, so we actually want to return success in this case.
    match test_get_export_file(config_path) {
        Err(..) => {}
        Ok((export_file, _)) => {
            f(&export_file);
        }
    }
}

pub(crate) fn test_ctx<'p, A>(path: Option<&Path>, f: impl FnOnce(&mut TcCtx) -> A) -> Result<A, Box<dyn Error>> {
    test_export_file(path, |export_file| export_file.with_ctx(f))
}

impl<'t, 'p: 't> TcCtx<'t, 'p> {
    #[cfg(test)]
    pub(crate) fn level_n(&mut self, mut l: LevelPtr<'t>, n: u64) -> LevelPtr<'t> {
        for _ in 0..n {
            l = self.succ(l);
        }
        l
    }

    #[cfg(test)]
    #[allow(dead_code)]
    pub(crate) fn mk_succ_app(&mut self, n: usize) -> ExprPtr<'t> {
        let mut out = self.c_nat_zero().unwrap();
        let succ = self.c_nat_succ().unwrap();
        for _ in 0..n {
            out = self.mk_app(succ, out);
        }
        out
    }

    #[cfg(test)]
    pub(crate) fn param_quick(&mut self, s: &'static str) -> LevelPtr<'t> {
        let n = self.str1(&s);
        self.param(n)
    }
}

#[test]
fn check_empty() -> Result<(), Box<dyn Error>> {
    test_export_file(None, |export| {
        for declar in export.declars.values() {
            export.check_declar(declar);
        }
    })
}

#[test]
#[should_panic(expected = "infer_proj prop")]
fn check_proj_from_prop() {
    test_export_file_should_panic(
        Some(Path::new("test_resources/ProjFromProp/config.json")),
        |export| {
            for declar in export.declars.values() {
                export.check_declar(declar);
            }
        },
    )
}

#[test]
fn config_invalid_json_returns_error() {
    let error = Config::try_from(Path::new("test_resources/Config/invalid_json.json")).unwrap_err();
    let json_error = error.downcast_ref::<serde_json::Error>().expect("JSON parsing error");
    assert!(json_error.is_eof());
    assert!(json_error.line() > 0);
}

#[test]
fn config_invalid_option_type_returns_error() {
    let error = Config::try_from(Path::new("test_resources/Config/invalid_option_type.json")).unwrap_err();
    let json_error = error.downcast_ref::<serde_json::Error>().expect("JSON parsing error");
    assert!(json_error.is_data());
    assert!(json_error.line() > 0);
    assert!(json_error.column() > 0);
}

#[test]
fn config_valid_json_is_loaded() -> Result<(), Box<dyn Error>> {
    let config = Config::try_from(Path::new("test_resources/Config/valid.json"))?;
    assert!(config.use_stdin);
    assert!(config.export_file_path.is_none());
    assert_eq!(config.num_threads, 2);
    Ok(())
}

pub(crate) fn rand_string<'t>(rng: &mut ThreadRng, size: usize) -> CowStr<'t> {
    use rand::RngExt;
    let rand_string: String = rng.sample_iter(&Alphanumeric).take(size).map(char::from).collect();
    CowStr::Owned(rand_string)
}

#[test]
fn hash_test0() -> Result<(), Box<dyn Error>> {
    use crate::hash64;
    use num_bigint::BigRng010;
    test_export_file(None, |export| {
        let mut rng = rand::rng();
        export.with_ctx(|ctx| {
            for size in 0..100 {
                for _ in 0..100 {
                    let s = rand_string(&mut rng, size);
                    let (l, r) = (ctx.mk_string_lit_quick(s.clone()), ctx.mk_string_lit_quick(s));
                    assert_eq!(hash64!(l), hash64!(r));
                    assert_eq!(l, r)
                }
                for _ in 0..100 {
                    let s = rng.random_biguint(size as u64);
                    let (l, r) = (ctx.mk_nat_lit_quick(s.clone()), ctx.mk_nat_lit_quick(s));
                    assert_eq!(hash64!(l), hash64!(r));
                    assert_eq!(l, r)
                }
            }
        })
    })
}

#[test]
fn o02_disk_arena_dir_matches_ram_on_nonempty_export() -> Result<(), Box<dyn Error>> {
    struct TempDirGuard(PathBuf);
    impl Drop for TempDirGuard {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_nanos();
    let root = std::env::temp_dir().join(format!("nanoda_o02_nonempty_{}_{}", std::process::id(), nanos));
    std::fs::create_dir(&root)?;
    let _guard = TempDirGuard(root.clone());

    let exp_path = root.join("nonempty.export");
    // Valid NDJSON 3.1.0 with an axiom (`propext`), a definition (`idP : Prop -> Prop`),
    // and a theorem (`thmId : forall p : Prop, p -> p`).
    let ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"lean\":{\"version\":\"4.33.1\",\"githash\":\"819816b2e0a3bf405af45ae5c7af2491d8f5bee6\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"propext\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"idP\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
        "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"thmId\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"name\":3,\"type\":0,\"body\":0,\"binderInfo\":\"default\"}}\n",
        "{\"ie\":4,\"lam\":{\"name\":3,\"type\":0,\"body\":1,\"binderInfo\":\"default\"}}\n",
        "{\"ie\":5,\"forallE\":{\"name\":4,\"type\":1,\"body\":2,\"binderInfo\":\"default\"}}\n",
        "{\"ie\":6,\"forallE\":{\"name\":3,\"type\":0,\"body\":5,\"binderInfo\":\"default\"}}\n",
        "{\"ie\":7,\"lam\":{\"name\":4,\"type\":1,\"body\":1,\"binderInfo\":\"default\"}}\n",
        "{\"ie\":8,\"lam\":{\"name\":3,\"type\":0,\"body\":7,\"binderInfo\":\"default\"}}\n",
        "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n",
        "{\"def\":{\"name\":2,\"levelParams\":[],\"type\":3,\"value\":4,\"hints\":{\"regular\":1},\"safety\":\"safe\",\"all\":[2]}}\n",
        "{\"thm\":{\"name\":5,\"levelParams\":[],\"type\":6,\"value\":8,\"all\":[5]}}\n"
    );
    std::fs::write(&exp_path, ndjson)?;

    let mk_cfg = |arena: Option<PathBuf>| Config {
        export_file_path: Some(exp_path.clone()),
        use_stdin: false,
        permitted_axioms: Some(vec!["propext".to_owned()]),
        unpermitted_axiom_hard_error: true,
        nat_extension: false,
        string_extension: false,
        pp_declars: None,
        pp_options: crate::pretty_printer::PpOptions::default(),
        unknown_pp_declar_hard_error: true,
        pp_output_path: None,
        pp_to_stdout: false,
        num_threads: 1,
        print_success_message: true,
        print_axioms: true,
        unsafe_permit_all_axioms: false,
        axioms_json_path: None,
        disk_arena_dir: arena,
        stack_size_bytes: crate::util::default_stack_size_bytes(),
    };

    let (ram_ef, ram_skip) = mk_cfg(None).to_export_file()?;
    assert!(ram_skip.is_empty());
    assert!(!ram_ef.is_disk_arena());
    assert_eq!(ram_ef.disk_arena_bytes(), 0);
    ram_ef.check_all_declars();

    let arena_dir = root.join("arena");
    let (disk_ef, disk_skip) = mk_cfg(Some(arena_dir.clone())).to_export_file()?;
    assert!(disk_skip.is_empty());
    assert!(disk_ef.is_disk_arena());
    assert!(disk_ef.disk_arena_bytes() > 0);
    disk_ef.check_all_declars();

    assert_eq!(ram_ef.declars.len(), 3);
    assert_eq!(disk_ef.declars.len(), ram_ef.declars.len());
    assert_eq!(disk_ef.unique_expr_count(), ram_ef.unique_expr_count());
    assert_eq!(disk_ef.exported_axiom_components(), ram_ef.exported_axiom_components());
    assert_eq!(disk_ef.theorem_unfolds(), ram_ef.theorem_unfolds());

    drop(disk_ef);
    assert!(!arena_dir.exists(), "Disk::drop should remove created arena directory cleanly");
    Ok(())
}
