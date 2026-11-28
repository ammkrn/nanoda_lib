use nanoda_lib::util::Config;
use std::error::Error;
use std::path::Path;

fn main() -> Result<(), MainError> {
    let mut args = std::env::args();
    let _ = args.next();
    let out = match args.next().as_ref() {
        None => Err(Box::from("This program expects a path to a configuration file.".to_string())),
        Some(p) if p == "-h" || p == "--help" => return Ok(println!("{}", HELP_LONG)),
        Some(p) => use_config(&Path::new(p)),
    }
    .map_err(|e| MainError(e))?;

    if let Some(msg) = out {
        println!("{}", msg);
    }
    Ok(())
}

fn paths_may_alias(a: &Path, b: &Path) -> bool {
    if a == b {
        return true;
    }
    match (std::fs::canonicalize(a), std::fs::canonicalize(b)) {
        (Ok(ca), Ok(cb)) => ca == cb,
        _ => false,
    }
}

fn validate_axioms_json_path(out_path: &Path, config_path: &Path, cfg: &Config) -> Result<(), Box<dyn Error>> {
    if out_path.is_dir() {
        return Err(Box::from(format!("axioms_json_path points to a directory: {:?}", out_path)));
    }
    if paths_may_alias(out_path, config_path) {
        return Err(Box::from("axioms_json_path must not alias the configuration file"));
    }
    if let Some(exp) = cfg.export_file_path.as_ref() {
        if paths_may_alias(out_path, exp) {
            return Err(Box::from("axioms_json_path must not alias export_file_path"));
        }
    }
    if let Some(pp) = cfg.pp_output_path.as_ref() {
        if paths_may_alias(out_path, pp) {
            return Err(Box::from("axioms_json_path must not alias pp_output_path"));
        }
    }
    Ok(())
}

fn write_json_atomic(out_path: &Path, payload: &serde_json::Value) -> Result<(), Box<dyn Error>> {
    use std::io::Write;
    let parent = out_path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
    let stem = out_path.file_name().and_then(|s| s.to_str()).unwrap_or("axioms");
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp_path = parent.join(format!(".{stem}.tmp.{}.{nanos}", std::process::id()));
    let mut f = std::fs::OpenOptions::new().create_new(true).write(true).open(&tmp_path)?;
    let serialized = serde_json::to_string_pretty(payload)?;
    if let Err(e) = f.write_all(serialized.as_bytes()).and_then(|_| f.write_all(b"\n")).and_then(|_| f.sync_all()) {
        drop(f);
        let _ = std::fs::remove_file(&tmp_path);
        return Err(Box::from(e));
    }
    drop(f);
    if let Err(e) = std::fs::rename(&tmp_path, out_path) {
        let _ = std::fs::remove_file(&tmp_path);
        return Err(Box::from(e));
    }
    Ok(())
}

// Returns an optional success message.
fn use_config(config_path: &Path) -> Result<Option<String>, Box<dyn Error>> {
    let cfg = Config::try_from(config_path)?;
    if let Some(json_path) = cfg.axioms_json_path.as_ref() {
        validate_axioms_json_path(json_path, config_path, &cfg)?;
    }
    // Make sure the target pretty printer destination is accessible before doing any real work.
    let mut pp_destination = cfg.get_pp_destination()?;
    let (export_file, skipped_axioms) = cfg.to_export_file()?;
    // Check the environment
    export_file.check_all_declars();
    // Pretty print and flush before building receipts
    let pp_errs = export_file.pp_selected_declars(pp_destination.as_mut());
    let exported_axioms = export_file.exported_axiom_names();
    let exported_axiom_components = export_file.exported_axiom_components();
    if export_file.config.print_axioms && pp_destination.is_none() {
        println!("Exported axioms: {:?}", exported_axioms);
    }
    if std::env::var_os("NANODA_REPORT_STATS").is_some() {
        eprintln!(
            "NANODA_STATS declars={} unique_exprs={} disk_arena={} disk_arena_bytes={} theorem_unfolds={}",
            export_file.declars.len(),
            export_file.unique_expr_count(),
            export_file.is_disk_arena(),
            export_file.disk_arena_bytes(),
            export_file.theorem_unfolds(),
        );
    }
    if let Some(json_path) = export_file.config.axioms_json_path.as_ref() {
        let payload = serde_json::json!({
            "nanoda_version": env!("CARGO_PKG_VERSION"),
            "declarations_checked": export_file.declars.len(),
            "unique_exprs": export_file.unique_expr_count(),
            "disk_arena_enabled": export_file.is_disk_arena(),
            "disk_arena_bytes": export_file.disk_arena_bytes(),
            "theorem_unfolds": export_file.theorem_unfolds(),
            "exported_axioms": exported_axioms,
            "exported_axiom_components": exported_axiom_components,
            "skipped_axioms": skipped_axioms,
            "permitted_axioms": export_file.config.permitted_axioms,
            "unsafe_permit_all_axioms": export_file.config.unsafe_permit_all_axioms,
            "pretty_printer_errors": pp_errs.len(),
        });
        write_json_atomic(json_path, &payload)?;
    }
    if export_file.config.print_success_message {
        if pp_errs.is_empty() {
            if skipped_axioms.is_empty() {
                Ok(Some(format!("Checked {} declarations with no errors", export_file.declars.len())))
            } else {
                Ok(Some(format!("Checked {} declarations with no errors, skipping exported but unpermitted axioms {:?}",
                export_file.declars.len(), skipped_axioms)))
            }
        } else {
            Ok(Some(format!(
                "Checked {} declarations with no typechecker errors, {} pretty printer errors: {:#?}",
                export_file.declars.len(),
                pp_errs.len(),
                pp_errs
            )))
        }
    } else if skipped_axioms.is_empty() {
        Ok(None)
    } else {
        Ok(Some(format!("Skipped exported but unpermitted axioms {:?}", skipped_axioms)))
    }
}

struct MainError(Box<dyn Error>);

impl std::fmt::Debug for MainError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "{}\n\n{}", self.0, HELP_SHORT) }
}

const HELP_SHORT: &str = "run with `-h` or `--help` for help";
const HELP_LONG: &str = concat!(
    "nanoda_bin",
    " ",
    env!("CARGO_PKG_VERSION"),
    "\n\n",
    env!("CARGO_PKG_DESCRIPTION"),
    "\n\n",
    "get more help at ",
    env!("CARGO_PKG_REPOSITORY"),
    "\n\n",
    include_str!("../README.md")
);
