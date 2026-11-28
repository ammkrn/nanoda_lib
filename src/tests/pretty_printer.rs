use crate::expr::BinderStyle::{self, Default, Implicit};
use crate::tests::util::test_get_export_file;
use std::error::Error;

fn render_binders(is_pi: bool, binders: &[(&'static str, u64, BinderStyle)]) -> Result<String, Box<dyn Error>> {
    let (mut export, _) = test_get_export_file(None)?;
    export.config.pp_options.proofs = true;
    Ok(export.with_ctx(|ctx| {
        let mut body = ctx.mk_sort(ctx.zero());
        for &(name, level, style) in binders.iter().rev() {
            let name = ctx.str1(name);
            let level = ctx.level_n(ctx.zero(), level);
            let ty = ctx.mk_sort(level);
            body = if is_pi { ctx.mk_pi(name, style, ty, body) } else { ctx.mk_lambda(name, style, ty, body) };
        }
        ctx.with_pp(|pp| pp.pp_expr(body))
    }))
}

#[test]
fn forall_does_not_group_nonconsecutive_types() -> Result<(), Box<dyn Error>> {
    let actual =
        render_binders(true, &[("a", 1, Implicit), ("b", 0, Implicit), ("c", 1, Implicit), ("d", 1, Implicit)])?;
    assert_eq!(actual, "forall {a : Type 0} {b : Prop} {c d : Type 0}, Prop");
    Ok(())
}

#[test]
fn lambda_does_not_group_nonconsecutive_types() -> Result<(), Box<dyn Error>> {
    let actual = render_binders(false, &[("a", 1, Default), ("b", 0, Default), ("c", 1, Default), ("d", 1, Default)])?;
    assert_eq!(actual, "fun (a : Type 0) (b : Prop) (c d : Type 0) => Prop");
    Ok(())
}

#[test]
fn forall_does_not_group_nonconsecutive_styles() -> Result<(), Box<dyn Error>> {
    use crate::expr::BinderStyle::StrictImplicit;
    let actual =
        render_binders(true, &[("a", 1, Implicit), ("b", 1, StrictImplicit), ("c", 1, Implicit), ("d", 1, Implicit)])?;
    assert_eq!(actual, "forall {a : Type 0} {{b : Type 0}} {c d : Type 0}, Prop");
    Ok(())
}

#[test]
fn lambda_does_not_group_nonconsecutive_styles() -> Result<(), Box<dyn Error>> {
    let actual = render_binders(false, &[("a", 1, Default), ("b", 1, Implicit), ("c", 1, Default), ("d", 1, Default)])?;
    assert_eq!(actual, "fun (a : Type 0) {b : Type 0} (c d : Type 0) => Prop");
    Ok(())
}

fn make_single_axiom_export(ax_name: &str) -> String {
    format!(
        "{{\"meta\":{{\"format\":{{\"version\":\"3.1.0\"}},\"exporter\":{{\"name\":\"lean4export\",\"version\":\"3.1.0\"}},\"lean\":{{\"version\":\"4.33.1\",\"githash\":\"819816b2e0a3bf405af45ae5c7af2491d8f5bee6\"}}}}}}\n{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{ax_name}\"}}}}\n{{\"ie\":0,\"sort\":0}}\n{{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n"
    )
}

#[test]
fn w2_1_no_unable_to_print_axioms_when_pp_disabled() -> Result<(), Box<dyn Error>> {
    use crate::util::{Config, NameComponent};
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_nanos();
    let dir = std::env::temp_dir().join(format!("nanoda_w2_1_nopp_{}_{}", std::process::id(), nanos));
    std::fs::create_dir(&dir)?;
    let exp_path = dir.join("propext.export");
    std::fs::write(&exp_path, make_single_axiom_export("propext"))?;
    let cfg = Config {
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
        disk_arena_dir: None,
        stack_size_bytes: crate::util::default_stack_size_bytes(),
    };
    let res = cfg.to_export_file();
    let _ = std::fs::remove_file(&exp_path);
    let _ = std::fs::remove_dir(&dir);
    let (export_file, skipped) = res?;
    assert!(skipped.is_empty());
    export_file.check_all_declars();
    let pp_errs = export_file.pp_selected_declars(None);
    assert!(pp_errs.is_empty(), "expected 0 pp_errs, got {pp_errs:?}");
    assert_eq!(export_file.exported_axiom_names(), vec!["propext".to_owned()]);
    assert_eq!(export_file.exported_axiom_components(), vec![vec![NameComponent::Str("propext".to_owned())]]);
    Ok(())
}

#[test]
fn w2_1_pp_to_file_flushes_nonempty_axioms() -> Result<(), Box<dyn Error>> {
    use crate::util::Config;
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_nanos();
    let dir = std::env::temp_dir().join(format!("nanoda_w2_1_file_{}_{}", std::process::id(), nanos));
    std::fs::create_dir(&dir)?;
    let exp_path = dir.join("propext.export");
    let pp_path = dir.join("pp_out.txt");
    std::fs::write(&exp_path, make_single_axiom_export("propext"))?;
    let cfg = Config {
        export_file_path: Some(exp_path.clone()),
        use_stdin: false,
        permitted_axioms: Some(vec!["propext".to_owned()]),
        unpermitted_axiom_hard_error: true,
        nat_extension: false,
        string_extension: false,
        pp_declars: None,
        pp_options: crate::pretty_printer::PpOptions::default(),
        unknown_pp_declar_hard_error: true,
        pp_output_path: Some(pp_path.clone()),
        pp_to_stdout: false,
        num_threads: 1,
        print_success_message: true,
        print_axioms: true,
        unsafe_permit_all_axioms: false,
        axioms_json_path: None,
        disk_arena_dir: None,
        stack_size_bytes: crate::util::default_stack_size_bytes(),
    };
    let mut dest = cfg.get_pp_destination()?;
    let (export_file, skipped) = cfg.to_export_file()?;
    assert!(skipped.is_empty());
    export_file.check_all_declars();
    let pp_errs = export_file.pp_selected_declars(dest.as_mut());
    assert!(pp_errs.is_empty(), "expected 0 pp_errs, got {pp_errs:?}");
    let contents = std::fs::read_to_string(&pp_path)?;
    drop(dest);
    let _ = std::fs::remove_file(&pp_path);
    let _ = std::fs::remove_file(&exp_path);
    let _ = std::fs::remove_dir(&dir);
    assert!(contents.contains("propext"), "flushed pp output missing propext: {contents:?}");
    Ok(())
}

#[test]
fn b3_single_component_dotted_axiom_rejected() -> Result<(), Box<dyn Error>> {
    use crate::util::Config;
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_nanos();
    let dir = std::env::temp_dir().join(format!("nanoda_b3_spoof_{}_{}", std::process::id(), nanos));
    std::fs::create_dir(&dir)?;
    let exp_path = dir.join("spoof.export");
    // Single-component name `«Quot.sound»` must NOT match two-component `Quot.sound`!
    std::fs::write(&exp_path, make_single_axiom_export("Quot.sound"))?;
    let cfg = Config {
        export_file_path: Some(exp_path.clone()),
        use_stdin: false,
        permitted_axioms: Some(vec!["Quot.sound".to_owned()]),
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
        stack_size_bytes: crate::util::default_stack_size_bytes(),
    };
    let res = cfg.to_export_file();
    let _ = std::fs::remove_file(&exp_path);
    let _ = std::fs::remove_dir(&dir);
    let err = res.err().expect("expected single-component «Quot.sound» to be rejected");
    assert!(err.to_string().contains("unpermitted axiom"), "unexpected error: {err}");
    Ok(())
}
