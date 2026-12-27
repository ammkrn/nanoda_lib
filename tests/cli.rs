//! End-to-end tests for the exit status and output of `nanoda_bin`.
use std::process::{Command, Output};

fn run_checker(config_path: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_nanoda_bin")).arg(config_path).output().expect("failed to run nanoda_bin")
}

/// `theorem imp_self : ∀ (P : Prop), P → P := fun P p => (fun (x : P) => x) p`
#[test]
fn accepts_well_typed_application() {
    let out = run_checker("test_resources/AppTypeMismatch/valid_config.json");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{}", stderr);
    assert_eq!(String::from_utf8_lossy(&out.stdout), "Checked 1 declarations with no errors\n");
}

/// The same theorem, but the lambda is applied to `P : Prop` instead of `p : P`. The type of the
/// application is still `P`, so only the check of the argument can reject this declaration.
#[test]
fn rejects_ill_typed_application_with_error_status() {
    let out = run_checker("test_resources/AppTypeMismatch/config.json");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{}", stderr);
    assert!(out.stdout.is_empty(), "{}", String::from_utf8_lossy(&out.stdout));
    assert!(stderr.contains("imp_self"), "{}", stderr);
}
