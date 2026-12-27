//! End-to-end tests for the exit status and output of `nanoda_bin`.
use std::process::{Command, Output};

fn run_checker(config_path: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_nanoda_bin")).arg(config_path).output().expect("failed to run nanoda_bin")
}

/// `theorem imp_self : ∀ (P : Prop), P → P := fun P p => (fun (x : P) => x) p`
#[test]
fn accepts_well_typed_application() {
    let out = run_checker("test_resources/AppTypeMismatch/valid_config.json");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(String::from_utf8_lossy(&out.stderr), "");
    assert_eq!(out.status.code(), Some(0));
    // The pretty printed theorem comes first.
    assert!(stdout.contains("imp_self"), "{}", stdout);
    assert!(stdout.ends_with("Checked 1 declarations with no errors\n"), "{}", stdout);
}

/// The same theorem, but the lambda is applied to `P : Prop` instead of `p : P`. The type of the
/// application is still `P`, so only the check of the argument can reject this declaration.
#[test]
fn rejects_ill_typed_application_with_error_status() {
    let out = run_checker("test_resources/AppTypeMismatch/config.json");
    assert_eq!(
        String::from_utf8_lossy(&out.stderr),
        "Error: declaration \"imp_self\" was rejected: \
         argument 1 of an application does not have the type expected by the function\n\n\
         run with `-h` or `--help` for help\n"
    );
    assert_eq!(out.status.code(), Some(1));
    // Neither the success message nor the pretty printed theorem.
    assert_eq!(String::from_utf8_lossy(&out.stdout), "");
}
