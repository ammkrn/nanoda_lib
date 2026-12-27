//! Tests for the errors returned by the `try_check_*` functions.
use crate::parser::parse_export_file;
use crate::tc::{CheckError, CheckErrorKind, CheckErrorKind::*};
use crate::util::{Config, ExportFile};
use serde_json::{json, Value};

/// The names `P`, `p`, `x` (1 to 3) and the expressions used below.
const COMMON: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"","version":"4.27.0"}}}
{"in":1,"str":{"pre":0,"str":"P"}}
{"in":2,"str":{"pre":0,"str":"p"}}
{"in":3,"str":{"pre":0,"str":"x"}}
{"ie":0,"sort":0}
{"ie":1,"bvar":0}
{"ie":2,"bvar":1}
{"ie":3,"bvar":2}
{"ie":4,"forallE":{"binderInfo":"default","name":2,"type":1,"body":2}}
{"ie":5,"forallE":{"binderInfo":"default","name":1,"type":0,"body":4}}
{"ie":6,"lam":{"binderInfo":"default","name":3,"type":2,"body":1}}
{"ie":7,"app":{"fn":6,"arg":1}}
{"ie":8,"lam":{"binderInfo":"default","name":2,"type":1,"body":7}}
{"ie":9,"lam":{"binderInfo":"default","name":1,"type":0,"body":8}}
{"ie":10,"app":{"fn":6,"arg":2}}
{"ie":11,"lam":{"binderInfo":"default","name":2,"type":1,"body":10}}
{"ie":12,"lam":{"binderInfo":"default","name":1,"type":0,"body":11}}
{"ie":13,"lam":{"binderInfo":"default","name":3,"type":3,"body":2}}
{"ie":14,"lam":{"binderInfo":"default","name":3,"type":2,"body":13}}
{"ie":15,"app":{"fn":14,"arg":1}}
{"ie":16,"app":{"fn":15,"arg":2}}
{"ie":17,"lam":{"binderInfo":"default","name":2,"type":1,"body":16}}
{"ie":18,"lam":{"binderInfo":"default","name":1,"type":0,"body":17}}
{"ie":19,"letE":{"name":3,"type":2,"value":1,"body":2,"nondep":false}}
{"ie":20,"lam":{"binderInfo":"default","name":2,"type":1,"body":19}}
{"ie":21,"lam":{"binderInfo":"default","name":1,"type":0,"body":20}}
{"ie":22,"letE":{"name":3,"type":2,"value":2,"body":2,"nondep":false}}
{"ie":23,"lam":{"binderInfo":"default","name":2,"type":1,"body":22}}
{"ie":24,"lam":{"binderInfo":"default","name":1,"type":0,"body":23}}
{"ie":25,"lam":{"binderInfo":"default","name":2,"type":1,"body":2}}
{"ie":26,"lam":{"binderInfo":"default","name":1,"type":0,"body":25}}
{"ie":27,"app":{"fn":1,"arg":1}}
{"ie":28,"lam":{"binderInfo":"default","name":2,"type":1,"body":27}}
{"ie":29,"lam":{"binderInfo":"default","name":1,"type":0,"body":28}}
{"ie":30,"lam":{"binderInfo":"default","name":3,"type":2,"body":3}}
{"ie":31,"app":{"fn":30,"arg":2}}
{"ie":32,"forallE":{"binderInfo":"default","name":2,"type":1,"body":31}}
{"ie":33,"forallE":{"binderInfo":"default","name":1,"type":0,"body":32}}
"#;

const PROP: u32 = 0;
/// `∀ (P : Prop), P → P`
const IMP_SELF: u32 = 5;
/// `fun P p => (fun (x : P) => x) p`
const VALID_APP: u32 = 9;
/// `fun P p => (fun (x : P) => x) P`
const BAD_ARG: u32 = 12;
/// `fun P p => (fun (x y : P) => x) p P`
const BAD_SECOND_ARG: u32 = 18;
/// `fun P p => let x : P := p; p`
const VALID_LET: u32 = 21;
/// `fun P p => let x : P := P; p`
const BAD_LET: u32 = 24;
/// `fun P p => P`
const BAD_VALUE: u32 = 26;
/// `fun P p => p p`
const NOT_A_FUNCTION: u32 = 29;
/// `∀ (P : Prop) (p : P), (fun (x : P) => P) P`
const BAD_TYPE: u32 = 33;

fn parse(num_threads: usize, records: &[Value]) -> ExportFile<'static> {
    let config = json!({"use_stdin": true, "permitted_axioms": [], "num_threads": num_threads});
    let config = serde_json::from_value::<Config>(config).unwrap();
    let mut export = COMMON.to_string();
    for record in records {
        export.push_str(&record.to_string());
        export.push('\n');
    }
    parse_export_file(export.as_bytes(), config).unwrap().0
}

/// An export with a theorem for each `(name, type, value)`.
fn theorems(num_threads: usize, items: &[(&str, u32, u32)]) -> ExportFile<'static> {
    let mut records = Vec::new();
    for (i, (name, ty, value)) in items.iter().enumerate() {
        let name_idx = i + 4;
        records.push(json!({"in": name_idx, "str": {"pre": 0, "str": name}}));
        records.push(json!({"thm": {"name": name_idx, "levelParams": [], "type": ty, "value": value}}));
    }
    parse(num_threads, &records)
}

fn rejected(name: &str, kind: CheckErrorKind) -> Result<(), CheckError> {
    Err(CheckError { declar_name: name.to_string(), kind })
}

fn try_check_first(export: &ExportFile) -> Result<(), CheckError> {
    export.try_check_declar(export.declars.values().next().unwrap())
}

#[test]
fn valid_declarations_are_accepted() {
    for num_threads in [0, 1, 2, 8] {
        let export = theorems(num_threads, &[("app", IMP_SELF, VALID_APP), ("let", IMP_SELF, VALID_LET)]);
        for declar in export.declars.values() {
            assert_eq!(export.try_check_declar(declar), Ok(()));
        }
        assert_eq!(export.try_check_all_declars_serial(), Ok(()));
        assert_eq!(export.try_check_all_declars(), Ok(()));
    }
}

#[test]
fn mismatches_return_typed_errors() {
    let cases = [
        (IMP_SELF, BAD_ARG, AppArgMismatch { arg_num: 1 }),
        (IMP_SELF, BAD_SECOND_ARG, AppArgMismatch { arg_num: 2 }),
        (BAD_TYPE, VALID_APP, AppArgMismatch { arg_num: 1 }),
        (IMP_SELF, BAD_LET, LetValueMismatch),
        (IMP_SELF, BAD_VALUE, DeclarValueMismatch),
        (PROP, IMP_SELF, TheoremNotProp { sort: "1".to_string() }),
    ];
    for (ty, value, kind) in cases {
        let expected = rejected("bad", kind);
        assert_eq!(try_check_first(&theorems(1, &[("bad", ty, value)])), expected);
        for num_threads in [0, 1, 2] {
            let export = theorems(num_threads, &[("good", IMP_SELF, VALID_APP), ("bad", ty, value)]);
            assert_eq!(export.try_check_all_declars_serial(), expected);
            assert_eq!(export.try_check_all_declars(), expected);
        }
    }
}

#[test]
fn first_rejected_declaration_is_reported() {
    let items = [
        ("good", IMP_SELF, VALID_APP),
        ("first", IMP_SELF, BAD_LET),
        ("second", IMP_SELF, BAD_ARG),
        ("good2", IMP_SELF, VALID_LET),
        ("third", IMP_SELF, BAD_VALUE),
    ];
    for num_threads in [0, 1, 2, 3, 8] {
        let export = theorems(num_threads, &items);
        for _ in 0..20 {
            assert_eq!(export.try_check_all_declars(), rejected("first", LetValueMismatch));
        }
    }
}

/// `inductive T : Prop | mk : <ctor_ty>`, with a single recursor rule. Expression 34 is `T`, and
/// expression 35 is `BAD_TYPE → T`.
fn inductive(ctor_ty: u32, rule: u32) -> ExportFile<'static> {
    let ctor = json!({
        "name": 5, "levelParams": [], "type": ctor_ty, "isUnsafe": false,
        "cidx": 0, "numParams": 0, "numFields": 0, "induct": 4
    });
    let rec = json!({
        "name": 6, "levelParams": [], "type": PROP, "isUnsafe": false, "numParams": 0, "numIndices": 0,
        "numMotives": 1, "numMinors": 1, "rules": [{"ctor": 5, "nfields": 0, "rhs": rule}], "all": [4], "k": false
    });
    let ty = json!({
        "name": 4, "levelParams": [], "type": PROP, "all": [4], "ctors": [5], "isRec": false, "isReflexive": false,
        "numIndices": 0, "numNested": 0, "numParams": 0, "isUnsafe": false
    });
    parse(
        1,
        &[
            json!({"in": 4, "str": {"pre": 0, "str": "T"}}),
            json!({"in": 5, "str": {"pre": 4, "str": "mk"}}),
            json!({"in": 6, "str": {"pre": 4, "str": "rec"}}),
            json!({"ie": 34, "const": {"name": 4, "us": []}}),
            json!({"ie": 35, "forallE": {"binderInfo": "default", "name": 2, "type": BAD_TYPE, "body": 34}}),
            json!({"inductive": {"types": [ty], "ctors": [ctor], "recs": [rec]}}),
        ],
    )
}

#[test]
fn errors_in_constructor_types_and_recursor_rules_are_returned() {
    assert_eq!(try_check_first(&inductive(35, VALID_APP)), rejected("T", AppArgMismatch { arg_num: 1 }));
    assert_eq!(try_check_first(&inductive(34, BAD_LET)), rejected("T", LetValueMismatch));
}

#[test]
fn errors_in_quotient_types_are_returned() {
    let export = parse(
        1,
        &[
            json!({"in": 4, "str": {"pre": 0, "str": "Quot"}}),
            json!({"in": 5, "str": {"pre": 0, "str": "u"}}),
            json!({"il": 1, "param": 5}),
            json!({"quot": {"name": 4, "levelParams": [5], "type": BAD_TYPE, "kind": "type"}}),
        ],
    );
    assert_eq!(try_check_first(&export), rejected("Quot", AppArgMismatch { arg_num: 1 }));
}

#[test]
fn messages_escape_names() {
    let error = try_check_first(&theorems(1, &[("a\nb\u{1b}", IMP_SELF, BAD_ARG)])).unwrap_err();
    assert_eq!(error.declar_name, "a\nb\u{1b}");
    assert_eq!(
        error.to_string(),
        r#"declaration "a\nb\u{1b}" was rejected: argument 1 of an application does not have the type expected by the function"#
    );
    assert_eq!(
        TheoremNotProp { sort: "u\nv".to_string() }.to_string(),
        r"the type of a theorem must be `Prop` (sort 0); found type u\nv"
    );
}

// The functions that do not return a result must not ignore an error.

#[test]
#[should_panic(expected = "declaration \"bad\" was rejected: argument 1 of an application")]
fn check_declar_panics_on_error() {
    let export = theorems(1, &[("bad", IMP_SELF, BAD_ARG)]);
    export.check_declar(export.declars.values().next().unwrap());
}

#[test]
#[should_panic(expected = "declaration \"bad\" was rejected: argument 1 of an application")]
fn check_all_declars_serial_panics_on_error() { theorems(1, &[("bad", IMP_SELF, BAD_ARG)]).check_all_declars_serial(); }

#[test]
#[should_panic(expected = "declaration \"bad\" was rejected: argument 1 of an application")]
fn check_all_declars_panics_on_error() { theorems(2, &[("bad", IMP_SELF, BAD_ARG)]).check_all_declars(); }

// With two workers, the one that finds the error stops, so the other one always gets to the panic.

#[test]
#[should_panic(expected = "ensure_pi could not produce a pi")]
fn panic_after_error_is_not_hidden() {
    let _ = theorems(2, &[("error", IMP_SELF, BAD_ARG), ("panic", IMP_SELF, NOT_A_FUNCTION)]).try_check_all_declars();
}

#[test]
#[should_panic(expected = "ensure_pi could not produce a pi")]
fn panic_before_error_is_not_hidden() {
    let _ = theorems(2, &[("panic", IMP_SELF, NOT_A_FUNCTION), ("error", IMP_SELF, BAD_ARG)]).try_check_all_declars();
}
