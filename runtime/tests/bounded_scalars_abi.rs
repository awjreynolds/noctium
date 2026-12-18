#![cfg(feature = "zkir-321")]

use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Db, Plan, check, create_state, field_value, parse_private_config, prepare, zkir::IrSource,
};
use onchain_runtime::state::{ChargedState, StateValue};
use serde::Deserialize;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use storage::arena::Sp;
use transient_crypto::curve::Fr;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Fields {
    popeq: [u64; 2],
    tape: [u64; 2],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    inputs: BTreeMap<String, Json>,
    prior: u64,
    fields: Option<Fields>,
    accepted: bool,
}

fn assert_total(state: &ChargedState<Db>, expected: u64) {
    let StateValue::Array(cells) = state.get_ref() else {
        panic!("expected contract state array")
    };
    assert_eq!(cells.len(), 1);
    let StateValue::Cell(value) = cells.get(0).unwrap() else {
        panic!("expected total Cell")
    };
    assert_eq!(**value, field_value(Fr::from(expected)));
}

#[test]
fn bounded_scalars_private_config_rejects_duplicate_fields() {
    let decoded = parse_private_config(
        br#"{"state":{"total":"0"},"inputs":{"right":"3","left":"2","expected":"5"}}"#,
    )
    .expect("distinct configuration keys may appear in any order");
    assert_eq!(
        decoded.inputs,
        BTreeMap::from([
            ("expected".into(), json!("5")),
            ("left".into(), json!("2")),
            ("right".into(), json!("3")),
        ])
    );
    assert_eq!(
        decoded.state,
        BTreeMap::from([("total".into(), json!("0"))])
    );
    assert!(decoded.negative_cases.is_empty());

    let cases = [
        (
            "same input",
            r#"{"inputs":{"left":"2","left":"2"},"state":{"total":"0"}}"#,
        ),
        (
            "conflicting input",
            r#"{"inputs":{"left":"2","left":"3"},"state":{"total":"0"}}"#,
        ),
        (
            "same escaped input",
            r#"{"inputs":{"left":"2","\u006ceft":"2"},"state":{"total":"0"}}"#,
        ),
        (
            "conflicting escaped input",
            r#"{"inputs":{"left":"2","\u006ceft":"3"},"state":{"total":"0"}}"#,
        ),
        (
            "same state",
            r#"{"inputs":{},"state":{"total":"0","total":"0"}}"#,
        ),
        (
            "conflicting state",
            r#"{"inputs":{},"state":{"total":"0","total":"1"}}"#,
        ),
        (
            "same escaped state",
            r#"{"inputs":{},"state":{"total":"0","\u0074otal":"0"}}"#,
        ),
        (
            "conflicting escaped state",
            r#"{"inputs":{},"state":{"total":"0","\u0074otal":"1"}}"#,
        ),
        (
            "private duplicate value",
            r#"{"inputs":{"left":"private-original-fixture","left":"private-duplicate-fixture"},"state":{}}"#,
        ),
        (
            "private input of the wrong shape",
            r#"{"inputs":"private-shape-fixture","state":{}}"#,
        ),
    ];
    for (label, raw) in cases {
        let error = parse_private_config(raw.as_bytes())
            .err()
            .unwrap_or_else(|| panic!("{label}: accepted invalid configuration"));
        let message = error.to_string();
        let location = message
            .strip_prefix("invalid private configuration (line ")
            .and_then(|tail| tail.strip_suffix(')'))
            .and_then(|tail| tail.split_once(", column "));
        assert!(
            location.is_some_and(|(line, column)| [line, column]
                .iter()
                .all(|part| part.parse::<usize>().is_ok_and(|number| number > 0)))
                && error.chain().count() == 1,
            "{label}: private configuration error exposed parser details"
        );
    }
}

// Only the synthetic cases emitted by scripts/proofs/BoundedScalarsABI.lean.
#[test]
#[ignore = "requires fresh BoundedScalars.apply artifacts and Lean ABI vectors"]
fn bounded_scalars_abi_matches_lean_projection() {
    let dir = PathBuf::from(env::var_os("NOCTIUM_BOUNDED_SCALARS_REPLAY_DIR").unwrap());
    let plan: Plan =
        serde_json::from_slice(&fs::read(dir.join("BoundedScalars.apply.impact.json")).unwrap())
            .unwrap();
    assert!(noctium_runtime::profile::validate_plan(
        plan.target.as_deref(),
        plan.target_profile.as_ref(),
    ));
    let circuit = IrSource::load(
        fs::read(dir.join("BoundedScalars.apply.zkir"))
            .unwrap()
            .as_slice(),
    )
    .unwrap();
    let cases: Vec<Case> = serde_json::from_slice(
        &fs::read(env::var_os("NOCTIUM_BOUNDED_SCALARS_ABI").unwrap()).unwrap(),
    )
    .unwrap();
    let (mut passed, mut rejected, mut malformed, mut bad_state) = (0, 0, 0, 0);
    for (index, case) in cases.into_iter().enumerate() {
        let initial = create_state(
            &plan,
            &BTreeMap::from([("total".into(), json!(case.prior.to_string()))]),
        );
        if case.prior > 510 {
            assert!(initial.is_err() && case.fields.is_none() && !case.accepted);
            // Exercise a pre-existing field cell independently of the initializer.
            // An invalid argument would trigger the same unsigned-range error.
            noctium_runtime::environment(&plan, &case.inputs)
                .expect("the bad cell control requires valid arguments");
            let cell = StateValue::Cell(Sp::new(field_value(Fr::from(case.prior))));
            let stored = ChargedState::new(StateValue::Array(vec![cell].into()));
            let error = prepare(
                &plan,
                &case.inputs,
                &stored,
                &INITIAL_PARAMETERS,
                ContractAddress::default(),
            )
            .err()
            .expect("out-of-range stored total must fail during preparation");
            assert_eq!(
                error.root_cause().to_string(),
                "unsigned value outside declared type"
            );
            assert_total(&stored, case.prior);
            bad_state += 1;
            continue;
        }
        let state = initial.unwrap();
        assert_total(&state, case.prior);
        let prepared = prepare(
            &plan,
            &case.inputs,
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        );
        let Some(fields) = case.fields else {
            assert!(
                prepared.is_err() && !case.accepted,
                "unexpected projection at {index}"
            );
            malformed += 1;
            continue;
        };
        let execution = prepared.unwrap();
        assert_eq!(
            execution.preimage.public_transcript_outputs,
            fields.popeq.map(Fr::from)
        );
        assert_eq!(
            execution.preimage.private_transcript,
            fields.tape.map(Fr::from)
        );
        assert!(execution.returns().is_empty() && execution.returns_json().is_empty());
        let checked = check(&execution, &circuit);
        if case.accepted {
            // BoundedScalarsOperation.Execution.schedule has eight active groups.
            assert_eq!(checked.unwrap(), vec![None; 8]);
            assert_total(&execution.after.state, fields.popeq[0]);
            passed += 1;
        } else {
            assert_eq!(
                checked.unwrap_err().to_string(),
                "native circuit assertion or preimage check failed"
            );
            rejected += 1;
        }
        assert_total(&state, case.prior);
    }
    assert_eq!((passed, rejected, malformed, bad_state), (4, 3, 19, 1));
}
