#[path = "common/exact.rs"]
mod exact;
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{Db, Plan, check, create_state, load_circuit, parse_private_config, prepare};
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
    assert_eq!(
        **value,
        AlignedValue::from(u16::try_from(expected).unwrap())
    );
}

#[test]
fn bounded_scalars_private_config_rejects_duplicate_fields() {
    let decoded =
        parse_private_config(br#"{"state":{},"inputs":{"right":"3","left":"2","expected":"5"}}"#)
            .expect("distinct configuration keys may appear in any order");
    assert_eq!(
        decoded.inputs,
        BTreeMap::from([
            ("expected".into(), json!("5")),
            ("left".into(), json!("2")),
            ("right".into(), json!("3")),
        ])
    );
    assert!(decoded.state.is_empty());
    assert!(decoded.negative_cases.is_empty());

    let cases = [
        (
            "same input",
            r#"{"inputs":{"left":"2","left":"2"},"state":{}}"#,
        ),
        (
            "conflicting input",
            r#"{"inputs":{"left":"2","left":"3"},"state":{}}"#,
        ),
        (
            "same escaped input",
            r#"{"inputs":{"left":"2","\u006ceft":"2"},"state":{}}"#,
        ),
        (
            "conflicting escaped input",
            r#"{"inputs":{"left":"2","\u006ceft":"3"},"state":{}}"#,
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
    let circuit = load_circuit(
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
            assert!(case.fields.is_none() && !case.accepted);
            exact::refused(initial, "unsigned value outside declared type");
            // Exercise a pre-existing cell independently of the initializer.
            // An invalid argument would trigger the same unsigned-range error.
            noctium_runtime::environment(&plan, &case.inputs)
                .expect("the bad cell control requires valid arguments");
            let cell = StateValue::Cell(Sp::new(AlignedValue::from(
                u16::try_from(case.prior).unwrap(),
            )));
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
            assert!(!case.accepted, "unexpected projection at {index}");
            let expected = match index {
                7 | 26 => "invalid input 'expected': unsigned value outside declared type",
                8 => "invalid input 'left': unsigned value outside declared type",
                9 => "invalid input 'right': unsigned value outside declared type",
                11 => "complete preparation is missing circuit inputs: right",
                12 | 13 => "input schema mismatch (missing or unknown input)",
                14 => "invalid input 'expected': unsigned input requires decimal string",
                15 => "invalid input 'left': unsigned input requires decimal string",
                16 => "invalid input 'right': unsigned input requires decimal string",
                17..=25 => "invalid input 'expected': expected canonical unsigned decimal string",
                _ => panic!("unclassified malformed ABI case {index}"),
            };
            exact::refused(prepared, expected);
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

#[derive(Clone, Copy, Deserialize, PartialEq)]
#[serde(rename_all = "lowercase")]
enum RawOutcome {
    Parse,
    State,
    Prepare,
    Circuit,
    Accepted,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawCase {
    raw: String,
    outcome: RawOutcome,
    prior: Option<u64>,
    fields: Option<Fields>,
}

#[test]
#[ignore = "requires fresh BoundedScalars.apply artifacts and Lean raw ABI vectors"]
fn bounded_scalars_raw_abi_matches_lean_projection() {
    let dir = PathBuf::from(env::var_os("NOCTIUM_BOUNDED_SCALARS_REPLAY_DIR").unwrap());
    let plan: Plan =
        serde_json::from_slice(&fs::read(dir.join("BoundedScalars.apply.impact.json")).unwrap())
            .unwrap();
    assert!(noctium_runtime::profile::validate_plan(
        plan.target.as_deref(),
        plan.target_profile.as_ref(),
    ));
    let circuit = load_circuit(
        fs::read(dir.join("BoundedScalars.apply.zkir"))
            .unwrap()
            .as_slice(),
    )
    .unwrap();
    let raw_path =
        env::var_os("NOCTIUM_BOUNDED_SCALARS_RAW_ABI").expect("missing Lean raw ABI fixture path");
    let raw_cases = fs::read(raw_path).expect("read Lean raw ABI fixture");
    let cases: Vec<RawCase> =
        serde_json::from_slice(&raw_cases).expect("invalid Lean raw ABI fixture");
    let mut counts = [0; 5];
    let mut accepted_zero = false;
    let mut accepted_maximum = false;
    let mut accepted_reordered_escape = false;

    for (index, case) in cases.into_iter().enumerate() {
        let outcome = case.outcome;
        let projected = matches!(outcome, RawOutcome::Circuit | RawOutcome::Accepted);
        assert_eq!(
            case.fields.is_some(),
            projected,
            "ABI fields at case {index}"
        );
        assert_eq!(
            case.prior.is_some(),
            !matches!(outcome, RawOutcome::Parse | RawOutcome::State),
            "ABI prior at case {index}"
        );
        counts[outcome as usize] += 1;

        let config = parse_private_config(case.raw.as_bytes()).ok();
        assert_eq!(
            config.is_none(),
            outcome == RawOutcome::Parse,
            "configuration parse stage at case {index}"
        );
        let Some(config) = config else { continue };

        let state = create_state(&plan, &config.state).ok();
        assert_eq!(
            state.is_none(),
            outcome == RawOutcome::State,
            "state initialization stage at case {index}"
        );
        let Some(state) = state else { continue };
        let prior = case.prior.expect("checked prior presence");
        assert_total(&state, prior);

        let execution = prepare(
            &plan,
            &config.inputs,
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
        .ok();
        assert_eq!(
            execution.is_some(),
            projected,
            "call preparation stage at case {index}"
        );
        assert_total(&state, prior);
        let Some(execution) = execution else { continue };
        let fields = case.fields.expect("checked projection field presence");
        assert_eq!(fields.popeq[1], prior, "transcript prior at case {index}");
        assert!(
            execution.preimage.public_transcript_outputs == fields.popeq.map(Fr::from),
            "public transcript at case {index}"
        );
        assert!(
            execution.preimage.private_transcript == fields.tape.map(Fr::from),
            "private tape at case {index}"
        );
        assert!(
            execution.returns().is_empty() && execution.returns_json().is_empty(),
            "public return at case {index}"
        );

        let checked = check(&execution, &circuit);
        assert_total(&state, prior);
        match checked {
            Err(error) => {
                assert!(
                    outcome == RawOutcome::Circuit,
                    "circuit refused case {index}: {error}"
                );
                assert_eq!(
                    error.to_string(),
                    "native circuit assertion or preimage check failed",
                    "circuit refusal at case {index}"
                );
            }
            Ok(schedule) => {
                assert!(
                    outcome == RawOutcome::Accepted,
                    "circuit accepted case {index}"
                );
                assert_eq!(schedule, vec![None; 8], "call schedule at case {index}");
                assert_total(&execution.after.state, fields.popeq[0]);
                accepted_zero |= fields.popeq == [0, 0] && fields.tape == [0, 0];
                accepted_maximum |= fields.popeq == [510, 0] && fields.tape == [255, 255];

                let reordered_keys = [
                    r#""state""#,
                    r#""\u0074otal""#,
                    r#""inputs""#,
                    r#""right""#,
                    r#""\u006ceft""#,
                    r#""expected""#,
                ];
                let reordered_escape = reordered_keys
                    .into_iter()
                    .try_fold(case.raw.as_str(), |rest, key| {
                        rest.split_once(key).map(|(_, tail)| tail)
                    })
                    .is_some();
                accepted_reordered_escape |=
                    fields.popeq == [3, 0] && fields.tape == [1, 2] && reordered_escape;
            }
        }
    }

    assert_eq!(counts, [6, 2, 3, 2, 3], "raw ABI stage coverage");
    assert!(accepted_zero, "missing accepted zero-sum case");
    assert!(accepted_maximum, "missing accepted maximum-sum case");
    assert!(
        accepted_reordered_escape,
        "missing accepted reordered escaped configuration"
    );
}
