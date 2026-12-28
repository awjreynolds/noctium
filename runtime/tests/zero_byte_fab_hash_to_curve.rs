#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use noctium_runtime::{Expr, FabHashInput, Plan, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde::Deserialize;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

#[derive(Deserialize)]
struct Reference {
    cases: Vec<Case>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Case {
    count: String,
    flag: bool,
    empty_length: usize,
    x: String,
    y: String,
}

fn inputs(count: &str, flag: bool) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("count".into(), json!(count)),
        ("empty".into(), json!({"kind":"bytes", "values":[]})),
        ("flag".into(), json!(flag)),
    ])
}

#[test]
#[ignore = "requires fresh ZeroByteFabHashToCurve artifacts and Compact output in NOCTIUM_ZERO_BYTE_FAB_CURVE_DIR"]
fn zero_width_byte_fab_hash_matches_compact_and_rejects_changes() -> anyhow::Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_ZERO_BYTE_FAB_CURVE_DIR")?);
    let reference: Reference =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("lean/ZeroByteFabHashToCurve.hash.impact.json"),
    )?)?;
    let relation = load_circuit(File::open(
        directory.join("lean/ZeroByteFabHashToCurve.hash.zkir"),
    )?)?;
    assert_eq!(
        plan.circuit
            .inputs
            .iter()
            .map(|input| (
                input.name.as_str(),
                input.ty.as_str(),
                input.visibility.as_str()
            ))
            .collect::<Vec<_>>(),
        [
            ("count", "UIntRange<65536>", "private"),
            ("empty", "Bytes<0>", "private"),
            ("flag", "Bool", "private"),
        ]
    );
    let Expr::HashToCurveFab { schema, values } = &plan.circuit.outputs[0].expression else {
        anyhow::bail!("expected typed FAB hash-to-curve output");
    };
    assert_eq!(schema["counts"]["leaves"], 2);
    assert_eq!(
        schema["layout"]["fields"]
            .as_array()
            .unwrap()
            .iter()
            .map(|field| field["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["count", "empty", "flag"]
    );
    assert!(matches!(
        &values[..],
        [
            FabHashInput::Uint { .. },
            FabHashInput::Bytes { length: 0, .. },
            FabHashInput::Bool { .. }
        ]
    ));
    assert_eq!(plan.returns.len(), 1);
    assert_eq!(plan.returns[0].ty, "JubjubPoint");
    assert_eq!(plan.returns[0].visibility, "public");

    let initial = create_state(&plan, &BTreeMap::new())?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    assert_eq!(reference.cases.len(), 2);
    for case in reference.cases {
        assert_eq!(case.empty_length, 0);
        let supplied = inputs(&case.count, case.flag);
        let mut execution = prepare(&plan, &supplied, &initial, parameters, address)?;
        check(&execution, &relation)?;
        assert_eq!(
            execution.returns_json()["result"],
            json!({"kind":"jubjubPoint", "x":case.x, "y":case.y})
        );
        let mut malformed = supplied;
        malformed.insert("empty".into(), json!({"kind":"bytes", "values":[7]}));
        exact::refused(
            prepare(&plan, &malformed, &initial, parameters, address),
            "invalid input 'empty': byte input length mismatch",
        );

        let (commitment, randomness) = execution.preimage.communications_commitment.unwrap();
        execution.preimage.communications_commitment =
            Some((commitment + Fr::from(1u64), randomness));
        refused(
            check(&execution, &relation),
            "call arguments or returns differ from the committed communication",
        );
        execution.preimage.communications_commitment = Some((commitment, randomness));
        assert!(!execution.preimage.private_transcript.is_empty());
        execution.preimage.private_transcript[0] =
            execution.preimage.private_transcript[0] + Fr::from(1u64);
        refused(
            execution.preimage.check(relation.as_ir()),
            "Communications commitment mismatch",
        );
    }
    Ok(())
}
