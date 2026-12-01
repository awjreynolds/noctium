#![cfg(feature = "zkir-321")]

use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Db, Plan,
    assembly::{CheckedNativeCall, assemble_checked_calls},
    check, create_state, prepare,
    zkir::IrSource,
};
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, EntryPointBuf},
};
use rand::rngs::OsRng;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn artifacts() -> PathBuf {
    PathBuf::from(
        std::env::var_os("NOCTIUM_ORDERED_INTERFACE_CALLS_DIR")
            .expect("set fresh OrderedInterfaceCalls outputs"),
    )
}

fn bytes32(value: HashOutput) -> Json {
    json!({"kind":"bytes","values":value.0})
}

fn assert_artifact_hash(evidence: &Json, name: &str, path: PathBuf) -> anyhow::Result<()> {
    let actual = hex::encode(Sha256::digest(fs::read(path)?));
    assert_eq!(actual, evidence["artifactSha256"][name].as_str().unwrap());
    Ok(())
}

fn fixture(stem: &str) -> anyhow::Result<(Plan, IrSource)> {
    let root = artifacts();
    let plan = serde_json::from_slice(&fs::read(root.join(format!("{stem}.impact.json")))?)?;
    let relation = IrSource::load(fs::File::open(root.join(format!("{stem}.zkir")))?)?;
    Ok((plan, relation))
}

fn caller_inputs(
    first: ContractAddress,
    second: ContractAddress,
    enabled: bool,
) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("firstTarget".into(), bytes32(first.0)),
        ("secondTarget".into(), bytes32(second.0)),
        ("secondEnabled".into(), json!(enabled)),
        ("firstOpening".into(), json!("101")),
        ("firstAmount".into(), json!("7")),
        ("firstAccepted".into(), json!(true)),
        ("firstExpectedAmount".into(), json!("7")),
        ("firstExpectedAccepted".into(), json!(true)),
        ("secondOpening".into(), json!("103")),
        ("secondAmount".into(), json!("9")),
        ("secondAccepted".into(), json!(false)),
        ("secondExpectedAmount".into(), json!("9")),
        ("secondExpectedAccepted".into(), json!(false)),
    ])
}

fn callee_inputs(amount: &str, accepted: bool) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("request.amount".into(), json!(amount)),
        (
            "request.accepted".into(),
            json!(if accepted { "1" } else { "0" }),
        ),
    ])
}

fn checked_call<'a>(
    execution: &'a noctium_runtime::Execution,
    relation: &'a IrSource,
    state: ChargedState<Db>,
    address: ContractAddress,
    entry: &str,
    opening: u64,
) -> CheckedNativeCall<'a> {
    CheckedNativeCall {
        execution,
        circuit: relation,
        initial_context: QueryContext::new(state, address),
        entry_point: EntryPointBuf::from(entry.as_bytes().to_vec()),
        communication_commitment_rand: Fr::from(opening),
    }
}

#[test]
#[ignore = "requires fresh OrderedInterfaceCalls artifacts and pinned Compact oracle"]
fn ordered_typed_claims_match_two_targets_and_reject_swaps() -> anyhow::Result<()> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let evidence: Json = serde_json::from_slice(&fs::read(
        root.join("tests/ordered-interface-calls-evidence.json"),
    )?)?;
    let oracle = &evidence["oracle"];
    for (name, path) in [
        ("leanSource", root.join("tests/OrderedInterfaceCalls.lean")),
        (
            "compactSource",
            root.join("tests/compact/OrderedInterfaceCaller.compact"),
        ),
        (
            "compactRunner",
            root.join("tests/compact/ordered-interface-calls.mjs"),
        ),
        (
            "callerPlan",
            artifacts().join("OrderedPairCaller.forward.impact.json"),
        ),
        (
            "callerCircuit",
            artifacts().join("OrderedPairCaller.forward.zkir"),
        ),
        (
            "calleePlan",
            artifacts().join("OrderedPairTarget.readPair.impact.json"),
        ),
        (
            "calleeCircuit",
            artifacts().join("OrderedPairTarget.readPair.zkir"),
        ),
        ("metadata", artifacts().join("noctium.json")),
    ] {
        assert_artifact_hash(&evidence, name, path)?;
    }
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.36.1 (7fa3a117c")
    );
    assert_eq!(oracle["runtime"], "0.21.0");
    assert_eq!(oracle["activeCommitmentsDistinct"], true);
    assert_eq!(
        oracle["interface"],
        "AmountService.readPair([Uint8, Boolean]) -> [Uint8, Boolean]"
    );
    let (caller_plan, caller_relation) = fixture("OrderedPairCaller.forward")?;
    let (callee_plan, callee_relation) = fixture("OrderedPairTarget.readPair")?;
    let caller_address = ContractAddress(HashOutput([0x33; 32]));
    let first_address = ContractAddress(HashOutput([0x11; 32]));
    let second_address = ContractAddress(HashOutput([0x22; 32]));
    let entry = EntryPointBuf::from(b"readPair".to_vec());
    let selector = entry.ep_hash();
    assert_eq!(
        hex::encode(selector.0),
        oracle["active"]["claims"][0]["selector"]
    );
    let caller_state = create_state(&caller_plan, &BTreeMap::new())?;
    let callee_state = create_state(
        &callee_plan,
        &BTreeMap::from([("calls".into(), json!("0"))]),
    )?;
    let first = prepare(
        &callee_plan,
        &callee_inputs("7", true),
        &callee_state,
        &INITIAL_PARAMETERS,
        first_address,
    )?;
    let second = prepare(
        &callee_plan,
        &callee_inputs("9", false),
        &callee_state,
        &INITIAL_PARAMETERS,
        second_address,
    )?;
    check(&first, &callee_relation)?;
    check(&second, &callee_relation)?;
    assert_eq!(
        first.returns_json()["pair"]["fields"][0]["value"]["value"],
        oracle["active"]["result"][0][0]
    );
    assert_eq!(
        first.returns_json()["pair"]["fields"][1]["value"]["value"],
        oracle["active"]["result"][0][1]
    );
    assert_eq!(
        second.returns_json()["pair"]["fields"][0]["value"]["value"],
        oracle["active"]["result"][1][0]
    );
    assert_eq!(
        second.returns_json()["pair"]["fields"][1]["value"]["value"],
        oracle["active"]["result"][1][1]
    );

    let prepare_caller = |inputs: BTreeMap<String, Json>| {
        prepare(
            &caller_plan,
            &inputs,
            &caller_state,
            &INITIAL_PARAMETERS,
            caller_address,
        )
    };
    let active = prepare_caller(caller_inputs(first_address, second_address, true))?;
    check(&active, &caller_relation)?;
    assert_eq!(
        active.returns_json()["firstObserved"],
        oracle["active"]["result"][0][0]
    );
    assert_eq!(
        active.returns_json()["secondObserved"],
        oracle["active"]["result"][1][0]
    );
    let mut claims: Vec<_> = active.after.effects.claimed_contract_calls.iter().collect();
    assert_eq!(claims.len(), 2);
    assert_eq!(
        claims.len(),
        oracle["active"]["claims"].as_array().unwrap().len()
    );
    claims.sort_by_key(|claim| (***claim).into_inner().0);
    for (index, claim) in claims.iter().enumerate() {
        let (sequence, address, entry_hash, _) = (***claim).into_inner();
        assert_eq!(sequence, index as u64);
        assert_eq!(
            sequence.to_string(),
            oracle["active"]["claims"][index]["sequence"]
        );
        assert_eq!(
            address,
            if index == 0 {
                first_address
            } else {
                second_address
            }
        );
        assert_eq!(entry_hash, selector);
        assert_eq!(
            hex::encode(address.0.0),
            oracle["active"]["claims"][index]["target"]
        );
    }
    let assemble = |parent: &noctium_runtime::Execution, second_entry: &str| {
        assemble_checked_calls(
            &[
                checked_call(
                    parent,
                    &caller_relation,
                    caller_state.clone(),
                    caller_address,
                    "forward",
                    53,
                ),
                checked_call(
                    &first,
                    &callee_relation,
                    callee_state.clone(),
                    first_address,
                    "readPair",
                    101,
                ),
                checked_call(
                    &second,
                    &callee_relation,
                    callee_state.clone(),
                    second_address,
                    second_entry,
                    103,
                ),
            ],
            &INITIAL_PARAMETERS,
            1_800_000_000,
            &mut OsRng,
        )
    };
    let intent = assemble(&active, "readPair")?;
    assert_eq!(intent.calls().count(), 3);

    let wrong_target = prepare_caller(caller_inputs(second_address, first_address, true))?;
    check(&wrong_target, &caller_relation)?;
    assert!(assemble(&wrong_target, "readPair").is_err());
    assert!(assemble(&active, "wrongSelector").is_err());
    let mut wrong_result = caller_inputs(first_address, second_address, true);
    wrong_result.insert("secondExpectedAmount".into(), json!("10"));
    let wrong_result = prepare_caller(wrong_result)?;
    check(&wrong_result, &caller_relation)?;
    assert!(assemble(&wrong_result, "readPair").is_err());

    let inactive = prepare_caller(caller_inputs(first_address, second_address, false))?;
    check(&inactive, &caller_relation)?;
    assert_eq!(
        inactive.after.effects.claimed_contract_calls.iter().count(),
        1
    );
    assert_eq!(oracle["inactive"]["claims"].as_array().unwrap().len(), 1);
    let inactive_claim = inactive
        .after
        .effects
        .claimed_contract_calls
        .iter()
        .next()
        .unwrap();
    let (inactive_sequence, inactive_target, inactive_selector, _) = (*inactive_claim).into_inner();
    assert_eq!(
        inactive_sequence.to_string(),
        oracle["inactive"]["claims"][0]["sequence"]
    );
    assert_eq!(
        hex::encode(inactive_target.0.0),
        oracle["inactive"]["claims"][0]["target"]
    );
    assert_eq!(inactive_selector, selector);
    assert_eq!(
        inactive.returns_json()["firstObserved"],
        oracle["inactive"]["result"][0][0]
    );
    assert_eq!(
        inactive.returns_json()["secondObserved"],
        oracle["inactive"]["result"][1][0]
    );
    let inactive_intent = assemble_checked_calls(
        &[
            checked_call(
                &inactive,
                &caller_relation,
                caller_state,
                caller_address,
                "forward",
                53,
            ),
            checked_call(
                &first,
                &callee_relation,
                callee_state,
                first_address,
                "readPair",
                101,
            ),
        ],
        &INITIAL_PARAMETERS,
        1_800_000_000,
        &mut OsRng,
    )?;
    assert_eq!(inactive_intent.calls().count(), 2);
    Ok(())
}
