#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Db, Plan, check, create_state, load_circuit, prepare, prepare_with_context};
use onchain_runtime::{
    context::QueryContext,
    ops::Op,
    state::{ContractOperation, ContractState, EntryPointBuf},
};
use refusal::refused;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs, path::Path};
use transient_crypto::curve::Fr;

fn digest(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn encoded(value: &(impl serialize::Serializable + serialize::Tagged)) -> Vec<u8> {
    let mut bytes = Vec::new();
    serialize::tagged_serialize(value, &mut bytes).unwrap();
    bytes
}

fn deployed(
    data: onchain_runtime::state::ChargedState<Db>,
    verifier_key: &Path,
) -> ContractState<Db> {
    let verifier_key = fs::read(verifier_key).unwrap();
    let verifier_key = serialize::tagged_deserialize(&verifier_key[..]).unwrap();
    let mut state = ContractState::<Db>::default();
    state.data = data;
    state.operations = state.operations.insert(
        EntryPointBuf(b"apply".to_vec()),
        ContractOperation::new(Some(verifier_key), None),
    );
    state
}

fn text<'a>(value: &'a Value, name: &str) -> &'a str {
    value[name]
        .as_str()
        .unwrap_or_else(|| panic!("missing {name}"))
}

#[test]
#[ignore = "requires fresh NativeCheckpoint and NativeCheckpointPartial artifacts and keys in NOCTIUM_CHECKPOINT_RECORD_ARTIFACTS"]
fn checkpoint_receipts_replay_against_their_pinned_plans() {
    let root = env::var("NOCTIUM_CHECKPOINT_RECORD_ARTIFACTS").unwrap();
    let root = Path::new(&root);
    let full: Value = serde_json::from_str(include_str!(
        "../../docs/development/native-checkpoint-localnet-receipt.json"
    ))
    .unwrap();
    let partial: Value = serde_json::from_str(include_str!(
        "../../docs/development/native-checkpoint-partial-localnet-receipt.json"
    ))
    .unwrap();
    let artifacts = |subdir: &str, prefix: &str| {
        let directory = root.join(subdir);
        let plan_bytes = fs::read(directory.join(format!("{prefix}.apply.impact.json"))).unwrap();
        let circuit_bytes = fs::read(directory.join(format!("{prefix}.apply.zkir"))).unwrap();
        let plan: Plan = serde_json::from_slice(&plan_bytes).unwrap();
        let circuit = load_circuit(&circuit_bytes[..]).unwrap();
        (plan, circuit, plan_bytes, circuit_bytes)
    };
    let (full_plan, full_circuit, full_plan_bytes, full_circuit_bytes) =
        artifacts("full", "NativeCheckpoint");
    assert_eq!(
        digest(include_bytes!("../../tests/NativeCheckpoint.lean")),
        text(&full["sourceSha256"], "tests/NativeCheckpoint.lean")
    );
    assert_eq!(
        digest(&full_plan_bytes),
        text(&full["artifacts"]["apply"], "impactPlanSha256")
    );
    assert_eq!(
        digest(&full_circuit_bytes),
        text(&full["artifacts"]["apply"], "circuitSha256")
    );
    let initial = create_state(
        &full_plan,
        &BTreeMap::from([
            ("firstMark".into(), json!("0")),
            ("secondMark".into(), json!("0")),
        ]),
    )
    .unwrap();
    let full_execution = prepare(
        &full_plan,
        &BTreeMap::from([("enabled".into(), json!(true))]),
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .unwrap();
    assert_eq!(
        check(&full_execution, &full_circuit).unwrap(),
        full_execution.activity_schedule
    );
    assert_eq!(full_execution.returns_json()["current"], json!("2"));
    let transcripts = (&full_execution.guaranteed, &full_execution.fallible);
    assert!(
        matches!(transcripts, (Some(_), None)),
        "the full call is divided at its checkpoint"
    );
    let full_values = create_state(
        &full_plan,
        &BTreeMap::from([
            ("firstMark".into(), json!("1")),
            ("secondMark".into(), json!("2")),
        ]),
    )
    .unwrap();
    assert_eq!(full_execution.after.state.get_ref(), full_values.get_ref());
    let full_key = root.join("full/NativeCheckpoint.apply.verifier");
    let [deployment, call] = &full["transactions"].as_array().unwrap()[..] else {
        panic!("the full record holds a deployment and a call");
    };
    assert_eq!(deployment["event"], "ContractDeploy");
    assert_eq!(call["event"], "ContractCall");
    assert_eq!(call["outcome"], "TxApplied");
    assert_eq!(
        digest(&encoded(&deployed(initial, &full_key))),
        text(deployment, "stateSha256")
    );
    assert_eq!(
        digest(&encoded(&deployed(full_execution.after.state, &full_key))),
        text(call, "stateSha256")
    );

    let (partial_plan, partial_circuit, partial_plan_bytes, partial_circuit_bytes) =
        artifacts("partial", "NativeCheckpointPartial");
    assert_eq!(
        digest(include_bytes!("../../tests/NativeCheckpointPartial.lean")),
        text(
            &partial["sourceSha256"],
            "tests/NativeCheckpointPartial.lean"
        )
    );
    assert_eq!(
        digest(&partial_plan_bytes),
        text(&partial["artifacts"]["apply"], "impactPlanSha256")
    );
    assert_eq!(
        digest(&partial_circuit_bytes),
        text(&partial["artifacts"]["apply"], "circuitSha256")
    );
    let pre_state_bytes = hex::decode(text(&partial, "preState")).unwrap();
    assert_eq!(digest(&pre_state_bytes), text(&partial, "preStateSha256"));
    let pre_state: ContractState<Db> = serialize::tagged_deserialize(&pre_state_bytes[..]).unwrap();
    let operation = pre_state
        .operations
        .get(&EntryPointBuf(b"apply".to_vec()))
        .unwrap();
    let installed = operation.v4.as_ref().unwrap();
    let mut installed_bytes = Vec::new();
    serialize::tagged_serialize(installed, &mut installed_bytes).unwrap();
    assert_eq!(
        installed_bytes,
        fs::read(root.join("partial/NativeCheckpointPartial.apply.verifier")).unwrap(),
    );
    let address = ContractAddress(HashOutput(
        hex::decode(text(&partial, "contractAddress"))
            .unwrap()
            .try_into()
            .unwrap(),
    ));
    let inputs = BTreeMap::from([(
        "cutoff".into(),
        json!(partial["cutoffUnix"].as_u64().unwrap().to_string()),
    )]);
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let execution = prepare_with_context(
        &partial_plan,
        &inputs,
        QueryContext::new(pre_state.data.clone(), address),
        params,
    )
    .unwrap();
    assert_eq!(
        check(&execution, &partial_circuit).unwrap(),
        execution.activity_schedule
    );
    let guaranteed = execution
        .guaranteed
        .as_ref()
        .expect("missing guaranteed prefix");
    let fallible = execution
        .fallible
        .as_ref()
        .expect("missing fallible continuation");
    assert!(matches!(
        fallible.program.iter_deref().next(),
        Some(Op::Ckpt)
    ));
    let prefix = QueryContext::new(pre_state.data.clone(), address)
        .run_transcript(guaranteed, &params.cost_model.runtime_cost_model)
        .unwrap();
    let prefix_values = create_state(
        &partial_plan,
        &BTreeMap::from([
            ("firstMark".into(), json!("1")),
            ("secondMark".into(), json!("0")),
        ]),
    )
    .unwrap();
    assert_eq!(prefix.context.state.get_ref(), prefix_values.get_ref());
    let mut prefix_state: ContractState<Db> =
        serialize::tagged_deserialize(&pre_state_bytes[..]).unwrap();
    prefix_state.data = prefix.context.state;
    let mut prefix_bytes = Vec::new();
    serialize::tagged_serialize(&prefix_state, &mut prefix_bytes).unwrap();
    assert_eq!(
        hex::encode(&prefix_bytes),
        text(&partial, "prefixPrediction")
    );
    assert_eq!(
        digest(&prefix_bytes),
        text(&partial, "prefixPredictionSha256")
    );
    assert_eq!(
        digest(&prefix_bytes),
        text(&partial, "finalizedStateSha256")
    );
    let mut full_state: ContractState<Db> =
        serialize::tagged_deserialize(&pre_state_bytes[..]).unwrap();
    full_state.data = execution.after.state;
    let mut full_bytes = Vec::new();
    serialize::tagged_serialize(&full_state, &mut full_bytes).unwrap();
    assert_eq!(digest(&full_bytes), text(&partial, "fullPredictionSha256"));
    assert_ne!(prefix_bytes, full_bytes);
    assert_eq!(partial["event"]["name"], "TxPartialSuccess");
    assert_eq!(partial["event"]["txHash"], partial["transactionId"]);
    assert_eq!(partial["signedTransactionSha256"], partial["transactionId"]);
    assert_eq!(partial["segments"]["0"], true);
    assert_eq!(partial["segments"]["1"], false);
    assert_eq!(partial["segments"]["2"], true);
    assert_eq!(partial["recoveredPartial"], true);
    assert_eq!(partial["feeSpentInFinalizedState"], true);
    assert!(text(&partial, "feeDust").parse::<u128>().unwrap() > 0);
    assert_eq!(partial["privateStoreUnchanged"], true);

    let mut wrong_suffix = prepare_with_context(
        &partial_plan,
        &inputs,
        QueryContext::new(pre_state.data.clone(), address),
        params,
    )
    .unwrap();
    let final_write = wrong_suffix
        .preimage
        .public_transcript_inputs
        .iter_mut()
        .rfind(|field| **field == Fr::from(128u64))
        .expect("final suffix write missing");
    *final_write = Fr::from(127u64);
    refused(
        wrong_suffix.preimage.check(partial_circuit.as_ir()),
        "Public transcript input mismatch",
    );

    let mut wrong_communication = prepare_with_context(
        &partial_plan,
        &inputs,
        QueryContext::new(pre_state.data, address),
        params,
    )
    .unwrap();
    let (commitment, _) = wrong_communication
        .preimage
        .communications_commitment
        .as_mut()
        .unwrap();
    *commitment = *commitment + Fr::from(1u64);
    refused(
        wrong_communication.preimage.check(partial_circuit.as_ir()),
        "Communications commitment mismatch",
    );
}
