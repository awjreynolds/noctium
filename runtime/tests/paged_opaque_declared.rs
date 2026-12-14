#![cfg(feature = "zkir-330")]

use base_crypto::hash::HashOutput;
use coin_structure::{coin::{PublicAddress, UserAddress}, contract::ContractAddress};
use futures::executor::block_on;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{Plan, Value, check, create_state, field_decimal, field_value, prepare_with_context,
    proof::TrustedParameters, zkir::IrSource};
use onchain_runtime::context::QueryContext;
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use rand::rngs::OsRng;
use std::{collections::BTreeMap, fs, path::PathBuf};
use storage::arena::Sp;
use transient_crypto::{curve::Fr, hash::transient_commit, proofs::{ParamsVerifier, Zkir}};

fn fixture() -> Option<PathBuf> {
    std::env::var_os("NOCTIUM_PAGED_BRIDGE_DIR").map(PathBuf::from)
}

fn plan(dir: &PathBuf, name: &str) -> Plan {
    serde_json::from_slice(&fs::read(dir.join(format!("PagedOpaqueBridge.{name}.impact.json"))).unwrap()).unwrap()
}

fn circuit(dir: &PathBuf, name: &str) -> IrSource {
    IrSource::load(fs::read(dir.join(format!("PagedOpaqueBridge.{name}.zkir"))).unwrap().as_slice()).unwrap()
}

fn context(state: &ChargedState<noctium_runtime::Db>, owner: u8)
    -> QueryContext<noctium_runtime::Db> {
    let mut context = QueryContext::new(state.clone(), ContractAddress::default());
    context.call_context.caller = Some(PublicAddress::User(UserAddress(HashOutput([owner; 32]))));
    context
}

fn run(dir: &PathBuf, name: &str, inputs: BTreeMap<String, Json>,
    state: &ChargedState<noctium_runtime::Db>) -> ChargedState<noctium_runtime::Db> {
    let plan = plan(dir, name);
    let execution = prepare_with_context(&plan, &inputs, context(state, 7), &INITIAL_PARAMETERS).unwrap();
    check(&execution, &circuit(dir, name)).unwrap();
    execution.after.state
}

fn rejects(dir: &PathBuf, name: &str, inputs: BTreeMap<String, Json>,
    state: &ChargedState<noctium_runtime::Db>) -> bool {
    rejects_as(dir, name, inputs, state, 7)
}

fn rejects_as(dir: &PathBuf, name: &str, inputs: BTreeMap<String, Json>,
    state: &ChargedState<noctium_runtime::Db>, owner: u8) -> bool {
    let plan = plan(dir, name);
    match prepare_with_context(&plan, &inputs, context(state, owner), &INITIAL_PARAMETERS) {
        Err(_) => true,
        Ok(execution) => check(&execution, &circuit(dir, name)).is_err(),
    }
}

fn replace_slot(state: &ChargedState<noctium_runtime::Db>, slot: usize,
    value: StateValue<noctium_runtime::Db>) -> ChargedState<noctium_runtime::Db> {
    let StateValue::Array(root) = state.get_ref() else { panic!() };
    ChargedState::new(StateValue::Array(root.insert(slot, value).unwrap()))
}

fn swap_pages(state: &ChargedState<noctium_runtime::Db>, key: u64,
    from: u64) -> ChargedState<noctium_runtime::Db> {
    let StateValue::Array(root) = state.get_ref() else { panic!() };
    let StateValue::Map(map) = root.get(5).unwrap() else { panic!() };
    let source = (*map.get(&field_value(Fr::from(from))).unwrap()).clone();
    replace_slot(state, 5, StateValue::Map(map.insert(field_value(Fr::from(key)), source)))
}

fn raw() -> Vec<u8> {
    let mut bytes = (1..=29).collect::<Vec<u8>>();
    bytes.extend([0, 0]);
    bytes
}

fn root(bytes: &[u8]) -> Fr {
    let mut encoded = bytes.to_vec();
    encoded.push(1);
    transient_commit(&encoded[..], Fr::from(32u64))
}

#[test]
#[ignore = "requires locally compiled Noctium source fixture"]
fn source_declared_pages_publish_and_reject_replay() {
    let dir = fixture().expect("NOCTIUM_PAGED_BRIDGE_DIR must name compiled artifacts");
    let suffix = plan(&dir, "suffix");
    let original = create_state(&suffix, &BTreeMap::from([
        ("payload".into(), json!({"kind":"opaqueBytes","values":[9,0]})),
        ("published".into(), json!(false)),
        ("uploadOwner".into(), json!({"kind":"bytes","values":vec![0u8; 32]})),
        ("uploadSession".into(), json!("0")),
        ("nextIndex".into(), json!("0")),
        ("pages".into(), json!([])),
    ])).unwrap();
    let after_suffix = run(&dir, "suffix", BTreeMap::from([("session".into(), json!("7"))]), &original);
    let bytes = raw();
    let raw_inputs = BTreeMap::from([
        ("session".into(), json!("7")),
        ("rawPage".into(), json!({"kind":"bytes","values":bytes})),
    ]);
    assert!(rejects(&dir, "raw", raw_inputs.clone(), &original));
    assert!(rejects_as(&dir, "raw", raw_inputs.clone(), &after_suffix, 8));
    assert!(rejects(&dir, "suffix", BTreeMap::from([("session".into(), json!("7"))]), &after_suffix));
    let after_raw = run(&dir, "raw", raw_inputs, &after_suffix);
    let root_value = root(&bytes);
    let final_inputs = BTreeMap::from([
        ("session".into(), json!("7")),
        ("rawPage".into(), json!({"kind":"bytes","values":bytes})),
        ("rootField".into(), json!(field_decimal(root_value))),
    ]);
    let finalized = run(&dir, "finalize", final_inputs.clone(), &after_raw);
    assert!(rejects(&dir, "finalize", final_inputs.clone(), &after_suffix));
    assert!(rejects_as(&dir, "finalize", final_inputs.clone(), &after_raw, 8));
    let bad_root = BTreeMap::from([
        ("session".into(), json!("7")),
        ("rawPage".into(), json!({"kind":"bytes","values":bytes})),
        ("rootField".into(), json!(field_decimal(root_value + Fr::from(1u64)))),
    ]);
    assert!(rejects(&dir, "finalize", bad_root, &after_raw));
    assert!(rejects(&dir, "finalize", final_inputs.clone(), &swap_pages(&after_raw, 0, 1)));
    assert!(rejects(&dir, "finalize", final_inputs.clone(), &swap_pages(&after_raw, 1, 0)));
    let mut no_publish = plan(&dir, "finalize");
    no_publish.publish_paged_opaque = None;
    assert!(prepare_with_context(&no_publish, &final_inputs, context(&after_raw, 7),
        &INITIAL_PARAMETERS).is_err());
    let mut missing_page_read = plan(&dir, "finalize");
    let raw_index = missing_page_read.operations.iter().position(|op| matches!(op,
        noctium_runtime::Instruction::Index { slot: 5, key: Some(noctium_runtime::Expr::Constant { value }), .. }
        if value == "1")).unwrap();
    missing_page_read.operations.remove(raw_index);
    assert!(prepare_with_context(&missing_page_read, &final_inputs, context(&after_raw, 7),
        &INITIAL_PARAMETERS).is_err());
    let mut missing_marker_read = plan(&dir, "finalize");
    let marker_index = missing_marker_read.operations.iter().position(|op| matches!(op,
        noctium_runtime::Instruction::Index { slot: 1, key: None, .. })).unwrap();
    missing_marker_read.operations.remove(marker_index);
    assert!(prepare_with_context(&missing_marker_read, &final_inputs, context(&after_raw, 7),
        &INITIAL_PARAMETERS).is_err());
    let mut missing_stage_marker = plan(&dir, "raw");
    let marker_index = missing_stage_marker.operations.iter().position(|op| matches!(op,
        noctium_runtime::Instruction::Index { slot: 1, key: None, .. })).unwrap();
    missing_stage_marker.operations.remove(marker_index);
    assert!(prepare_with_context(&missing_stage_marker, &BTreeMap::from([
        ("session".into(), json!("7")),
        ("rawPage".into(), json!({"kind":"bytes","values":bytes})),
    ]), context(&after_suffix, 7), &INITIAL_PARAMETERS).is_err());
    let valid_execution = prepare_with_context(&plan(&dir, "finalize"), &final_inputs,
        context(&after_raw, 7), &INITIAL_PARAMETERS).unwrap();
    let mut forged: Json = serde_json::from_slice(
        &fs::read(dir.join("PagedOpaqueBridge.finalize.zkir")).unwrap()).unwrap();
    let root_test = forged["instructions"].as_array().unwrap().iter().find(|step|
        step["op"] == "test_eq" &&
        (step["a"] == "%input_rootField" || step["b"] == "%input_rootField"))
        .unwrap()["output"].as_str().unwrap().to_owned();
    forged["instructions"].as_array_mut().unwrap().retain(|step|
        !(step["op"] == "assert" && step["cond"] == root_test));
    let forged = IrSource::load(serde_json::to_vec(&forged).unwrap().as_slice()).unwrap();
    assert!(check(&valid_execution, &forged).is_err());
    let mut forged_plan = plan(&dir, "finalize");
    let mut forged_relation = forged_plan.native_relation.clone().unwrap();
    forged_relation["instructions"].as_array_mut().unwrap().retain(|step|
        !(step["op"] == "assert" && step["cond"] == root_test));
    forged_plan.native_relation = Some(forged_relation.clone());
    let forged_execution = prepare_with_context(&forged_plan, &final_inputs,
        context(&after_raw, 7), &INITIAL_PARAMETERS).unwrap();
    let forged_ir = IrSource::load(serde_json::to_vec(&forged_relation).unwrap().as_slice()).unwrap();
    assert!(check(&forged_execution, &forged_ir).is_err());
    let mut swapped_relation = plan(&dir, "finalize").native_relation.unwrap();
    let raw_impact = swapped_relation["instructions"].as_array_mut().unwrap().iter_mut().find(|step|
        step["op"] == "impact" && step["inputs"].as_array().is_some_and(|fields|
            fields.first() == Some(&json!("0x51")) && fields.last() == Some(&json!("0x01")))).unwrap();
    let last = raw_impact["inputs"].as_array_mut().unwrap().last_mut().unwrap();
    *last = json!("0x00");
    let mut swapped_plan = plan(&dir, "finalize");
    swapped_plan.native_relation = Some(swapped_relation.clone());
    let swapped_execution = prepare_with_context(&swapped_plan, &final_inputs,
        context(&after_raw, 7), &INITIAL_PARAMETERS).unwrap();
    match IrSource::load(serde_json::to_vec(&swapped_relation).unwrap().as_slice()) {
        Ok(ir) => assert!(check(&swapped_execution, &ir).is_err()),
        Err(_) => {}
    }
    let StateValue::Array(before_slots) = after_raw.get_ref() else { panic!() };
    let StateValue::Array(after_slots) = finalized.get_ref() else { panic!() };
    let StateValue::Array(original_slots) = original.get_ref() else { panic!() };
    assert_eq!(before_slots.get(0).unwrap(), original_slots.get(0).unwrap());
    assert_ne!(after_slots.get(0).unwrap(), before_slots.get(0).unwrap());
    let view = plan(&dir, "view");
    let view_execution = prepare_with_context(&view, &BTreeMap::new(), context(&finalized, 7),
        &INITIAL_PARAMETERS).unwrap();
    check(&view_execution, &circuit(&dir, "view")).unwrap();
    assert!(matches!(view_execution.returns(), [(name, Value::OpaqueBytes(observed))]
        if name == "observedBytes" && observed == &bytes));
    assert!(prepare_with_context(&plan(&dir, "finalize"), &final_inputs, context(&finalized, 7),
        &INITIAL_PARAMETERS).is_err());
    let replay_cursor = replace_slot(&finalized, 4,
        StateValue::Cell(Sp::new(field_value(Fr::from(2u64)))));
    assert!(rejects(&dir, "finalize", final_inputs.clone(), &replay_cursor));
    let page_cursor = replace_slot(&finalized, 4,
        StateValue::Cell(Sp::new(field_value(Fr::from(1u64)))));
    assert!(rejects(&dir, "raw", BTreeMap::from([
        ("session".into(), json!("7")),
        ("rawPage".into(), json!({"kind":"bytes","values":bytes})),
    ]), &page_cursor));
    assert!(prepare_with_context(&view, &BTreeMap::new(), context(&replace_slot(&finalized, 0,
        StateValue::Cell(Sp::new(field_value(root_value + Fr::from(1u64))))),
        7), &INITIAL_PARAMETERS).is_err());
    assert!(prepare_with_context(&view, &BTreeMap::new(), context(&swap_pages(&finalized, 1, 0), 7),
        &INITIAL_PARAMETERS).is_err());
    assert!(matches!(view_execution.after.state.get_ref(), StateValue::Array(_)));
}

#[test]
#[ignore = "requires locally compiled source and official K10 SRS"]
fn compiled_finalize_proves_and_rejects_changed_statement() -> anyhow::Result<()> {
    let dir = fixture().expect("NOCTIUM_PAGED_BRIDGE_DIR");
    let circuit_bytes = fs::read(dir.join("PagedOpaqueBridge.finalize.zkir"))?;
    let plan_bytes = fs::read(dir.join("PagedOpaqueBridge.finalize.impact.json"))?;
    assert_eq!(hex::encode(Sha256::digest(&circuit_bytes)),
        "0c2da4a4089cc0ed844638ebd615ce8393be40ac007e2a2d5b05cb6043a7e6ad");
    assert_eq!(hex::encode(Sha256::digest(&plan_bytes)),
        "a3abc4ea252031a20b35c9eb5d2731f8349fd52d4e29817ca94955be5584f8b3");
    let relation = IrSource::load(circuit_bytes.as_slice())?;
    assert_eq!(relation.k(), 10);
    let parameters_bytes = fs::read(PathBuf::from(std::env::var("NOCTIUM_PAGED_BRIDGE_SRS_DIR")?)
        .join("bls_midnight_2p10"))?;
    let parameters = TrustedParameters::from_bytes(&parameters_bytes, 10,
        "46b2290933cbed4c378889e4ba971f1a92888331ffb09466acd4ff61a1e2cb42")?;
    let verifier_parameters = ParamsVerifier::read(parameters_bytes.as_slice())?;

    let suffix = plan(&dir, "suffix");
    let original = create_state(&suffix, &BTreeMap::from([
        ("payload".into(), json!({"kind":"opaqueBytes","values":[9,0]})),
        ("published".into(), json!(false)),
        ("uploadOwner".into(), json!({"kind":"bytes","values":vec![0u8; 32]})),
        ("uploadSession".into(), json!("0")),
        ("nextIndex".into(), json!("0")),
        ("pages".into(), json!([])),
    ]))?;
    let after_suffix = run(&dir, "suffix", BTreeMap::from([
        ("session".into(), json!("7"))]), &original);
    let bytes = raw();
    let after_raw = run(&dir, "raw", BTreeMap::from([
        ("session".into(), json!("7")),
        ("rawPage".into(), json!({"kind":"bytes","values":bytes})),
    ]), &after_suffix);
    let execution = prepare_with_context(&plan(&dir, "finalize"), &BTreeMap::from([
        ("session".into(), json!("7")),
        ("rawPage".into(), json!({"kind":"bytes","values":bytes})),
        ("rootField".into(), json!(field_decimal(root(&bytes)))),
    ]), context(&after_raw, 7), &INITIAL_PARAMETERS)?;
    check(&execution, &relation)?;
    let (prover_key, verifier_key) = block_on(relation.keygen(&parameters))?;
    let (proof, statement, activity) = block_on(relation.prove(OsRng, &parameters,
        prover_key, &execution.preimage))?;
    assert_eq!(activity, execution.activity_schedule);
    verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
    let mut changed = statement;
    changed[2] = changed[2] + Fr::from(1u64);
    assert!(verifier_key.verify(&verifier_parameters, &proof, changed.into_iter()).is_err());
    Ok(())
}
