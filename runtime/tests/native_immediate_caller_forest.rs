#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::hash::HashOutput;
use coin_structure::{coin::PublicAddress, contract::ContractAddress};
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan,
    assembly::{CheckedNativeCall, assemble_checked_calls},
    check, create_state, load_circuit, prepare, prepare_with_context,
};
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, EntryPointBuf},
};
use rand::rngs::OsRng;
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn load(directory: &PathBuf, stem: &str) -> (Plan, CheckedCircuit) {
    let plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap();
    let circuit = load_circuit(
        fs::read(directory.join(format!("{stem}.zkir")))
            .unwrap()
            .as_slice(),
    )
    .unwrap();
    (plan, circuit)
}

fn bytes(address: ContractAddress) -> Json {
    json!({"kind":"bytes", "values":address.0.0})
}

fn leaf_inputs(enabled: bool) -> BTreeMap<String, Json> {
    BTreeMap::from([("enabled".into(), json!(enabled))])
}

fn middle_inputs(
    target: ContractAddress,
    expected: ContractAddress,
    enabled: bool,
) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("enabled".into(), json!(enabled)),
        ("targetC".into(), bytes(target)),
        ("openingBC".into(), json!("202")),
        ("expectedC".into(), bytes(expected)),
    ])
}

fn root_inputs(
    middle: ContractAddress,
    leaf: ContractAddress,
    expected_middle: ContractAddress,
    expected_leaf: ContractAddress,
) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("enabled".into(), json!(true)),
        ("targetB".into(), bytes(middle)),
        ("targetC".into(), bytes(leaf)),
        ("openingAB".into(), json!("101")),
        ("openingBC".into(), json!("202")),
        ("expectedB".into(), bytes(expected_middle)),
        ("expectedC".into(), bytes(expected_leaf)),
    ])
}

fn caller_context(
    state: ChargedState<Db>,
    self_address: ContractAddress,
    caller: ContractAddress,
) -> QueryContext<Db> {
    let mut context = QueryContext::new(state, self_address);
    context.call_context.caller = Some(PublicAddress::Contract(caller));
    context
}

fn call<'a>(
    execution: &'a Execution,
    circuit: &'a CheckedCircuit,
    context: QueryContext<Db>,
    entry: &str,
    randomness: u64,
) -> CheckedNativeCall<'a> {
    CheckedNativeCall {
        execution,
        circuit,
        initial_context: context,
        entry_point: EntryPointBuf(entry.as_bytes().to_vec()),
        communication_commitment_rand: Fr::from(randomness),
    }
}

#[test]
#[ignore = "requires fresh ImmediateCallerForest artifacts"]
fn two_level_caller_forest_binds_immediate_parents_results_and_effects() {
    let directory = PathBuf::from(
        env::var_os("NOCTIUM_IMMEDIATE_CALLER_FOREST_DIR")
            .expect("fresh artifacts in NOCTIUM_IMMEDIATE_CALLER_FOREST_DIR"),
    );
    let (root_plan, root_circuit) = load(&directory, "ForestRoot.start");
    let (middle_plan, middle_circuit) = load(&directory, "ForestMiddle.forward");
    let (leaf_plan, leaf_circuit) = load(&directory, "ForestLeaf.inspect");
    let a = ContractAddress(HashOutput([11; 32]));
    let b = ContractAddress(HashOutput([22; 32]));
    let c = ContractAddress(HashOutput([33; 32]));
    let initial_a = create_state(&root_plan, &BTreeMap::new()).unwrap();
    let initial_b =
        create_state(&middle_plan, &BTreeMap::from([("seen".into(), bytes(c))])).unwrap();
    let initial_c = create_state(&leaf_plan, &BTreeMap::from([("seen".into(), bytes(a))])).unwrap();
    let context_a = QueryContext::new(initial_a.clone(), a);
    let context_b = caller_context(initial_b.clone(), b, a);
    let context_c = caller_context(initial_c.clone(), c, b);
    let root = prepare(
        &root_plan,
        &root_inputs(b, c, a, b),
        &initial_a,
        &INITIAL_PARAMETERS,
        a,
    )
    .unwrap();
    let middle = prepare_with_context(
        &middle_plan,
        &middle_inputs(c, b, true),
        context_b.clone(),
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    let leaf = prepare_with_context(
        &leaf_plan,
        &leaf_inputs(true),
        context_c.clone(),
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    for (execution, circuit) in [
        (&root, &root_circuit),
        (&middle, &middle_circuit),
        (&leaf, &leaf_circuit),
    ] {
        check(execution, circuit).unwrap();
    }
    assert_eq!(root.after.state, initial_a);
    assert_eq!(
        middle.after.state,
        create_state(&middle_plan, &BTreeMap::from([("seen".into(), bytes(a))])).unwrap()
    );
    assert_eq!(
        leaf.after.state,
        create_state(&leaf_plan, &BTreeMap::from([("seen".into(), bytes(b))])).unwrap()
    );
    assert_eq!(
        middle.returns_json(),
        BTreeMap::from([
            ("observed".into(), bytes(a)),
            ("observedContract".into(), json!(true)),
        ])
    );
    assert_eq!(
        leaf.returns_json(),
        BTreeMap::from([
            ("observed".into(), bytes(b)),
            ("observedContract".into(), json!(true)),
        ])
    );
    let middle_inactive = prepare_with_context(
        &middle_plan,
        &middle_inputs(c, b, false),
        context_b.clone(),
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    let leaf_inactive = prepare_with_context(
        &leaf_plan,
        &leaf_inputs(false),
        context_c.clone(),
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    let absent = BTreeMap::from([
        (
            "observed".into(),
            bytes(ContractAddress(HashOutput([0; 32]))),
        ),
        ("observedContract".into(), json!(false)),
    ]);
    for (inactive, circuit, initial) in [
        (&middle_inactive, &middle_circuit, &initial_b),
        (&leaf_inactive, &leaf_circuit, &initial_c),
    ] {
        check(inactive, circuit).unwrap();
        assert_eq!(inactive.returns_json(), absent);
        assert_eq!(&inactive.after.state, initial);
    }

    macro_rules! calls {
        ($root:expr, $middle:expr, $leaf:expr, $middle_context:expr, $leaf_context:expr,
       $middle_randomness:expr, $leaf_randomness:expr) => {
            [
                call($root, &root_circuit, context_a.clone(), "start", 73),
                call(
                    $middle,
                    &middle_circuit,
                    $middle_context,
                    "forward",
                    $middle_randomness,
                ),
                call(
                    $leaf,
                    &leaf_circuit,
                    $leaf_context,
                    "inspect",
                    $leaf_randomness,
                ),
            ]
        };
    }
    let matched = calls!(
        &root,
        &middle,
        &leaf,
        context_b.clone(),
        context_c.clone(),
        101,
        202
    );
    let ab = matched[1]
        .composition_offer(&INITIAL_PARAMETERS)
        .unwrap()
        .commitment();
    let bc = matched[2]
        .composition_offer(&INITIAL_PARAMETERS)
        .unwrap()
        .commitment();
    assert_ne!(
        ab, bc,
        "each edge needs a distinct communication commitment"
    );
    let intent =
        assemble_checked_calls(&matched, &INITIAL_PARAMETERS, 1_800_000_000, &mut OsRng).unwrap();
    assert_eq!(intent.actions.len(), 3);

    let swapped = calls!(
        &root,
        &middle,
        &leaf,
        context_b.clone(),
        context_c.clone(),
        202,
        101
    );
    let swapped_error =
        assemble_checked_calls(&swapped, &INITIAL_PARAMETERS, 1_800_000_000, &mut OsRng)
            .err()
            .expect("swapped child commitments must reject");
    assert_eq!(
        swapped_error.to_string(),
        "contract claim has no matching later call in this intent"
    );

    let wrong_middle_result = prepare(
        &root_plan,
        &root_inputs(b, c, c, b),
        &initial_a,
        &INITIAL_PARAMETERS,
        a,
    )
    .unwrap();
    check(&wrong_middle_result, &root_circuit).unwrap();
    let wrong_middle_calls = calls!(
        &wrong_middle_result,
        &middle,
        &leaf,
        context_b.clone(),
        context_c.clone(),
        101,
        202
    );
    refused(
        assemble_checked_calls(
            &wrong_middle_calls,
            &INITIAL_PARAMETERS,
            1_800_000_000,
            &mut OsRng,
        ),
        "contract claim has no matching later call in this intent",
    );

    let wrong_leaf_result_middle = prepare_with_context(
        &middle_plan,
        &middle_inputs(c, a, true),
        context_b.clone(),
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    check(&wrong_leaf_result_middle, &middle_circuit).unwrap();
    let wrong_leaf_result_root = prepare(
        &root_plan,
        &root_inputs(b, c, a, a),
        &initial_a,
        &INITIAL_PARAMETERS,
        a,
    )
    .unwrap();
    check(&wrong_leaf_result_root, &root_circuit).unwrap();
    let wrong_leaf_calls = calls!(
        &wrong_leaf_result_root,
        &wrong_leaf_result_middle,
        &leaf,
        context_b.clone(),
        context_c.clone(),
        101,
        202
    );
    refused(
        assemble_checked_calls(
            &wrong_leaf_calls,
            &INITIAL_PARAMETERS,
            1_800_000_000,
            &mut OsRng,
        ),
        "contract claim has no matching later call in this intent",
    );

    let grandparent_context = caller_context(initial_c.clone(), c, a);
    let grandparent_leaf = prepare_with_context(
        &leaf_plan,
        &leaf_inputs(true),
        grandparent_context.clone(),
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    check(&grandparent_leaf, &leaf_circuit).unwrap();
    let grandparent_calls = calls!(
        &wrong_leaf_result_root,
        &wrong_leaf_result_middle,
        &grandparent_leaf,
        context_b,
        grandparent_context,
        101,
        202
    );
    let grandparent_error = assemble_checked_calls(
        &grandparent_calls,
        &INITIAL_PARAMETERS,
        1_800_000_000,
        &mut OsRng,
    )
    .err()
    .expect("C must observe its immediate parent B");
    assert_eq!(
        grandparent_error.to_string(),
        "supplied caller context does not match the contract call forest"
    );
}
