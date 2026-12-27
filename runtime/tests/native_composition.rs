#[cfg(feature = "localnet")]
#[path = "common/call_relation.rs"]
mod call_relation;
#[cfg(feature = "localnet")]
#[path = "common/node_refusal.rs"]
mod node_refusal;
#[cfg(feature = "localnet")]
#[path = "common/recorded_receipt.rs"]
mod recorded_receipt;
#[path = "common/refusal.rs"]
mod refusal;
#[cfg(feature = "localnet")]
#[path = "common/wire_frames.rs"]
mod wire_frames;
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use ledger::structure::{ContractDeploy, INITIAL_PARAMETERS, LedgerState, ProofPreimageVersioned};
use noctium_runtime::{
    Db, Execution, Plan,
    artifacts::{Role, VerifiedBundle, verify},
    assembly::{CheckedNativeCall, assemble_checked_calls},
    check, create_state, prepare,
    proof::{CompositionMaterial, PreparedComposition, TrustedParameters},
    zkir::IrSource,
};
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, ContractOperation, ContractState, EntryPointBuf},
};
use rand::rngs::OsRng;
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{borrow::Cow, collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::{
    curve::Fr,
    proofs::{KeyLocation, VerifierKey, Zkir},
};

fn caller_fixture() -> (Plan, IrSource) {
    (
        serde_json::from_str(include_str!(
            "fixtures/native-call-claims/321/NativeCallClaims.claim.impact.json"
        ))
        .unwrap(),
        IrSource::load(
            include_bytes!("fixtures/native-call-claims/321/NativeCallClaims.claim.zkir")
                .as_slice(),
        )
        .unwrap(),
    )
}

fn callee_fixture() -> (Plan, IrSource) {
    (
        serde_json::from_str(include_str!(
            "fixtures/native-returns/321/NativeReturns.advance.impact.json"
        ))
        .unwrap(),
        IrSource::load(
            include_bytes!("fixtures/native-returns/321/NativeReturns.advance.zkir").as_slice(),
        )
        .unwrap(),
    )
}

fn bytes32(value: HashOutput) -> Json {
    json!({"kind":"bytes", "values":value.0})
}

fn caller_inputs(
    target: HashOutput,
    entry_hash: HashOutput,
    enabled: bool,
) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("target".into(), bytes32(target)),
        ("entryHash".into(), bytes32(entry_hash)),
        ("enabled".into(), json!(enabled)),
        ("opening".into(), json!("101")),
        ("argument".into(), json!("3")),
        ("expectedBalance".into(), json!("13")),
        ("expectedCount".into(), json!("1")),
        ("expectedEnabled".into(), json!(false)),
    ])
}

fn callee_inputs() -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("amount".into(), json!("3")),
        ("enabled".into(), json!(false)),
    ])
}

#[cfg(feature = "localnet")]
fn interface_caller_inputs(expected_amount: &str) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("opening".into(), json!("101")),
        ("requestAmount".into(), json!("7")),
        ("requestAccepted".into(), json!(true)),
        ("expectedAmount".into(), json!(expected_amount)),
        ("expectedAccepted".into(), json!(true)),
    ])
}

#[cfg(feature = "localnet")]
fn interface_callee_inputs() -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("request.amount".into(), json!("7")),
        ("request.accepted".into(), json!("1")),
    ])
}

const UNMATCHED_CLAIM: &str = "contract claim has no matching later call in this intent";
const OTHER_ENTRYPOINT: &str = "native entrypoint differs from the checked relation";

fn other_entry() -> EntryPointBuf {
    EntryPointBuf(b"other".to_vec())
}

fn as_other_operation(mut execution: Execution) -> Execution {
    execution.preimage.key_location = KeyLocation(Cow::Borrowed("other"));
    execution
}

fn checked_call<'a>(
    execution: &'a Execution,
    circuit: &'a IrSource,
    state: ChargedState<noctium_runtime::Db>,
    address: ContractAddress,
    entry_point: EntryPointBuf,
    randomness: Fr,
) -> CheckedNativeCall<'a> {
    CheckedNativeCall {
        execution,
        circuit,
        initial_context: QueryContext::new(state, address),
        entry_point,
        communication_commitment_rand: randomness,
    }
}

#[test]
fn ledger_caller_guard_accepts_only_the_parent_in_the_call_forest() {
    use coin_structure::coin::{PublicAddress, UserAddress};
    use noctium_runtime::prepare_with_context;

    let child_plan: Plan = serde_json::from_slice(include_bytes!(
        "fixtures/contract-caller/321/ProtectedCallee.move.impact.json"
    ))
    .unwrap();
    let child_circuit = IrSource::load(
        include_bytes!("fixtures/contract-caller/321/ProtectedCallee.move.zkir").as_slice(),
    )
    .unwrap();
    let parent_plan: Plan = serde_json::from_slice(include_bytes!(
        "fixtures/contract-caller/321/ForwardingCaller.forward.impact.json"
    ))
    .unwrap();
    let parent_circuit = IrSource::load(
        include_bytes!("fixtures/contract-caller/321/ForwardingCaller.forward.zkir").as_slice(),
    )
    .unwrap();
    let parent = ContractAddress(HashOutput([21; 32]));
    let child = ContractAddress(HashOutput([22; 32]));
    let wrong_parent = ContractAddress(HashOutput([23; 32]));
    let child_state = |enforce, balance| {
        create_state(
            &child_plan,
            &BTreeMap::from([
                ("permitted".into(), bytes32(parent.0)),
                ("enforce".into(), json!(enforce)),
                ("balance".into(), json!(balance)),
            ]),
        )
        .unwrap()
    };
    let child_initial = child_state(true, "10");
    let query = |caller: Option<PublicAddress>| {
        let mut context = QueryContext::new(child_initial.clone(), child);
        context.call_context.caller = caller;
        context
    };
    let child_inputs = BTreeMap::from([("amount".into(), json!("3"))]);
    for imposter in [
        None,
        Some(PublicAddress::User(UserAddress(parent.0))),
        Some(PublicAddress::Contract(wrong_parent)),
    ] {
        assert!(
            prepare_with_context(
                &child_plan,
                &child_inputs,
                query(imposter),
                &INITIAL_PARAMETERS
            )
            .is_err()
        );
    }
    let claimed_child = query(Some(PublicAddress::Contract(parent)));
    let execution = prepare_with_context(
        &child_plan,
        &child_inputs,
        claimed_child.clone(),
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    check(&execution, &child_circuit).unwrap();
    assert_eq!(execution.after.state, child_state(true, "13"));
    let inactive = prepare(
        &child_plan,
        &child_inputs,
        &child_state(false, "10"),
        &INITIAL_PARAMETERS,
        child,
    )
    .unwrap();
    check(&inactive, &child_circuit).unwrap();
    assert_eq!(
        inactive
            .activity_schedule
            .iter()
            .filter_map(|count| *count)
            .collect::<Vec<_>>(),
        [1, 4, 10]
    );

    let child_call = || CheckedNativeCall {
        execution: &execution,
        circuit: &child_circuit,
        initial_context: claimed_child.clone(),
        entry_point: EntryPointBuf(b"move".to_vec()),
        communication_commitment_rand: Fr::from(101u64),
    };
    let assemble = |calls: &[CheckedNativeCall<'_>]| {
        assemble_checked_calls(calls, &INITIAL_PARAMETERS, 1_800_000_000, &mut OsRng)
    };
    assert!(assemble(&[child_call()]).is_err());
    let data = create_state(
        &parent_plan,
        &BTreeMap::from([("marker".into(), json!("0"))]),
    )
    .unwrap();
    for actual in [parent, wrong_parent] {
        let forwarded = prepare(
            &parent_plan,
            &BTreeMap::from([
                ("target".into(), bytes32(child.0)),
                ("opening".into(), json!("101")),
                ("amount".into(), json!("3")),
                ("expected".into(), json!("13")),
            ]),
            &data,
            &INITIAL_PARAMETERS,
            actual,
        )
        .unwrap();
        let parent_call = checked_call(
            &forwarded,
            &parent_circuit,
            data.clone(),
            actual,
            EntryPointBuf(b"forward".to_vec()),
            Fr::from(73u64),
        );
        assert_eq!(
            assemble(&[parent_call, child_call()]).is_ok(),
            actual == parent
        );
    }
}

#[test]
#[ignore = "requires fresh ContractCaller Ledger 10.1.0.0-rc.2 / ZKIR 4.0.0-rc.2 artifacts in NOCTIUM_HELPER_CALL_CLAIMS_DIR"]
fn helper_contract_call_claim_matches_only_its_checked_target_selector_and_return() {
    use coin_structure::coin::PublicAddress;
    use noctium_runtime::prepare_with_context;

    let directory = PathBuf::from(
        env::var_os("NOCTIUM_HELPER_CALL_CLAIMS_DIR")
            .expect("fresh ContractCaller outputs in NOCTIUM_HELPER_CALL_CLAIMS_DIR"),
    );
    let load = |stem: &str| {
        let plan = serde_json::from_slice::<Plan>(
            &fs::read(directory.join(format!("{stem}.impact.json"))).unwrap(),
        )
        .unwrap();
        let circuit =
            IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir"))).unwrap())
                .unwrap();
        (plan, circuit)
    };
    let (child_plan, child_circuit) = load("ProtectedCallee.move");
    let (parent_plan, parent_circuit) = load("HelperForwardingCaller.forward");

    let parent = ContractAddress(HashOutput([31; 32]));
    let child = ContractAddress(HashOutput([32; 32]));
    let child_state = create_state(
        &child_plan,
        &BTreeMap::from([
            ("permitted".into(), bytes32(parent.0)),
            ("enforce".into(), json!(true)),
            ("balance".into(), json!("10")),
        ]),
    )
    .unwrap();
    let mut child_context = QueryContext::new(child_state.clone(), child);
    child_context.call_context.caller = Some(PublicAddress::Contract(parent));
    let child_execution = prepare_with_context(
        &child_plan,
        &BTreeMap::from([("amount".into(), json!("3"))]),
        child_context.clone(),
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    check(&child_execution, &child_circuit).unwrap();
    assert_eq!(
        child_execution.after.state,
        create_state(
            &child_plan,
            &BTreeMap::from([
                ("permitted".into(), bytes32(parent.0)),
                ("enforce".into(), json!(true)),
                ("balance".into(), json!("13")),
            ]),
        )
        .unwrap()
    );
    let child_entry = EntryPointBuf::from(b"move".to_vec());
    let entry_hash = child_entry.ep_hash();

    let parent_state = create_state(
        &parent_plan,
        &BTreeMap::from([("marker".into(), json!("0"))]),
    )
    .unwrap();
    let parent_inputs =
        |target: ContractAddress, selector: HashOutput, enabled: bool, expected: &str| {
            BTreeMap::from([
                ("target".into(), bytes32(target.0)),
                ("entryHash".into(), bytes32(selector)),
                ("enabled".into(), json!(enabled)),
                ("opening".into(), json!("101")),
                ("amount".into(), json!("3")),
                ("expected".into(), json!(expected)),
            ])
        };
    let prepare_parent =
        |target: ContractAddress, selector: HashOutput, enabled: bool, expected: &str| {
            prepare(
                &parent_plan,
                &parent_inputs(target, selector, enabled, expected),
                &parent_state,
                &INITIAL_PARAMETERS,
                parent,
            )
            .unwrap()
        };
    let child_call = || CheckedNativeCall {
        execution: &child_execution,
        circuit: &child_circuit,
        initial_context: child_context.clone(),
        entry_point: child_entry.clone(),
        communication_commitment_rand: Fr::from(101u64),
    };
    let assemble = |execution: &Execution| {
        let parent_call = checked_call(
            execution,
            &parent_circuit,
            parent_state.clone(),
            parent,
            EntryPointBuf::from(b"forward".to_vec()),
            Fr::from(53u64),
        );
        assemble_checked_calls(
            &[parent_call, child_call()],
            &INITIAL_PARAMETERS,
            1_800_000_000,
            &mut OsRng,
        )
    };

    let matched = prepare_parent(child, entry_hash, true, "13");
    check(&matched, &parent_circuit).unwrap();
    assert_eq!(
        matched.after.effects.claimed_contract_calls.iter().count(),
        1
    );
    let intent = assemble(&matched).unwrap();
    let calls: Vec<_> = intent.calls().collect();
    assert_eq!(calls.len(), 2);
    assert!(calls[0].calls(calls[1]));

    let wrong_expected = prepare_parent(child, entry_hash, true, "14");
    check(&wrong_expected, &parent_circuit).unwrap();
    assert!(assemble(&wrong_expected).is_err());

    let wrong_selector = prepare_parent(
        child,
        EntryPointBuf::from(b"withdraw".to_vec()).ep_hash(),
        true,
        "13",
    );
    check(&wrong_selector, &parent_circuit).unwrap();
    assert!(assemble(&wrong_selector).is_err());

    let wrong_target = prepare_parent(
        ContractAddress(HashOutput([33; 32])),
        entry_hash,
        true,
        "13",
    );
    check(&wrong_target, &parent_circuit).unwrap();
    assert!(assemble(&wrong_target).is_err());

    let inactive = prepare_parent(child, entry_hash, false, "13");
    check(&inactive, &parent_circuit).unwrap();
    assert!(inactive.after.effects.claimed_contract_calls.is_empty());
    assert!(assemble(&inactive).is_err());
}

#[test]
fn native_intent_assembles_a_call_forest_and_rejects_unmatched_claims() {
    let (caller_plan, caller_circuit) = caller_fixture();
    let (callee_plan, callee_circuit) = callee_fixture();
    let caller_address = ContractAddress(HashOutput([7; 32]));
    let callee_address = ContractAddress(HashOutput([42; 32]));
    let caller_state = create_state(
        &caller_plan,
        &BTreeMap::from([("marker".into(), json!("9"))]),
    )
    .unwrap();
    let callee_state = create_state(
        &callee_plan,
        &BTreeMap::from([
            ("balance".into(), json!("10")),
            ("count".into(), json!("0")),
        ]),
    )
    .unwrap();
    let callee_entry = EntryPointBuf::from(b"advance".to_vec());
    let callee_execution = prepare(
        &callee_plan,
        &callee_inputs(),
        &callee_state,
        &INITIAL_PARAMETERS,
        callee_address,
    )
    .unwrap();
    check(&callee_execution, &callee_circuit).unwrap();
    assert_eq!(
        callee_execution.returns_json(),
        BTreeMap::from([
            ("balanceValue".into(), json!("13")),
            ("countValue".into(), json!("1")),
            ("enabledValue".into(), json!(false)),
        ])
    );

    let entry_hash = callee_entry.ep_hash();
    let caller_execution = prepare(
        &caller_plan,
        &caller_inputs(callee_address.0, entry_hash, true),
        &caller_state,
        &INITIAL_PARAMETERS,
        caller_address,
    )
    .unwrap();
    assert_eq!(caller_execution.after.state, caller_state);
    assert_eq!(
        caller_execution.returns_json(),
        BTreeMap::from([("didClaim".into(), json!(true))])
    );
    let callee = || {
        checked_call(
            &callee_execution,
            &callee_circuit,
            callee_state.clone(),
            callee_address,
            callee_entry.clone(),
            Fr::from(101u64),
        )
    };
    let caller = |execution| {
        checked_call(
            execution,
            &caller_circuit,
            caller_state.clone(),
            caller_address,
            EntryPointBuf::from(b"claim".to_vec()),
            Fr::from(53u64),
        )
    };
    let assemble = |calls: &[CheckedNativeCall<'_>]| {
        assemble_checked_calls(calls, &INITIAL_PARAMETERS, 1_800_000_000, &mut OsRng)
    };
    let independent_address = ContractAddress(HashOutput([12; 32]));
    let independent_execution = prepare(
        &callee_plan,
        &callee_inputs(),
        &callee_state,
        &INITIAL_PARAMETERS,
        independent_address,
    )
    .unwrap();
    let independent = || {
        checked_call(
            &independent_execution,
            &callee_circuit,
            callee_state.clone(),
            independent_address,
            callee_entry.clone(),
            Fr::from(102u64),
        )
    };
    let mut with_balance = callee();
    with_balance.initial_context.call_context.balance = [(
        coin_structure::coin::TokenType::Unshielded(coin_structure::coin::NIGHT),
        17,
    )]
    .into_iter()
    .collect();
    let offer_bytes = with_balance
        .composition_offer(&INITIAL_PARAMETERS)
        .unwrap()
        .public_bytes()
        .unwrap();
    let offer =
        noctium_runtime::assembly::CompositionOffer::from_public_bytes(&offer_bytes).unwrap();
    assert_eq!(offer.public_bytes().unwrap(), offer_bytes);
    let mut extra = offer_bytes;
    extra.push(0);
    assert!(noctium_runtime::assembly::CompositionOffer::from_public_bytes(&extra).is_err());

    let intent = assemble(&[caller(&caller_execution), callee(), independent()]).unwrap();
    let assembled: Vec<_> = intent.calls().collect();
    assert_eq!(
        assembled.iter().map(|c| c.address).collect::<Vec<_>>(),
        [caller_address, callee_address, independent_address]
    );
    let ProofPreimageVersioned::V2(preimage) = &assembled[1].proof else {
        panic!("expected a V2 preimage");
    };
    assert_eq!(preimage.inputs, [Fr::from(3u64)]);
    assert_eq!(
        preimage.key_location.0,
        format!("{}:advance", hex::encode(callee_address.0.0))
    );
    assert!(assembled[0].calls(assembled[1]));
    assert!(!assembled[0].calls(assembled[2]));
    assert!(assemble(&[callee(), caller(&caller_execution)]).is_err());
    assert!(assemble(&[caller(&caller_execution)]).is_err());
    assert!(assemble(&[callee(), callee()]).is_err());

    let wrong_tuple = prepare(
        &caller_plan,
        &caller_inputs(HashOutput([43; 32]), entry_hash, true),
        &caller_state,
        &INITIAL_PARAMETERS,
        caller_address,
    )
    .unwrap();
    assert!(assemble(&[caller(&wrong_tuple), callee()]).is_err());

    let wrong_entry = EntryPointBuf::from(b"withdraw".to_vec()).ep_hash();
    let wrong_claims = [
        ("entryHash", bytes32(wrong_entry)),
        ("argument", json!("4")),
        ("expectedBalance", json!("14")),
    ]
    .map(|(field, value)| {
        let mut inputs = caller_inputs(callee_address.0, entry_hash, true);
        inputs.insert(field.into(), value);
        let wrong_claim = prepare(
            &caller_plan,
            &inputs,
            &caller_state,
            &INITIAL_PARAMETERS,
            caller_address,
        )
        .unwrap();
        (field, wrong_claim)
    });
    for (field, wrong_claim) in &wrong_claims {
        check(wrong_claim, &caller_circuit).unwrap();
        assert_eq!(
            assemble(&[caller(wrong_claim), callee()])
                .err()
                .unwrap()
                .to_string(),
            "contract claim has no matching later call in this intent",
            "unexpected result for a claim with the wrong {field}"
        );
    }

    let renamed_execution = as_other_operation(
        prepare(
            &callee_plan,
            &callee_inputs(),
            &callee_state,
            &INITIAL_PARAMETERS,
            callee_address,
        )
        .unwrap(),
    );
    let mut other_entrypoint = callee();
    other_entrypoint.entry_point = other_entry();
    refused(
        assemble(&[caller(&caller_execution), other_entrypoint]),
        OTHER_ENTRYPOINT,
    );
    let mut other_operation = callee();
    other_operation.entry_point = other_entry();
    other_operation.execution = &renamed_execution;
    refused(
        assemble(&[caller(&caller_execution), other_operation]),
        UNMATCHED_CLAIM,
    );

    let second_parent_address = ContractAddress(HashOutput([13; 32]));
    let second_parent_execution = prepare(
        &caller_plan,
        &caller_inputs(callee_address.0, entry_hash, true),
        &caller_state,
        &INITIAL_PARAMETERS,
        second_parent_address,
    )
    .unwrap();
    check(&second_parent_execution, &caller_circuit).unwrap();
    let second_parent = checked_call(
        &second_parent_execution,
        &caller_circuit,
        caller_state.clone(),
        second_parent_address,
        EntryPointBuf::from(b"claim".to_vec()),
        Fr::from(107u64),
    );
    let multiple_claims = assemble(&[caller(&caller_execution), second_parent, callee()])
        .err()
        .unwrap()
        .to_string();
    assert!(
        multiple_claims == "contract call has multiple claims"
            || multiple_claims == "official native call forest partition failed",
        "unexpected multiple-parent rejection: {multiple_claims}"
    );

    let prepare_inactive = || {
        prepare(
            &caller_plan,
            &caller_inputs(callee_address.0, entry_hash, false),
            &caller_state,
            &INITIAL_PARAMETERS,
            caller_address,
        )
        .unwrap()
    };
    let inactive = prepare_inactive();
    check(&inactive, &caller_circuit).unwrap();
    assert!(inactive.after.effects.claimed_contract_calls.is_empty());
    assert_eq!(
        inactive.returns_json(),
        BTreeMap::from([("didClaim".into(), json!(false))])
    );
    assert_eq!(
        inactive
            .activity_schedule
            .iter()
            .filter_map(|skip| *skip)
            .collect::<Vec<_>>(),
        [1, 4, 1, 1, 11, 2, 2, 1, 1]
    );
    assert!(assemble(&[caller(&inactive)]).is_ok());

    let mut forged_inactive = prepare_inactive();
    forged_inactive.after.effects = caller_execution.after.effects.clone();
    let mut forged = caller(&forged_inactive);
    forged.initial_context.effects = caller_execution.after.effects.clone();
    refused(
        assemble(&[forged, callee()]),
        "native intent requires a fresh effects context for each call",
    );
}

#[test]
#[ignore = "requires fresh ImmediateCallerForest artifacts in NOCTIUM_IMMEDIATE_CALLER_FOREST_DIR"]
fn address_reentry_rejects_distinct_call_indices() -> anyhow::Result<()> {
    use coin_structure::coin::PublicAddress;
    use noctium_runtime::{prepare_with_context, proof::IndependentComposition};

    let directory = PathBuf::from(env::var("NOCTIUM_IMMEDIATE_CALLER_FOREST_DIR")?);
    let load = |stem: &str| -> anyhow::Result<(Plan, IrSource)> {
        let plan =
            serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
        let circuit = IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
        Ok((plan, circuit))
    };
    let (root_plan, root_ir) = load("ForestRoot.start")?;
    let (middle_plan, middle_ir) = load("ForestMiddle.forward")?;
    let (leaf_plan, leaf_ir) = load("ForestLeaf.inspect")?;
    let a = ContractAddress(HashOutput([11; 32]));
    let b = ContractAddress(HashOutput([22; 32]));
    let c = ContractAddress(HashOutput([33; 32]));
    let initial = BTreeMap::from([("seen".into(), bytes32(c.0))]);
    for (middle, leaf) in [(b, c), (a, c), (b, a)] {
        let root_context = QueryContext::new(create_state(&root_plan, &BTreeMap::new())?, a);
        let mut middle_context = QueryContext::new(create_state(&middle_plan, &initial)?, middle);
        middle_context.call_context.caller = Some(PublicAddress::Contract(a));
        let mut leaf_context = QueryContext::new(create_state(&leaf_plan, &initial)?, leaf);
        leaf_context.call_context.caller = Some(PublicAddress::Contract(middle));
        let leaf_inputs = BTreeMap::from([("enabled".into(), json!(true))]);
        let mut middle_inputs = leaf_inputs.clone();
        middle_inputs.extend([
            ("targetC".into(), bytes32(leaf.0)),
            ("openingBC".into(), json!("202")),
            ("expectedC".into(), bytes32(middle.0)),
        ]);
        let mut root_inputs = middle_inputs.clone();
        root_inputs.extend([
            ("targetB".into(), bytes32(middle.0)),
            ("openingAB".into(), json!("101")),
            ("expectedB".into(), bytes32(a.0)),
        ]);
        let executions = [
            (&root_plan, &root_inputs, root_context, &root_ir, 73u64),
            (
                &middle_plan,
                &middle_inputs,
                middle_context,
                &middle_ir,
                101,
            ),
            (&leaf_plan, &leaf_inputs, leaf_context, &leaf_ir, 202),
        ]
        .map(|(plan, inputs, context, circuit, opening)| {
            let execution =
                prepare_with_context(plan, inputs, context.clone(), &INITIAL_PARAMETERS).unwrap();
            (execution, context, circuit, &plan.entrypoint, opening)
        });
        let calls = executions
            .each_ref()
            .map(
                |(execution, context, circuit, entry, opening)| CheckedNativeCall {
                    execution,
                    circuit,
                    initial_context: context.clone(),
                    entry_point: EntryPointBuf(entry.as_bytes().to_vec()),
                    communication_commitment_rand: Fr::from(*opening),
                },
            );
        let offers = calls
            .iter()
            .map(|call| call.composition_offer(&INITIAL_PARAMETERS))
            .collect::<anyhow::Result<Vec<_>>>()?;
        let mut ledger = LedgerState::<Db>::new("local");
        ledger.parameters = storage::arena::Sp::new(INITIAL_PARAMETERS.clone());
        let assembly =
            assemble_checked_calls(&calls, &INITIAL_PARAMETERS, 1_800_000_000, &mut OsRng);
        let draft = IndependentComposition::freeze(&offers, &ledger, 1_800_000_000, &mut OsRng);
        if middle == a || leaf == a {
            assert_eq!(
                assembly.err().expect("reentry must reject").to_string(),
                "contract call reenters an ancestor address"
            );
            assert_eq!(
                draft.err(),
                Some(noctium_runtime::proof::Error::InvalidIntent)
            );
        } else {
            assert_eq!(assembly?.calls().count(), 3);
            assert_eq!(draft.unwrap().draft().calls().len(), 3);
        }
    }
    Ok(())
}

struct Operation {
    bundle: VerifiedBundle,
    plan: Plan,
    circuit: IrSource,
    entry: EntryPointBuf,
    deploy: ContractDeploy<Db>,
    srs: TrustedParameters,
}

impl Operation {
    fn load(role: &str, entry: &str, state: BTreeMap<String, Json>) -> Self {
        Self::load_with(role, entry, |plan| create_state(plan, &state).unwrap())
    }

    #[cfg(feature = "localnet")]
    fn deploy(role: &str, entry: &str, arguments: BTreeMap<String, Json>) -> Self {
        Self::load_with(role, entry, |plan| {
            noctium_runtime::constructor::deployment_state(plan, &arguments).unwrap()
        })
    }

    fn load_with(role: &str, entry: &str, initial: impl FnOnce(&Plan) -> ChargedState<Db>) -> Self {
        let root = PathBuf::from(env::var_os("NOCTIUM_COMPOSITION_BUNDLES").unwrap());
        let role_upper = role.to_ascii_uppercase();
        let pin = env::var(format!("NOCTIUM_COMPOSITION_{role_upper}_SHA256")).unwrap();
        let bundle = verify(&root.join(format!("{role}-bundle")), Some(&pin)).unwrap();
        let plan = serde_json::from_slice::<Plan>(bundle.file(Role::Plan).unwrap()).unwrap();
        let circuit = IrSource::load(bundle.file(Role::Circuit).unwrap()).unwrap();
        let dir = PathBuf::from(env::var_os("NOCTIUM_COMPOSITION_SRS").unwrap());
        let srs = TrustedParameters::from_bytes(
            &fs::read(dir.join(format!("bls_midnight_2p{}", circuit.k()))).unwrap(),
            circuit.k(),
            &env::var(format!("NOCTIUM_COMPOSITION_{role_upper}_SRS_SHA256")).unwrap(),
        )
        .unwrap();
        let verifier = bundle.check_keys(&srs).unwrap();
        let entry = EntryPointBuf(entry.as_bytes().to_vec());
        let mut contract = ContractState::<Db>::default();
        contract.data = initial(&plan);
        contract.operations = contract
            .operations
            .insert(entry.clone(), verifier.operation());
        let deploy = ContractDeploy::new(&mut OsRng, contract);
        Self {
            bundle,
            plan,
            circuit,
            entry,
            deploy,
            srs,
        }
    }

    fn proof_selection(&self) -> CompositionMaterial<'_> {
        CompositionMaterial {
            bundle: &self.bundle,
            parameters: &self.srs,
        }
    }
}

struct Pair {
    caller: Operation,
    callee: Operation,
}

impl Pair {
    fn load() -> Self {
        Self {
            caller: Operation::load(
                "caller",
                "claim",
                BTreeMap::from([("marker".into(), json!("9"))]),
            ),
            callee: Operation::load(
                "callee",
                "advance",
                BTreeMap::from([
                    ("balance".into(), json!("10")),
                    ("count".into(), json!("0")),
                ]),
            ),
        }
    }

    fn intent(
        &self,
        ledger: &LedgerState<Db>,
        ttl: u64,
    ) -> noctium_runtime::assembly::NativeIntent {
        let address = self.callee.deploy.address();
        self.intent_with_inputs(
            ledger,
            ttl,
            caller_inputs(address.0, self.callee.entry.ep_hash(), true),
            callee_inputs(),
        )
    }

    fn intent_with_inputs(
        &self,
        ledger: &LedgerState<Db>,
        ttl: u64,
        caller_inputs: BTreeMap<String, Json>,
        callee_inputs: BTreeMap<String, Json>,
    ) -> noctium_runtime::assembly::NativeIntent {
        let mut calls = Vec::new();
        let mut executions = Vec::new();
        for (operation, inputs, opening) in [
            (&self.caller, caller_inputs, 53u64),
            (&self.callee, callee_inputs, 101u64),
        ] {
            let address = operation.deploy.address();
            let data = ledger.contract.get(&address).unwrap().data.clone();
            executions.push((
                operation,
                address,
                prepare(&operation.plan, &inputs, &data, &ledger.parameters, address).unwrap(),
                data,
                Fr::from(opening),
            ));
        }
        for (operation, address, execution, data, opening) in &executions {
            calls.push(checked_call(
                execution,
                &operation.circuit,
                data.clone(),
                *address,
                operation.entry.clone(),
                *opening,
            ));
        }
        assemble_checked_calls(&calls, &ledger.parameters, ttl, &mut OsRng).unwrap()
    }

    fn materials(&self) -> [CompositionMaterial<'_>; 2] {
        [self.caller.proof_selection(), self.callee.proof_selection()]
    }
}

#[test]
#[ignore = "requires independently pinned caller/callee bundles and their native SRS files"]
fn composed_intent_attaches_both_proofs_against_installed_keys() {
    use base_crypto::time::Timestamp;
    use futures::{executor::block_on, future::pending};
    use ledger::{
        structure::{StandardTransaction, Transaction},
        verify::WellFormedStrictness,
    };
    use noctium_runtime::proof::Error;
    use rand::{SeedableRng, rngs::StdRng};

    let pair = Pair::load();
    let mut ledger = LedgerState::<Db>::new("local");
    let mut ledger_parameters = ledger::structure::INITIAL_PARAMETERS.clone();
    ledger_parameters.fee_prices.overall_price =
        base_crypto::cost_model::FixedPoint::from_u64_div(42, 1);
    ledger.parameters = storage::arena::Sp::new(ledger_parameters);
    for operation in [&pair.caller, &pair.callee] {
        ledger.contract = ledger.contract.insert(
            operation.deploy.address(),
            operation.deploy.initial_state.clone(),
        );
    }
    let before = 1_800_000_000;
    let intent = pair.intent(&ledger, before + 30);

    let mut wrong_ledger = ledger.clone();
    let mut wrong_callee = pair.callee.deploy.initial_state.clone();
    let wrong_verifier = serialize::tagged_deserialize::<VerifierKey>(
        &mut pair.caller.bundle.file(Role::VerifierKey).unwrap(),
    )
    .unwrap();
    wrong_callee.operations = wrong_callee.operations.insert(
        pair.callee.entry.clone(),
        ContractOperation::new(Some(wrong_verifier), None),
    );
    wrong_ledger.contract = wrong_ledger
        .contract
        .insert(pair.callee.deploy.address(), wrong_callee);
    assert_eq!(
        PreparedComposition::from_intent(intent.clone(), &wrong_ledger, &pair.materials()).err(),
        Some(Error::BindingMismatch)
    );
    let prepared = PreparedComposition::from_intent(intent, &ledger, &pair.materials()).unwrap();
    let proved = block_on(prepared.prove_locally(OsRng, pending())).unwrap();
    let tx = Transaction::Standard(StandardTransaction {
        network_id: ledger.network_id.clone(),
        binding_randomness: proved.native().binding_commitment,
        intents: [(1, proved.native().clone())].into_iter().collect(),
        guaranteed_coins: None,
        fallible_coins: Default::default(),
    });
    let mut strictness = WellFormedStrictness::default();
    strictness.enforce_balancing = false;
    tx.seal(StdRng::from_entropy())
        .well_formed(&ledger, strictness, Timestamp::from_secs(before))
        .unwrap();
}

#[cfg(feature = "localnet")]
#[path = "native_composition/exchanged_proofs.rs"]
mod exchanged_proofs;
#[cfg(feature = "localnet")]
#[path = "native_composition/owner.rs"]
mod owner;

#[cfg(feature = "localnet")]
#[test]
#[ignore = "needs caller and callee bundles with real keys and a funded local node"]
fn composed_intent_finalizes_both_contract_states_on_localnet() {
    run_local_composition(LocalCase::Plain);
}

#[cfg(feature = "localnet")]
#[test]
#[ignore = "needs two separately prepared calls with real keys and a funded local node"]
fn independent_processes_compose_on_localnet() {
    run_local_composition(LocalCase::Independent);
}

#[cfg(feature = "localnet")]
#[test]
#[ignore = "needs the three registry bundles with real keys and a funded local node"]
fn registry_rotation_routes_two_finalized_calls_without_redeploying() {
    run_local_composition(LocalCase::Registry);
}

#[cfg(feature = "localnet")]
#[test]
#[ignore = "needs the caller bundles with real keys and a funded local node"]
fn composed_call_finalizes_with_a_ledger_authenticated_parent() {
    run_local_composition(LocalCase::Caller);
}

#[cfg(feature = "localnet")]
#[test]
#[ignore = "uses the isolated development wallet and typed caller composition bundles"]
fn composed_call_claims_typed_caller_outputs_and_rejects_a_wrong_parent() {
    run_local_composition(LocalCase::TypedCaller);
}

#[cfg(feature = "localnet")]
#[test]
#[ignore = "needs the typed reference bundles with real keys and a funded local node"]
fn stored_typed_contract_reference_finalizes_record_key_route() {
    run_local_composition(LocalCase::TypedReference);
}

#[cfg(feature = "localnet")]
#[test]
#[ignore = "needs the aggregate result bundles with real keys and a funded local node"]
fn composed_call_finalizes_with_named_aggregate_results() {
    run_local_composition(LocalCase::Aggregate);
}

#[cfg(feature = "localnet")]
#[test]
#[ignore = "uses the isolated development wallet and typed interface bundles"]
fn interface_selected_aggregate_call_observes_both_states_and_rejects_mismatch() {
    run_local_composition(LocalCase::Interface);
}

#[cfg(feature = "localnet")]
enum LocalCase {
    Plain,
    Independent,
    Registry,
    Caller,
    TypedCaller,
    TypedReference,
    Aggregate,
    Interface,
}

#[cfg(feature = "localnet")]
fn run_local_composition(case: LocalCase) {
    use base_crypto::time::Timestamp;
    use futures::{executor::block_on, future::pending};
    use noctium_runtime::{
        assembly::NativeIntent,
        client::{ChainAdapter, FinalizedReceipt, NetworkPolicy, Submission},
        funding::{CONTRACT_SEGMENT, FeePolicy, UnsealedTransaction},
        localnet::{DevelopmentFunding, ExplicitSeal, Node, ProofCache},
    };
    use rand::{SeedableRng, rngs::StdRng};
    use sha2::{Digest, Sha256};
    use std::time::{Duration, Instant};

    block_on(async {
        let policy = development_policy();
        let node = Node::connect(
            &env::var("NOCTIUM_COMPOSITION_NODE").unwrap(),
            policy.clone(),
            Duration::from_secs(30),
            64 * 1024 * 1024,
            100_000,
        )
        .unwrap();
        let mut seed = [0u8; 32];
        seed[31] = 1;
        node.attach_dust_seed(&seed).unwrap();
        let cache = ProofCache::new(
            PathBuf::from(env::var_os("NOCTIUM_COMPOSITION_SRS").unwrap()),
            "https://srs.midnight.network/".parse().unwrap(),
        )
        .unwrap();
        let dust = cache.dust().await.unwrap();
        let dust_srs = cache.parameters(dust.k()).await.unwrap();
        eprintln!("sync localnet");
        let snapshot = node.sync().unwrap();
        let submitted = std::cell::RefCell::new(Vec::new());
        let funding = || {
            DevelopmentFunding::new(
                &node,
                &dust,
                &dust_srs,
                FeePolicy {
                    max_dust: policy.max_dust,
                    margin_blocks: 3,
                    max_spends: 8,
                },
                StdRng::from_entropy(),
            )
        };
        let signer = || {
            ExplicitSeal::new(
                |_: &UnsealedTransaction, actual: &NetworkPolicy| actual == &policy,
                StdRng::from_entropy(),
            )
        };
        let submit =
            async |intent: noctium_runtime::client::TransactionSource<'_>| -> FinalizedReceipt {
                let bound = intent
                    .bind(policy.clone(), &node, &funding(), &signer())
                    .await
                    .unwrap();
                eprintln!("submit {}", bound.transaction_id());
                assert!(!matches!(
                    node.submit(&bound).await.unwrap(),
                    Submission::Rejected
                ));
                let deadline = Instant::now() + Duration::from_secs(120);
                loop {
                    if let Some(receipt) = node.finalized_receipt(&bound).unwrap() {
                        bound.check_receipt(&receipt).unwrap();
                        submitted.replace(bound.bytes().to_vec());
                        return receipt;
                    }
                    assert!(Instant::now() < deadline, "localnet finality timeout");
                    std::thread::sleep(Duration::from_secs(2));
                }
            };

        let ttl = snapshot.block.tblock.to_secs() + 1800;
        let deploy = async |deployment: &ContractDeploy<Db>| {
            let intent = NativeIntent::empty(&mut OsRng, Timestamp::from_secs(ttl))
                .add_deploy(deployment.clone());
            let provider = zswap::prove::zkir_v4::ZkirV4ProvingProvider {
                rng: StdRng::from_entropy(),
                resolver: &dust,
                params: &dust_srs,
            };
            let (_, deployment) = intent
                .prove(
                    CONTRACT_SEGMENT,
                    provider,
                    &snapshot.state.parameters.cost_model.runtime_cost_model,
                )
                .await
                .unwrap();
            submit((&deployment).into()).await
        };
        match case {
            LocalCase::Plain
            | LocalCase::Independent
            | LocalCase::Aggregate
            | LocalCase::Interface => {}
            LocalCase::Registry => return qualify_registry(&node, deploy, submit).await,
            LocalCase::Caller => return qualify_caller(&node, deploy, submit).await,
            LocalCase::TypedCaller => return qualify_typed_caller(&node, deploy, submit).await,
            LocalCase::TypedReference => {
                return qualify_stored_typed_reference(&node, deploy, submit).await;
            }
        }
        let independent = matches!(case, LocalCase::Independent);
        let aggregate = matches!(case, LocalCase::Aggregate);
        let interface = matches!(case, LocalCase::Interface);
        let mut owners = independent.then(owner::Owners::spawn);
        let pair = if let Some(owners) = &owners {
            let caller_state =
                BTreeMap::from([("acceptedCredential".into(), owners.credentials[0].clone())]);
            let callee_state = BTreeMap::from([
                ("balance".into(), json!("10")),
                ("acceptedCredential".into(), owners.credentials[1].clone()),
            ]);
            Pair {
                caller: Operation::deploy("caller", "claim", caller_state),
                callee: Operation::deploy("callee", "advance", callee_state),
            }
        } else if aggregate {
            let callee = Operation::load("callee", "inspectPayment", BTreeMap::new());
            let caller = Operation::deploy(
                "caller",
                "claim",
                BTreeMap::from([("route".into(), bytes32(callee.deploy.address().0))]),
            );
            Pair { caller, callee }
        } else if interface {
            let callee = Operation::load(
                "callee",
                "claim",
                BTreeMap::from([("calls".into(), json!("0"))]),
            );
            let caller = Operation::deploy(
                "caller",
                "claim",
                BTreeMap::from([("route".into(), bytes32(callee.deploy.address().0))]),
            );
            Pair { caller, callee }
        } else {
            Pair::load()
        };
        let mut refusals = refusal::Refusals::default();
        let mut deployment_receipts = Vec::new();
        for operation in [&pair.caller, &pair.callee] {
            deployment_receipts.push(deploy(&operation.deploy).await);
        }
        let live = node.sync().unwrap();
        let ttl = live.block.tblock.to_secs() + 1800;
        let (proved, exchange) = if let Some(owners) = &mut owners {
            let (proved, exchange) = owners.compose(&pair, &live.state, ttl, &mut refusals);
            (proved, Some(exchange))
        } else {
            let intent = if aggregate {
                pair.intent_with_inputs(
                    &live.state,
                    ttl,
                    BTreeMap::from([
                        ("opening".into(), json!("101")),
                        ("amount".into(), json!("300")),
                        ("approved".into(), json!(true)),
                        (
                            "expectedMemo".into(),
                            json!({"kind":"bytes","values":[12,42]}),
                        ),
                    ]),
                    BTreeMap::from([(
                        "frame".into(),
                        json!({"kind":"bytes","values":wire_frames::wire_frames("payment").unwrap().0}),
                    )]),
                )
            } else if interface {
                let caller_inputs = interface_caller_inputs("7");
                let callee_inputs = interface_callee_inputs();
                let wrong_caller_inputs = interface_caller_inputs("8");
                let caller_address = pair.caller.deploy.address();
                let callee_address = pair.callee.deploy.address();
                let caller_data = live
                    .state
                    .contract
                    .get(&caller_address)
                    .unwrap()
                    .data
                    .clone();
                let callee_data = live
                    .state
                    .contract
                    .get(&callee_address)
                    .unwrap()
                    .data
                    .clone();
                let wrong_caller = prepare(
                    &pair.caller.plan,
                    &wrong_caller_inputs,
                    &caller_data,
                    &live.state.parameters,
                    caller_address,
                )
                .unwrap();
                let callee_execution = prepare(
                    &pair.callee.plan,
                    &callee_inputs,
                    &callee_data,
                    &live.state.parameters,
                    callee_address,
                )
                .unwrap();
                let wrong_calls = [
                    checked_call(
                        &wrong_caller,
                        &pair.caller.circuit,
                        caller_data,
                        caller_address,
                        pair.caller.entry.clone(),
                        Fr::from(53u64),
                    ),
                    checked_call(
                        &callee_execution,
                        &pair.callee.circuit,
                        callee_data,
                        callee_address,
                        pair.callee.entry.clone(),
                        Fr::from(101u64),
                    ),
                ];
                refusals.add(
                    "a caller that claims another result",
                    assemble_checked_calls(&wrong_calls, &live.state.parameters, ttl, &mut OsRng),
                    UNMATCHED_CLAIM,
                );
                pair.intent_with_inputs(&live.state, ttl, caller_inputs, callee_inputs)
            } else {
                pair.intent(&live.state, ttl)
            };
            let prepared =
                PreparedComposition::from_intent(intent, &live.state, &pair.materials()).unwrap();
            (
                prepared.prove_locally(OsRng, pending()).await.unwrap(),
                None,
            )
        };
        let contracts = [pair.caller.deploy.address(), pair.callee.deploy.address()];
        let refused_by_node = exchanged_proofs::refused_by_the_node(
            &node,
            funding,
            signer,
            proved.native(),
            contracts,
        )
        .await;
        let receipt = submit((&proved).into()).await;
        assert_eq!(
            receipt.contract_address,
            hex::encode(pair.caller.deploy.address().0.0)
        );
        if interface {
            let expected_caller = create_state(
                &pair.caller.plan,
                &BTreeMap::from([
                    ("route".into(), bytes32(pair.callee.deploy.address().0)),
                    ("calls".into(), json!("1")),
                ]),
            )
            .unwrap();
            assert_eq!(
                serialize::tagged_deserialize::<ContractState<Db>>(
                    &mut receipt.contract_state.as_slice()
                )
                .unwrap()
                .data,
                expected_caller
            );
        } else {
            assert_eq!(
                receipt.contract_state,
                deployment_receipts[0].contract_state
            );
        }
        let address = hex::encode(pair.callee.deploy.address().0.0);
        let bytes = &receipt.secondary_states[&address];
        let callee_state =
            serialize::tagged_deserialize::<ContractState<Db>>(&mut bytes.as_slice()).unwrap();
        let mut expected_state = if interface {
            BTreeMap::from([("calls".into(), json!("1"))])
        } else {
            BTreeMap::from([
                ("balance".into(), json!("13")),
                ("count".into(), json!("1")),
            ])
        };
        if let Some(owners) = &owners {
            expected_state.insert("acceptedCredential".into(), owners.credentials[1].clone());
        }
        let mut callee_receipt =
            json!({"address": address, "stateSha256": hex::encode(Sha256::digest(bytes))});
        if aggregate {
            assert_eq!(bytes, &deployment_receipts[1].contract_state);
        } else {
            let expected = create_state(&pair.callee.plan, &expected_state).unwrap();
            assert_eq!(callee_state.data, expected);
            if interface {
                callee_receipt["calls"] = json!("1");
            } else {
                callee_receipt["balance"] = json!("13");
                callee_receipt["count"] = json!("1");
            }
        }
        let mut report = recorded_receipt::recorded(&receipt);
        let summary = json!({
            "transactionHex": hex::encode(submitted.take()),
            "independentProvers": independent,
            "publicExchange": exchange,
            "refused": refusals.reasons(),
            "refusedByNode": refused_by_node,
            "deployments": deployment_receipts.iter().map(|r| json!({
                "address": r.contract_address, "height": r.height, "transactionId":r.transaction_id,
                "blockHash":r.block_hash,
            })).collect::<Vec<_>>(),
            "caller": {"address": receipt.contract_address, "stateSha256": hex::encode(Sha256::digest(&receipt.contract_state))},
            "callee": callee_receipt,
        });
        report.extend(summary.as_object().unwrap().clone());
        eprintln!("{}", Json::Object(report));
    });
}

#[cfg(feature = "localnet")]
fn development_policy() -> noctium_runtime::client::NetworkPolicy {
    noctium_runtime::client::NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: "1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf".into(),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: noctium_runtime::profile::NAME.into(),
        max_dust: 10u128.pow(22),
    }
}

#[cfg(feature = "localnet")]
async fn qualify_caller(
    node: &noctium_runtime::localnet::Node,
    deploy: impl AsyncFn(&ContractDeploy<Db>) -> noctium_runtime::client::FinalizedReceipt,
    submit: impl AsyncFn(
        noctium_runtime::client::TransactionSource<'_>,
    ) -> noctium_runtime::client::FinalizedReceipt,
) {
    use noctium_runtime::assembly::continuation::{Material, prepare_and_prove};

    let caller = Operation::load(
        "caller",
        "forward",
        BTreeMap::from([("marker".into(), json!("0"))]),
    );
    let parent = caller.deploy.address();
    let callee_state = |balance| {
        BTreeMap::from([
            ("permitted".into(), bytes32(parent.0)),
            ("enforce".into(), json!(true)),
            ("balance".into(), json!(balance)),
        ])
    };
    let callee = Operation::deploy("callee", "move", callee_state("10"));
    let child = callee.deploy.address();
    let parent_deployed = deploy(&caller.deploy).await;
    let child_deployed = deploy(&callee.deploy).await;
    let live = node.sync().unwrap();
    let (proved, outputs) = prepare_and_prove(
        &live,
        parent,
        &Material {
            bundle: caller.bundle,
            parameters: caller.srs,
        },
        &BTreeMap::from([
            ("target".into(), bytes32(child.0)),
            ("enabled".into(), json!(true)),
            ("amount".into(), json!("3")),
        ]),
        live.block.tblock.to_secs() + 1800,
        |address, method| {
            assert_eq!(address, child);
            assert_eq!(method, "move");
            Ok(Material {
                bundle: callee.bundle,
                parameters: callee.srs,
            })
        },
    )
    .await
    .unwrap();
    assert_eq!(outputs["result"], json!("13"));
    let receipt = submit((&proved).into()).await;
    let address = hex::encode(child.0.0);
    let bytes = &receipt.secondary_states[&address];
    let state = serialize::tagged_deserialize::<ContractState<Db>>(&mut bytes.as_slice()).unwrap();
    assert_eq!(receipt.contract_address, hex::encode(parent.0.0));
    let mut expected = caller.deploy.initial_state.clone();
    expected.data = create_state(
        &caller.plan,
        &BTreeMap::from([("marker".into(), json!("13"))]),
    )
    .unwrap();
    assert_eq!(
        receipt.contract_state,
        noctium_runtime::deployment_audit::encode(&expected).unwrap()
    );
    assert_eq!(
        state.data,
        create_state(&callee.plan, &callee_state("13")).unwrap()
    );
    eprintln!(
        "{}",
        json!({
            "genesis": receipt.chain.genesis, "profile": receipt.chain.profile, "height": receipt.height,
            "blockHash": receipt.block_hash, "transactionId": receipt.transaction_id, "extrinsicHash": receipt.extrinsic_hash,
            "caller": {"address":receipt.contract_address,"deploymentHeight":parent_deployed.height},
            "callee": {"address":address,"deploymentHeight":child_deployed.height,"balance":"13"},
        })
    );
}

#[cfg(feature = "localnet")]
async fn qualify_typed_caller(
    node: &noctium_runtime::localnet::Node,
    deploy: impl AsyncFn(&ContractDeploy<Db>) -> noctium_runtime::client::FinalizedReceipt,
    submit: impl AsyncFn(
        noctium_runtime::client::TransactionSource<'_>,
    ) -> noctium_runtime::client::FinalizedReceipt,
) {
    use coin_structure::coin::PublicAddress;
    use futures::future::pending;
    use noctium_runtime::prepare_with_context;

    let reporter = Operation::load(
        "caller",
        "forward",
        BTreeMap::from([("observedCaller".into(), bytes32(HashOutput([0; 32])))]),
    );
    let reporter_address = reporter.deploy.address();
    let lookup = Operation::load(
        "callee",
        "lookup",
        BTreeMap::from([("recorded".into(), json!(false))]),
    );
    let lookup_address = lookup.deploy.address();
    let reporter_deployment = deploy(&reporter.deploy).await;
    let lookup_deployment = deploy(&lookup.deploy).await;
    let live = node.sync().unwrap();
    let ttl = live.block.tblock.to_secs() + 1800;
    let reporter_data = live
        .state
        .contract
        .get(&reporter_address)
        .unwrap()
        .data
        .clone();
    let lookup_data = live
        .state
        .contract
        .get(&lookup_address)
        .unwrap()
        .data
        .clone();
    let reporter_inputs = |expected_parent: ContractAddress| {
        BTreeMap::from([
            ("target".into(), bytes32(lookup_address.0)),
            ("opening".into(), json!("101")),
            ("expectedParent".into(), bytes32(expected_parent.0)),
        ])
    };
    let lookup_inputs = BTreeMap::from([("enabled".into(), json!(true))]);
    let mut lookup_context = QueryContext::new(lookup_data.clone(), lookup_address);
    lookup_context.call_context.caller = Some(PublicAddress::Contract(reporter_address));
    let lookup_execution = prepare_with_context(
        &lookup.plan,
        &lookup_inputs,
        lookup_context.clone(),
        &live.state.parameters,
    )
    .unwrap();
    assert_eq!(
        check(&lookup_execution, &lookup.circuit).unwrap(),
        lookup_execution.activity_schedule
    );
    assert_eq!(
        lookup_execution.returns_json(),
        BTreeMap::from([
            ("hasCaller".into(), json!(true)),
            ("contractCaller".into(), json!(true)),
            ("callerContract".into(), bytes32(reporter_address.0)),
            ("callerUser".into(), bytes32(HashOutput([0; 32]))),
        ])
    );
    assert_eq!(
        lookup_execution.after.state,
        create_state(
            &lookup.plan,
            &BTreeMap::from([("recorded".into(), json!(true))])
        )
        .unwrap()
    );

    let reporter_execution = prepare(
        &reporter.plan,
        &reporter_inputs(reporter_address),
        &reporter_data,
        &live.state.parameters,
        reporter_address,
    )
    .unwrap();
    assert_eq!(
        check(&reporter_execution, &reporter.circuit).unwrap(),
        reporter_execution.activity_schedule
    );
    assert_eq!(
        reporter_execution.after.state,
        create_state(
            &reporter.plan,
            &BTreeMap::from([("observedCaller".into(), bytes32(reporter_address.0))]),
        )
        .unwrap()
    );
    let lookup_call = || CheckedNativeCall {
        execution: &lookup_execution,
        circuit: &lookup.circuit,
        initial_context: lookup_context.clone(),
        entry_point: lookup.entry.clone(),
        communication_commitment_rand: Fr::from(101u64),
    };
    let reporter_call = |execution| {
        checked_call(
            execution,
            &reporter.circuit,
            reporter_data.clone(),
            reporter_address,
            reporter.entry.clone(),
            Fr::from(73u64),
        )
    };
    let wrong_parent = ContractAddress(HashOutput([0xff; 32]));
    assert_ne!(wrong_parent, reporter_address);
    let wrong_execution = prepare(
        &reporter.plan,
        &reporter_inputs(wrong_parent),
        &reporter_data,
        &live.state.parameters,
        reporter_address,
    )
    .unwrap();
    check(&wrong_execution, &reporter.circuit).unwrap();
    let mut refusals = refusal::Refusals::default();
    refusals.add(
        "a caller that expects another parent",
        assemble_checked_calls(
            &[reporter_call(&wrong_execution), lookup_call()],
            &live.state.parameters,
            ttl,
            &mut OsRng,
        ),
        UNMATCHED_CLAIM,
    );

    let intent = assemble_checked_calls(
        &[reporter_call(&reporter_execution), lookup_call()],
        &live.state.parameters,
        ttl,
        &mut OsRng,
    )
    .unwrap();
    let selected = [reporter.proof_selection(), lookup.proof_selection()];
    let prepared = PreparedComposition::from_intent(intent, &live.state, &selected).unwrap();
    let proved = prepared.prove_locally(OsRng, pending()).await.unwrap();
    let receipt = submit((&proved).into()).await;

    let expected_reporter = create_state(
        &reporter.plan,
        &BTreeMap::from([("observedCaller".into(), bytes32(reporter_address.0))]),
    )
    .unwrap();
    let finalized_reporter =
        serialize::tagged_deserialize::<ContractState<Db>>(&mut receipt.contract_state.as_slice())
            .unwrap();
    assert_eq!(receipt.contract_address, hex::encode(reporter_address.0.0));
    assert_eq!(finalized_reporter.data, expected_reporter);
    assert_eq!(receipt.secondary_states.len(), 1);
    let lookup_bytes = &receipt.secondary_states[&hex::encode(lookup_address.0.0)];
    let finalized_lookup =
        serialize::tagged_deserialize::<ContractState<Db>>(&mut lookup_bytes.as_slice()).unwrap();
    let expected_lookup = create_state(
        &lookup.plan,
        &BTreeMap::from([("recorded".into(), json!(true))]),
    )
    .unwrap();
    assert_eq!(finalized_lookup.data, expected_lookup);
    eprintln!(
        "{}",
        json!({
            "genesis": receipt.chain.genesis,
            "profile": receipt.chain.profile,
            "height": receipt.height,
            "blockHash": receipt.block_hash,
            "transactionId": receipt.transaction_id,
            "extrinsicHash": receipt.extrinsic_hash,
            "deployments": [
                {"role":"caller","address":hex::encode(reporter_address.0.0),"height":reporter_deployment.height,"transactionId":reporter_deployment.transaction_id},
                {"role":"callee","address":hex::encode(lookup_address.0.0),"height":lookup_deployment.height,"transactionId":lookup_deployment.transaction_id},
            ],
            "reporterObservedCaller": hex::encode(reporter_address.0.0),
            "calleeRecorded": true,
            "typedCallerReturnsMatched": true,
            "refused": refusals.reasons(),
        })
    );
}

#[cfg(feature = "localnet")]
async fn qualify_stored_typed_reference(
    node: &noctium_runtime::localnet::Node,
    deploy: impl AsyncFn(&ContractDeploy<Db>) -> noctium_runtime::client::FinalizedReceipt,
    submit: impl AsyncFn(
        noctium_runtime::client::TransactionSource<'_>,
    ) -> noctium_runtime::client::FinalizedReceipt,
) {
    let callee = Operation::load(
        "callee",
        "update",
        BTreeMap::from([("total".into(), json!("0"))]),
    );
    let mut caller = Operation::load(
        "caller",
        "forward",
        BTreeMap::from([
            ("routes".into(), json!([])),
            ("direct".into(), json!([])),
            ("nested".into(), json!([])),
        ]),
    );
    let artifacts = PathBuf::from(env::var_os("NOCTIUM_TYPED_CONTRACT_REFERENCE_DIR").unwrap());
    let put_plan: Plan = serde_json::from_slice(
        &fs::read(artifacts.join("TypedRefRecordKeyCaller.insertRoute.impact.json")).unwrap(),
    )
    .unwrap();
    let put_circuit = IrSource::load(
        fs::read(artifacts.join("TypedRefRecordKeyCaller.insertRoute.zkir"))
            .unwrap()
            .as_slice(),
    )
    .unwrap();

    let live = node.sync().unwrap();
    let target_address = callee.deploy.address();
    let key_target = ContractAddress(HashOutput([0xa7; 32]));
    assert_ne!(key_target, target_address);
    let reference = bytes32(target_address.0);
    let put_inputs = BTreeMap::from([
        ("keyTarget".into(), bytes32(key_target.0)),
        ("replacement".into(), reference.clone()),
    ]);
    let put_execution = prepare(
        &put_plan,
        &put_inputs,
        &caller.deploy.initial_state.data,
        &live.state.parameters,
        caller.deploy.address(),
    )
    .unwrap();
    check(&put_execution, &put_circuit).unwrap();

    let mut seeded_caller = caller.deploy.initial_state.clone();
    seeded_caller.data = put_execution.after.state.clone();
    caller.deploy = ContractDeploy::new(&mut OsRng, seeded_caller);
    let caller_address = caller.deploy.address();
    let deployments = [deploy(&callee.deploy).await, deploy(&caller.deploy).await];
    assert_eq!(
        deployments[0].contract_address,
        hex::encode(target_address.0.0)
    );
    assert_eq!(
        deployments[1].contract_address,
        hex::encode(caller_address.0.0)
    );

    let live = node.sync().unwrap();
    let ttl = live.block.tblock.to_secs() + 1800;
    let caller_data = live
        .state
        .contract
        .get(&caller_address)
        .expect("deployed typed-reference caller")
        .data
        .clone();
    assert_eq!(caller_data, put_execution.after.state);
    let callee_data = live
        .state
        .contract
        .get(&target_address)
        .expect("deployed typed-reference callee")
        .data
        .clone();
    let relation = call_relation::load(caller.bundle.file(Role::Plan).unwrap()).unwrap();
    let forward_inputs = BTreeMap::from([
        ("keyTarget".into(), bytes32(key_target.0)),
        ("noctium_opening_0".into(), json!("101")),
        ("amount".into(), json!("7")),
        ("noctium_result_1".into(), json!("7")),
    ]);
    let callee_inputs = BTreeMap::from([("amount".into(), json!("7"))]);
    let forward = prepare(
        &relation,
        &forward_inputs,
        &caller_data,
        &live.state.parameters,
        caller_address,
    )
    .unwrap();
    check(&forward, &caller.circuit).unwrap();
    let update = prepare(
        &callee.plan,
        &callee_inputs,
        &callee_data,
        &live.state.parameters,
        target_address,
    )
    .unwrap();
    check(&update, &callee.circuit).unwrap();
    let expected_callee = create_state(
        &callee.plan,
        &BTreeMap::from([("total".into(), json!("7"))]),
    )
    .unwrap();
    assert_eq!(update.after.state, expected_callee);
    assert_eq!(
        update.returns_json(),
        BTreeMap::from([("stored".into(), json!("7"))])
    );

    let assemble = |parent: &Execution,
                    child: &Execution,
                    child_address: ContractAddress,
                    child_entry: EntryPointBuf| {
        assemble_checked_calls(
            &[
                checked_call(
                    parent,
                    &caller.circuit,
                    caller_data.clone(),
                    caller_address,
                    EntryPointBuf(b"forward".to_vec()),
                    Fr::from(53u64),
                ),
                checked_call(
                    child,
                    &callee.circuit,
                    callee_data.clone(),
                    child_address,
                    child_entry,
                    Fr::from(101u64),
                ),
            ],
            &live.state.parameters,
            ttl,
            &mut OsRng,
        )
    };
    let wrong_target = prepare(
        &callee.plan,
        &callee_inputs,
        &callee_data,
        &live.state.parameters,
        key_target,
    )
    .unwrap();
    check(&wrong_target, &callee.circuit).unwrap();
    let mut refusals = refusal::Refusals::default();
    refusals.add(
        "a call of the record key and not of the stored target",
        assemble(&forward, &wrong_target, key_target, callee.entry.clone()),
        UNMATCHED_CLAIM,
    );
    refusals.add(
        "the declared operation under another entry point",
        assemble(&forward, &update, target_address, other_entry()),
        OTHER_ENTRYPOINT,
    );
    let undeclared = as_other_operation(
        prepare(
            &callee.plan,
            &callee_inputs,
            &callee_data,
            &live.state.parameters,
            target_address,
        )
        .unwrap(),
    );
    refusals.add(
        "a call of an operation that the reference does not declare",
        assemble(&forward, &undeclared, target_address, other_entry()),
        UNMATCHED_CLAIM,
    );
    let mut wrong_expected_inputs = forward_inputs.clone();
    wrong_expected_inputs.insert("noctium_result_1".into(), json!("8"));
    let wrong_expected = prepare(
        &relation,
        &wrong_expected_inputs,
        &caller_data,
        &live.state.parameters,
        caller_address,
    )
    .unwrap();
    check(&wrong_expected, &caller.circuit).unwrap();
    refusals.add(
        "a caller that expects another result",
        assemble(
            &wrong_expected,
            &update,
            target_address,
            callee.entry.clone(),
        ),
        UNMATCHED_CLAIM,
    );

    use noctium_runtime::assembly::continuation::{Material, prepare_and_prove};
    let parent = Material {
        bundle: caller.bundle,
        parameters: caller.srs,
    };
    let (proved, _) = prepare_and_prove(
        &live,
        caller_address,
        &parent,
        &BTreeMap::from([
            ("keyTarget".into(), bytes32(key_target.0)),
            ("amount".into(), json!("7")),
        ]),
        ttl,
        |address, method| {
            assert_eq!(address, target_address);
            assert_eq!(method, "update");
            Ok(Material {
                bundle: callee.bundle,
                parameters: callee.srs,
            })
        },
    )
    .await
    .unwrap();
    let receipt = submit((&proved).into()).await;

    assert_eq!(receipt.contract_address, hex::encode(caller_address.0.0));
    assert_eq!(receipt.secondary_states.len(), 1);
    let target_bytes = &receipt.secondary_states[&hex::encode(target_address.0.0)];
    let finalized_target =
        serialize::tagged_deserialize::<ContractState<Db>>(&mut target_bytes.as_slice()).unwrap();
    assert_eq!(finalized_target.data, expected_callee);
    assert_eq!(
        receipt.contract_state, deployments[1].contract_state,
        "forward leaves the caller's stored route unchanged"
    );
    eprintln!(
        "{}",
        json!({
            "genesis": receipt.chain.genesis,
            "profile": receipt.chain.profile,
            "height": receipt.height,
            "blockHash": receipt.block_hash,
            "transactionId": receipt.transaction_id,
            "extrinsicHash": receipt.extrinsic_hash,
            "deployments": [
                {"role":"callee","address":hex::encode(target_address.0.0),"height":deployments[0].height,"transactionId":deployments[0].transaction_id},
                {"role":"caller","address":hex::encode(caller_address.0.0),"height":deployments[1].height,"transactionId":deployments[1].transaction_id},
            ],
            "keyTarget": hex::encode(key_target.0.0),
            "replacement": hex::encode(target_address.0.0),
            "callerStateUnchanged": true,
            "calleeTotal": "7",
            "refused": refusals.reasons(),
        })
    );
}

#[cfg(feature = "localnet")]
async fn qualify_registry(
    node: &noctium_runtime::localnet::Node,
    deploy: impl AsyncFn(&ContractDeploy<Db>) -> noctium_runtime::client::FinalizedReceipt,
    submit: impl AsyncFn(
        noctium_runtime::client::TransactionSource<'_>,
    ) -> noctium_runtime::client::FinalizedReceipt,
) {
    use futures::future::pending;
    use noctium_runtime::field_decimal;
    use transient_crypto::hash::transient_hash;

    let callee = Operation::load(
        "callee",
        "store",
        BTreeMap::from([("stored".into(), json!("1"))]),
    );
    let first = callee.deploy.address();
    let replacement = ContractDeploy::new(&mut OsRng, callee.deploy.initial_state.clone());
    let second = replacement.address();
    assert_ne!(first, second);
    let authority = Fr::from(42u64);
    let config = |route: ContractAddress| {
        BTreeMap::from([
            ("route".into(), bytes32(route.0)),
            (
                "adminCommitment".into(),
                json!(field_decimal(transient_hash(&[authority]))),
            ),
        ])
    };
    let mut caller = Operation::deploy("caller", "claim", config(first));
    let rotate = Operation::deploy("rotate", "rotateRoute", config(first));
    let extra = rotate
        .deploy
        .initial_state
        .operations
        .get(&rotate.entry)
        .unwrap();
    let mut state = caller.deploy.initial_state.clone();
    state.operations = state
        .operations
        .insert(rotate.entry.clone(), (*extra).clone());
    caller.deploy = ContractDeploy::new(&mut OsRng, state);
    let caller_address = caller.deploy.address();
    let mut deployments = Vec::new();
    for deployment in [&callee.deploy, &replacement, &caller.deploy] {
        deployments.push(deploy(deployment).await);
    }

    let prove = async |intent, state: &LedgerState<Db>, selected: &[CompositionMaterial<'_>]| {
        let prepared = PreparedComposition::from_intent(intent, state, selected).unwrap();
        let proved = prepared.prove_locally(OsRng, pending()).await.unwrap();
        submit((&proved).into()).await
    };
    let mut field_bytes = [0u8; 32];
    field_bytes[0] = 9;
    let callee_inputs = BTreeMap::from([
        ("aux".into(), json!("7")),
        ("flag".into(), json!(true)),
        ("score".into(), json!("200")),
        (
            "payload".into(),
            json!({"kind":"bytes", "values":(0..33).collect::<Vec<u8>>()}),
        ),
        ("empty".into(), json!({"kind":"bytes", "values":[]})),
        ("scalar".into(), json!({"kind":"jubjubScalar", "value":"1"})),
        (
            "point".into(),
            json!({"kind":"jubjubPoint", "x":"0", "y":"1"}),
        ),
        (
            "field".into(),
            json!({"kind":"foreign", "type":"Secp256k1Base", "bytes":field_bytes}),
        ),
    ]);
    let claimed = |execution| (execution, callee.entry.clone());
    let call = |ledger: &LedgerState<Db>,
                ttl,
                target: ContractAddress,
                named: &dyn Fn(Execution) -> (Execution, EntryPointBuf),
                opening: u64| {
        let mut inputs = callee_inputs.clone();
        inputs.remove("aux");
        inputs.extend([
            ("opening".into(), json!(opening.to_string())),
            ("emptyAccepted".into(), json!(true)),
            ("expectedTail".into(), json!("32")),
            ("expectedScore".into(), json!("200")),
            ("expectedApproval".into(), json!(true)),
        ]);
        let caller_data = ledger.contract.get(&caller_address).unwrap().data.clone();
        let callee_data = ledger.contract.get(&target).unwrap().data.clone();
        let parent = prepare(
            &caller.plan,
            &inputs,
            &caller_data,
            &ledger.parameters,
            caller_address,
        )
        .unwrap();
        let child = prepare(
            &callee.plan,
            &callee_inputs,
            &callee_data,
            &ledger.parameters,
            target,
        )
        .unwrap();
        let (child, child_entry) = named(child);
        assemble_checked_calls(
            &[
                checked_call(
                    &parent,
                    &caller.circuit,
                    caller_data,
                    caller_address,
                    caller.entry.clone(),
                    Fr::from(opening + 1),
                ),
                checked_call(
                    &child,
                    &callee.circuit,
                    callee_data,
                    target,
                    child_entry,
                    Fr::from(opening),
                ),
            ],
            &ledger.parameters,
            ttl,
            &mut OsRng,
        )
    };
    let selected = [caller.proof_selection(), callee.proof_selection()];
    let live = node.sync().unwrap();
    let ttl = live.block.tblock.to_secs() + 1800;
    let mut refusals = refusal::Refusals::default();
    refusals.add(
        "the claimed operation under another entry point",
        call(
            &live.state,
            ttl,
            first,
            &|child| (child, other_entry()),
            101,
        ),
        OTHER_ENTRYPOINT,
    );
    refusals.add(
        "a wrong selector",
        call(
            &live.state,
            ttl,
            first,
            &|child| (as_other_operation(child), other_entry()),
            101,
        ),
        UNMATCHED_CLAIM,
    );
    let intent = call(&live.state, ttl, first, &claimed, 101).unwrap();
    refusals.add(
        "the bundle of another callee",
        PreparedComposition::from_intent(
            intent.clone(),
            &live.state,
            &[caller.proof_selection(), rotate.proof_selection()],
        ),
        "noctium_proof_BindingMismatch",
    );
    let first_call = prove(intent, &live.state, &selected).await;

    let live = node.sync().unwrap();
    let ttl = live.block.tblock.to_secs() + 1800;
    let data = live
        .state
        .contract
        .get(&caller_address)
        .unwrap()
        .data
        .clone();
    let update = prepare(
        &rotate.plan,
        &BTreeMap::from([
            ("newTarget".into(), bytes32(second.0)),
            ("authority".into(), json!(field_decimal(authority))),
        ]),
        &data,
        &live.state.parameters,
        caller_address,
    )
    .unwrap();
    let intent = assemble_checked_calls(
        &[checked_call(
            &update,
            &rotate.circuit,
            data,
            caller_address,
            rotate.entry.clone(),
            Fr::from(99u64),
        )],
        &live.state.parameters,
        ttl,
        &mut OsRng,
    )
    .unwrap();
    let rotated = prove(intent, &live.state, &[rotate.proof_selection()]).await;
    let live = node.sync().unwrap();
    assert_eq!(
        live.state.contract.get(&caller_address).unwrap().data,
        create_state(&caller.plan, &config(second)).unwrap()
    );
    let ttl = live.block.tblock.to_secs() + 1800;
    refusals.add(
        "a stale registry route",
        call(&live.state, ttl, first, &claimed, 103),
        UNMATCHED_CLAIM,
    );
    let intent = call(&live.state, ttl, second, &claimed, 103).unwrap();
    let second_call = prove(intent, &live.state, &selected).await;

    let verify = |receipt: &noctium_runtime::client::FinalizedReceipt, address: ContractAddress| {
        let key = hex::encode(address.0.0);
        assert_eq!(receipt.contract_address, hex::encode(caller_address.0.0));
        assert_eq!(receipt.secondary_states.len(), 1);
        let bytes = &receipt.secondary_states[&key];
        let state =
            serialize::tagged_deserialize::<ContractState<Db>>(&mut bytes.as_slice()).unwrap();
        assert_eq!(
            state.data,
            create_state(
                &callee.plan,
                &BTreeMap::from([("stored".into(), json!("200"))])
            )
            .unwrap()
        );
    };
    verify(&first_call, first);
    verify(&second_call, second);
    assert_eq!(first_call.contract_state, deployments[2].contract_state);
    assert_eq!(second_call.contract_state, rotated.contract_state);
    eprintln!(
        "{}",
        json!({
            "genesis": first_call.chain.genesis, "profile": first_call.chain.profile,
            "deployments": deployments.iter().map(|r| json!({"address":r.contract_address,"height":r.height,"blockHash":r.block_hash,"transactionId":r.transaction_id})).collect::<Vec<_>>(),
            "caller": hex::encode(caller_address.0.0),
            "firstCall": {"callee":hex::encode(first.0.0), "height":first_call.height,"blockHash":first_call.block_hash,"transactionId":first_call.transaction_id,"extrinsicHash":first_call.extrinsic_hash},
            "rotation": {"height":rotated.height,"blockHash":rotated.block_hash,"transactionId":rotated.transaction_id,"extrinsicHash":rotated.extrinsic_hash},
            "secondCall": {"callee":hex::encode(second.0.0),"height":second_call.height,"blockHash":second_call.block_hash,"transactionId":second_call.transaction_id,"extrinsicHash":second_call.extrinsic_hash},
            "refused": refusals.reasons(), "stored": "200"
        })
    );
}
