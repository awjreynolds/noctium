use super::*;
use crate::refusal::refused;
use crate::{CheckedCircuit, Execution, Plan, create_state, load_circuit, prepare_with_context};
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use onchain_runtime::{context::QueryContext, state::EntryPointBuf};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use transient_crypto::curve::Fr;

#[path = "../../../tests/native_composition/fixtures.rs"]
mod fixtures;

const ROOT: ContractAddress = ContractAddress(HashOutput([7; 32]));
const CHILD: ContractAddress = ContractAddress(HashOutput([42; 32]));

struct Prepared {
    execution: Execution,
    circuit: CheckedCircuit,
    context: QueryContext<Db>,
}

impl Prepared {
    fn new(
        (plan, circuit): (Plan, CheckedCircuit),
        state: BTreeMap<String, Value>,
        inputs: BTreeMap<String, Value>,
        address: ContractAddress,
    ) -> Self {
        let mut context = QueryContext::new(create_state(&plan, &state).unwrap(), address);
        context.call_context.tblock = Timestamp::from_secs(1_800_000_000);
        if address == CHILD {
            context.call_context.caller = Some(PublicAddress::Contract(ROOT));
        }
        let execution =
            prepare_with_context(&plan, &inputs, context.clone(), &INITIAL_PARAMETERS).unwrap();
        Self {
            execution,
            circuit,
            context,
        }
    }

    fn call(&self) -> CheckedNativeCall<'_> {
        CheckedNativeCall {
            execution: &self.execution,
            circuit: &self.circuit,
            initial_context: self.context.clone(),
            entry_point: EntryPointBuf(self.execution.preimage.key_location.0.as_bytes().to_vec()),
            communication_commitment_rand: Fr::from(101u64),
        }
    }
}

fn bytes(hash: HashOutput) -> Value {
    json!({"kind":"bytes","values":hash.0})
}

fn parent(target: ContractAddress, entry: &str, enabled: bool) -> Prepared {
    Prepared::new(
        fixtures::caller_fixture(),
        BTreeMap::from([("marker".into(), json!("9"))]),
        BTreeMap::from([
            ("target".into(), bytes(target.0)),
            (
                "entryHash".into(),
                bytes(EntryPointBuf(entry.as_bytes().to_vec()).ep_hash()),
            ),
            ("enabled".into(), json!(enabled)),
            ("opening".into(), json!("101")),
            ("argument".into(), json!("3")),
            ("expectedBalance".into(), json!("13")),
            ("expectedCount".into(), json!("1")),
            ("expectedEnabled".into(), json!(false)),
        ]),
        ROOT,
    )
}

fn child(amount: &str) -> Prepared {
    Prepared::new(
        fixtures::callee_fixture(),
        BTreeMap::from([
            ("balance".into(), json!("10")),
            ("count".into(), json!("0")),
        ]),
        BTreeMap::from([
            ("amount".into(), json!(amount)),
            ("enabled".into(), json!(false)),
        ]),
        CHILD,
    )
}

#[track_caller]
fn unmatched(result: Result<Verdict>) {
    let Verdict::Refused(error) = result.unwrap() else {
        panic!("accepted unmatched claim")
    };
    assert!(
        matches!(
            *error,
            MalformedTransaction::EffectsCheckFailure(
                EffectsCheckError::RealCallsSubsetCheckFailure(_)
            )
        ),
        "{error:?}"
    );
}

#[test]
fn accepted_pair_and_reversed_call_sequencing_violation() {
    let root = parent(CHILD, "advance", true);
    let leaf = child("3");
    assert!(matches!(
        replay_pair(root.call(), Some(leaf.call())).unwrap(),
        Verdict::Accepted
    ));
    let Verdict::Refused(error) = replay_pair(leaf.call(), Some(root.call())).unwrap() else {
        panic!("accepted reversed pair")
    };
    assert!(
        matches!(
            *error,
            MalformedTransaction::SequencingCheckFailure(
                SequencingCheckError::CallSequencingViolation { .. }
            )
        ),
        "{error:?}"
    );
}

#[test]
fn missing_child_fails_real_calls_subset() {
    unmatched(replay_pair(parent(CHILD, "advance", true).call(), None));
}

#[test]
fn wrong_address_entry_argument_or_opening_fails_real_calls_subset() {
    let leaf = child("3");
    let root = parent(CHILD, "advance", true);
    unmatched(replay_pair(
        parent(ContractAddress(HashOutput([31; 32])), "advance", true).call(),
        Some(leaf.call()),
    ));
    unmatched(replay_pair(
        parent(CHILD, "other", true).call(),
        Some(leaf.call()),
    ));
    unmatched(replay_pair(root.call(), Some(child("4").call())));
    let mut changed = leaf.call();
    changed.communication_commitment_rand = Fr::from(102u64);
    unmatched(replay_pair(root.call(), Some(changed)));
}

#[test]
fn inactive_claim_and_invalid_opening_are_faults() {
    let leaf = child("3");
    refused(
        replay_pair(parent(CHILD, "advance", false).call(), Some(leaf.call())),
        "expected an active parent and a leaf",
    );
    let mut zero = leaf.call();
    zero.communication_commitment_rand = Fr::from(0u64);
    refused(
        replay_pair(parent(CHILD, "advance", true).call(), Some(zero)),
        "native call commitment randomness must be nonzero",
    );
}

#[test]
fn preserves_default_checks_and_reports_ledger_limit_as_fault() {
    let mut expected = WellFormedStrictness::default();
    expected.enforce_balancing = false;
    expected.verify_contract_proofs = false;
    assert_eq!(strictness(), expected);
    let mut state = LedgerState::<Db>::new("offline");
    let mut parameters = (*state.parameters).clone();
    parameters.limits.transaction_byte_limit = 0;
    state.parameters = storage::arena::Sp::new(parameters);
    let call = child("3");
    let offer = call.call().composition_offer(&INITIAL_PARAMETERS).unwrap();
    let actions = ordered_calls(&[offer], &INITIAL_PARAMETERS).unwrap();
    let error = judge(&actions, &state, call.context.call_context.tblock).unwrap_err();
    assert!(matches!(
        error.downcast_ref::<MalformedTransaction<Db>>(),
        Some(MalformedTransaction::TransactionTooLarge { .. })
    ));
}

#[test]
fn equal_claims_fail_claimed_calls_uniqueness() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/ordered-sibling-calls");
    let load = |name: &str| {
        (
            serde_json::from_reader(
                std::fs::File::open(dir.join(format!("{name}.impact.json"))).unwrap(),
            )
            .unwrap(),
            load_circuit(std::fs::File::open(dir.join(format!("{name}.zkir"))).unwrap()).unwrap(),
        )
    };
    let root = Prepared::new(
        load("OrderedSiblingCaller.run"),
        BTreeMap::new(),
        BTreeMap::from([
            ("target".into(), bytes(CHILD.0)),
            ("firstOpening".into(), json!("101")),
            ("firstDelta".into(), json!("2")),
            ("firstExpected".into(), json!("12")),
            ("secondOpening".into(), json!("101")),
            ("secondDelta".into(), json!("2")),
            ("secondExpected".into(), json!("12")),
        ]),
        ROOT,
    );
    let leaf = Prepared::new(
        load("OrderedSiblingCallee.advance"),
        BTreeMap::from([("total".into(), json!("10"))]),
        BTreeMap::from([("delta".into(), json!("2"))]),
        CHILD,
    );
    let Verdict::Refused(error) = replay_pair(root.call(), Some(leaf.call())).unwrap() else {
        panic!("accepted duplicate claims")
    };
    assert!(
        matches!(
            *error,
            MalformedTransaction::EffectsCheckFailure(
                EffectsCheckError::ClaimedCallsUniquenessFailure(_)
            )
        ),
        "{error:?}"
    );
}

#[test]
fn bad_context_and_preparation_are_faults() {
    let root = parent(CHILD, "advance", true);
    let leaf = child("3");
    let mut missing = leaf.call();
    missing.initial_context.call_context.caller = None;
    refused(
        replay_pair(root.call(), Some(missing)),
        "multiple replay roots",
    );
    let mut wrong = leaf.call();
    wrong.initial_context.call_context.caller = Some(PublicAddress::Contract(CHILD));
    refused(
        replay_pair(root.call(), Some(wrong)),
        "invalid replay caller",
    );
    let mut clock = leaf.call();
    clock.initial_context.call_context.tblock = Timestamp::from_secs(1);
    refused(
        replay_pair(root.call(), Some(clock)),
        "different replay clocks",
    );
    let mut changed = leaf.call();
    changed.entry_point = EntryPointBuf(b"other".to_vec());
    refused(
        replay_pair(root.call(), Some(changed)),
        "native entrypoint differs from the checked relation",
    );
    let mut address = leaf.call();
    address.initial_context.address = ROOT;
    refused(
        replay_pair(root.call(), Some(address)),
        "invalid replay caller",
    );
    let mut checkpoint = child("3");
    checkpoint.execution.program.push(Op::Ckpt);
    assert_eq!(
        replay_pair(root.call(), Some(checkpoint.call()))
            .unwrap_err()
            .to_string(),
        "checkpoint in replay"
    );
}

#[test]
fn ordinary_assembly_still_requires_a_matching_later_call() {
    let root = parent(CHILD, "advance", true);
    let leaf = child("3");
    let assemble = |calls: &[CheckedNativeCall<'_>]| {
        super::super::assemble_checked_calls(calls, &INITIAL_PARAMETERS, 1_800_000_001, &mut OsRng)
    };
    assemble(&[root.call(), leaf.call()]).unwrap();
    refused(
        assemble(&[root.call()]),
        "contract claim has no matching later call in this intent",
    );
    refused(
        assemble(&[leaf.call(), root.call()]),
        "contract claim has no matching later call in this intent",
    );
}
