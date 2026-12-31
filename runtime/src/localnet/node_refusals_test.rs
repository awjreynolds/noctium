use super::coin_exchange::CoinExchange;
use super::*;
use crate::{
    client::FundingAdapter,
    field_value,
    funding::{CONTRACT_SEGMENT, SealedTransaction},
    proof::ProvedNativeIntent,
};
use base_crypto::time::Duration as LedgerDuration;
use ledger::error::TransactionInvalid;
use ledger::structure::{
    ContractAction, ContractCall, Intent, ProofMarker, ProofVersioned, Signature,
    StandardTransaction, Transaction,
};
use onchain_runtime::{
    error::TranscriptRejected, transcript::Transcript, vm_error::OnchainProgramError,
};
use rand::{SeedableRng, rngs::StdRng};
use storage::arena::Sp;
use transient_crypto::{commitment::PureGeneratorPedersen, curve::Fr};

type Call = ContractCall<ProofMarker, Db>;

const CHANGED_READ: u8 = 104;
const INVALID_PROOF: u8 = 115;
const INVALID_BINDING: u8 = 123;
const INVALID_NETWORK: u8 = 166;

fn change_call<B: storage::Storable<Db> + Clone>(
    intent: &mut Intent<Signature, ProofMarker, B, Db>,
    change: impl FnOnce(&mut Call),
) {
    let mut actions: Vec<_> = intent.actions.iter_deref().cloned().collect();
    let ContractAction::Call(call) = &mut actions[0] else {
        panic!("the first action is not a call")
    };
    let mut changed = (**call).clone();
    change(&mut changed);
    *call = Sp::new(changed);
    intent.actions = actions.into();
}

fn well_formed(node: &Node, transaction: &SealedTransaction) -> bool {
    let snapshot = node.sync().unwrap();
    let strictness = WellFormedStrictness::default();
    transaction
        .well_formed(&snapshot.state, strictness, snapshot.block.tblock)
        .is_ok()
}

fn submit(node: &Node, transaction: &SealedTransaction) -> Json {
    let mut bytes = Vec::new();
    serialize::tagged_serialize(transaction, &mut bytes).unwrap();
    submit_bytes(node, &bytes)
}

pub(super) fn submit_bytes(node: &Node, transaction: &[u8]) -> Json {
    let extrinsic = hex::encode(node.metadata.extrinsic(transaction).unwrap());
    node.rpc
        .send(&json!({
            "jsonrpc":"2.0", "id":1, "method":"author_submitExtrinsic",
            "params":[format!("0x{extrinsic}")]
        }))
        .unwrap()
}

pub(super) fn replay_refused(error: &Json) -> bool {
    const INTENT_ALREADY_EXISTS: &str = "Custom error: 244";
    let banned = error["code"] == 1012
        && error["message"] == "Transaction is temporarily banned"
        && error.get("data").is_none();
    banned || (error["code"] == 1010 && error["data"] == INTENT_ALREADY_EXISTS)
}

#[test]
fn replay_refused_by_pool_or_existing_intent() {
    let ban = "Transaction is temporarily banned";
    assert!(replay_refused(&json!({"code":1012, "message":ban})));
    assert!(replay_refused(&json!({
        "code":1010, "message":"Invalid Transaction", "data":"Custom error: 244"
    })));
    for error in [
        json!({"code":1010, "message":"Invalid Transaction", "data":"Custom error: 104"}),
        json!({"code":1012, "message":ban, "data":"Custom error: 244"}),
        json!({"code":1012, "message":ban, "data":null}),
        json!({"code":1010, "message":"Invalid Transaction"}),
        json!({"code":1012, "message":"Transaction is not banned"}),
        json!({"code":1013, "message":ban}),
        json!({"code":1011, "data":"Custom error: 244"}),
    ] {
        assert!(!replay_refused(&error), "{error}");
    }
}

fn refused(name: &str, answer: &Json, code: u8) -> Json {
    let expected = json!(format!("Custom error: {code}"));
    assert_eq!(answer["error"]["data"], expected, "{name}: {answer}");
    answer["error"].clone()
}

fn changed_transaction(
    bound: &BoundTransaction,
    change: impl FnOnce(&mut StandardTransaction<Signature, ProofMarker, PureGeneratorPedersen, Db>),
) -> SealedTransaction {
    let Transaction::Standard(mut standard) = native_decode(bound.bytes()).unwrap() else {
        panic!("not a standard transaction")
    };
    change(&mut standard);
    Transaction::Standard(standard)
}

fn with_changed_call(
    bound: &BoundTransaction,
    change: impl FnOnce(&mut Call),
) -> SealedTransaction {
    changed_transaction(bound, |standard| {
        let mut intent = (*standard.intents.get(&CONTRACT_SEGMENT).unwrap()).clone();
        change_call(&mut intent, change);
        standard.intents = standard.intents.insert(CONTRACT_SEGMENT, intent);
    })
}

/// Changes to a sealed transaction that the node refuses.
pub(super) fn of_changed_transactions(
    node: &Node,
    bound: &BoundTransaction,
) -> BTreeMap<&'static str, Json> {
    let proof = with_changed_call(bound, |call| {
        let ProofVersioned::V4(proof) = &mut call.proof else {
            panic!("not a ZKIR 4 proof")
        };
        proof.bytes[0] ^= 1;
    });
    let commitment = with_changed_call(bound, |call| {
        call.communication_commitment.0 += Fr::from(1u64).0
    });
    let network = changed_transaction(bound, |standard| {
        standard.network_id = "wrong-network".into()
    });
    [
        ("proof", proof, INVALID_PROOF),
        ("publicCommitment", commitment, INVALID_BINDING),
        ("network", network, INVALID_NETWORK),
    ]
    .map(|(name, transaction, code)| {
        assert!(!well_formed(node, &transaction), "{name}");
        (name, refused(name, &submit(node, &transaction), code))
    })
    .into()
}

async fn sealed(
    node: &Node,
    funding: &DevelopmentFunding<'_>,
    intent: &ProvedNativeIntent,
) -> SealedTransaction {
    let snapshot = node.sync().unwrap();
    let funded = funding.fund(intent, &snapshot, &node.policy).await.unwrap();
    funded.seal(StdRng::from_entropy())
}

/// Send the proved claim with another nullifier, paid for and sealed by its sender.
pub(super) async fn of_another_nullifier(
    node: &Node,
    funding: &DevelopmentFunding<'_>,
    claim: &ProvedNativeIntent,
    nullifier: &str,
) -> Json {
    let nullifier: Fr = crate::canonical_field(nullifier).unwrap();
    let forgery = CoinExchange(vec![(
        field_value(nullifier),
        field_value(nullifier + Fr::from(1u64)),
    )]);
    let rewritten = |transcript: &mut Sp<Transcript<Db>, Db>| {
        let mut changed = (**transcript).clone();
        changed.program = changed
            .program
            .iter()
            .map(|op| forgery.operation(&op))
            .collect();
        *transcript = Sp::new(changed);
    };
    let mut intent = claim.clone();
    change_call(&mut intent, |call| {
        call.guaranteed_transcript.iter_mut().for_each(rewritten);
        call.fallible_transcript.iter_mut().for_each(rewritten);
    });
    let transaction = sealed(node, funding, &intent).await;
    assert!(!well_formed(node, &transaction));
    refused(
        "another nullifier",
        &submit(node, &transaction),
        INVALID_PROOF,
    )
}

fn ledger_refusal(node: &Node, transaction: &SealedTransaction) -> TransactionInvalid<Db> {
    let snapshot = node.sync().unwrap();
    let verified = transaction
        .well_formed(
            &snapshot.state,
            WellFormedStrictness::default(),
            snapshot.block.tblock,
        )
        .unwrap();
    let context = TransactionContext {
        ref_state: snapshot.state.clone(),
        block_context: snapshot.block.clone(),
        whitelist: None,
    };
    let (_, TransactionResult::Failure(reason)) = snapshot.state.apply(&verified, &context) else {
        panic!("the ledger applied the transaction")
    };
    reason
}

/// Send an accepted claim once more in a new, valid transaction, past our own check.
pub(super) async fn of_a_second_claim(
    node: &Node,
    funding: &DevelopmentFunding<'_>,
    claim: &ProvedNativeIntent,
) -> Json {
    let mut intent = claim.clone();
    intent.ttl += LedgerDuration::from_secs(1);
    let transaction = sealed(node, funding, &intent).await;
    let reason = ledger_refusal(node, &transaction);
    assert!(
        matches!(
            reason,
            TransactionInvalid::Transcript(TranscriptRejected::Execution(
                OnchainProgramError::ReadMismatch { .. }
            ))
        ),
        "{reason:?}"
    );
    refused("second claim", &submit(node, &transaction), CHANGED_READ)
}
