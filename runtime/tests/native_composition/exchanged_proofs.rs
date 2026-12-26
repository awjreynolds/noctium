use super::{development_policy, node_refusal::node_refusal, refusal::refused_in};
use coin_structure::contract::ContractAddress;
use ledger::{
    structure::{ContractAction, ContractCall, ProofMarker},
    verify::WellFormedStrictness,
};
use noctium_runtime::{
    Db,
    client::{ChainAdapter, FundingAdapter, SigningAdapter},
    localnet::Node,
    proof::ProvedNativeIntent,
};
use serde_json::{Value as Json, json};
use std::time::{Duration, Instant};
use storage::arena::Sp;

const INVALID_PROOF: &str = "Custom error: 115";

fn calls(intent: &ProvedNativeIntent) -> Vec<Sp<ContractCall<ProofMarker, Db>, Db>> {
    intent
        .actions
        .iter_deref()
        .map(|action| match action {
            ContractAction::Call(call) => call.clone(),
            ContractAction::Deploy(_) | ContractAction::Maintain(_) => {
                panic!("the composed intent holds more than calls")
            }
        })
        .collect()
}

fn with_the_other_proof(intent: &ProvedNativeIntent, changed: usize) -> ProvedNativeIntent {
    let mut calls = calls(intent);
    assert_eq!(calls.len(), 2);
    let mut call = (*calls[changed]).clone();
    call.proof = calls[1 - changed].proof.clone();
    calls[changed] = Sp::new(call);
    let mut exchanged = intent.clone();
    exchanged.actions = calls
        .into_iter()
        .map(ContractAction::Call)
        .collect::<Vec<_>>()
        .into();
    exchanged
}

fn states(node: &Node, contracts: [ContractAddress; 2], after: u64) -> (u64, String, [Vec<u8>; 2]) {
    let deadline = Instant::now() + Duration::from_secs(120);
    loop {
        let read = contracts.map(|contract| {
            node.finalized_contract_state(&hex::encode(contract.0.0))
                .unwrap()
        });
        if read[0].height > after && read[0].block_hash == read[1].block_hash {
            return (
                read[0].height,
                read[0].block_hash.clone(),
                read.map(|state| state.bytes),
            );
        }
        assert!(
            Instant::now() < deadline,
            "no common finalized block for both states"
        );
        std::thread::sleep(Duration::from_secs(2));
    }
}

/// Sends the composed intent to the node twice, each time with a wrong proof for one of the
/// two calls. The node must refuse, and neither contract may change.
pub async fn refused_by_the_node<F: FundingAdapter, S: SigningAdapter>(
    node: &Node,
    funding: impl Fn() -> F,
    signer: impl Fn() -> S,
    intent: &ProvedNativeIntent,
    contracts: [ContractAddress; 2],
) -> Json {
    let policy = development_policy();
    let endpoint = std::env::var("NOCTIUM_COMPOSITION_NODE").unwrap();
    let addresses: Vec<_> = calls(intent).iter().map(|call| call.address).collect();
    assert_eq!(addresses, contracts);
    let mut refused = serde_json::Map::new();
    for (changed, case) in [
        "the caller with the proof of the callee",
        "the callee with the proof of the caller",
    ]
    .into_iter()
    .enumerate()
    {
        let snapshot = node.snapshot().await.unwrap();
        let exchanged = with_the_other_proof(intent, changed);
        let funded = funding()
            .fund(&exchanged, &snapshot, &policy)
            .await
            .unwrap();
        let sealed = signer()
            .approve_and_sign(&funded, &snapshot, &policy)
            .await
            .unwrap();
        let strictness = WellFormedStrictness::default();
        let checked = sealed.well_formed(&snapshot.state, strictness, snapshot.block.tblock);
        refused_in(case, checked, "proof");
        let mut bytes = Vec::new();
        serialize::tagged_serialize(&sealed, &mut bytes).unwrap();
        let (_, _, before) = states(node, contracts, 0);
        let error = node_refusal(&endpoint, &snapshot.finalized_hash, &bytes).unwrap();
        assert_eq!(error["data"], INVALID_PROOF, "{case}: {error}");
        let (sent_at, _, _) = states(node, contracts, 0);
        let (height, hash, after) = states(node, contracts, sent_at + 1);
        assert!(before == after, "{case}: a contract changed");
        refused.insert(
            case.into(),
            json!({"nodeError": error, "transactionHex": hex::encode(bytes),
                "bothStatesUnchangedAtHeight": height, "bothStatesUnchangedAtHash": hash}),
        );
    }
    Json::Object(refused)
}
