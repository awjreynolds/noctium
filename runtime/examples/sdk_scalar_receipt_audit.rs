//! Read-only ScalarWitness audit for the disposable Ledger 9 SDK fixture.
//! Usage: sdk_scalar_receipt_audit http://127.0.0.1:PORT /path/to/K7 < receipts.json
//! Trust the development node for finality, not the SDK's receipt projection.
//! No signer, journal, proof witness, wallet seed or submission client is needed.

use anyhow::{Context, Result, ensure};
use ledger::structure::{ContractAction, PedersenDowngradeable, ProofVersioned, Transaction};
use noctium_runtime::{
    Db,
    artifacts::digest,
    client::{ContractEvent, NetworkPolicy, PublicTransactionReference},
    deployment_audit::{decode, encode},
    field_value,
    funding::{CONTRACT_SEGMENT, SealedTransaction},
    localnet::{DEVELOPMENT_GENESIS, Node, Rpc},
};
use onchain_runtime::state::{ChargedState, ContractState, EntryPointBuf, StateValue};
use parity_scale_codec::{Compact, Decode};
use serde::{Deserialize, Deserializer, Serialize};
use serde_json::{Value, json};
use std::{
    env,
    fs::File,
    io::{self, Read},
    time::Duration,
};
use storage::arena::Sp;
use transient_crypto::{commitment::PureGeneratorPedersen, curve::Fr, proofs::ParamsVerifier};

// ScalarWitness and GuardedWitness share the same five public Impact operations.
#[path = "../tests/guarded_witness/impact.rs"]
mod impact;

const DEPLOY: &[u8] = include_bytes!("../../tests/witness62-public/states/321-deploy.bin");
const CALL: &[u8] = include_bytes!("../../tests/witness62-public/states/321-call.bin");
const DEPLOY_SHA: &str = "affbcd6f2b192893bb0d5b777a01446dffdb097b48af27f5aa0f2539a9cbfd4e";
const CALL_SHA: &str = "f9b24f4480110e62fe9333e5c3be687073922bd24b0935fbd62c0eb1b699c600";
const SECOND_CALL_SHA: &str = "ade9cb741907bddbc1f834e4dd6977425092b89dc272b5b8ae05116ec59bbb5c";
const FIRST_TOTAL: u64 = 14;
const SECOND_TOTAL: u64 = 18;
const KEY_SHA: &str = "68158626b25f84549786a1b5f75d993b1a9ae02853e8a1dd4bc3fd08befc8482";
const K7_SHA: &str = "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d";
const CODE_SHA: &str = "110283b44ab3f1ce35165efc00cc24ef4bf6ca5aefab6c97652a0c9e68c30fb6";
const METADATA_SHA: &str = "0ac5917f03f657e594e7c6c6544a37440fbce7f19e58d07a7773c50fc1461713";

#[derive(Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Receipt {
    event: ContractEvent,
    transaction_id: String,
    contract_address: String,
    height: String,
    block_hash: String,
    finalized_height: String,
    finalized_hash: String,
    extrinsic_hash: String,
    extrinsic_index: u32,
    contract_state_sha256: String,
}

#[derive(Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Receipts {
    deployment: Receipt,
    call: Receipt,
    #[serde(
        default,
        deserialize_with = "present_receipt",
        skip_serializing_if = "Option::is_none"
    )]
    second_call: Option<Receipt>,
}

fn present_receipt<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> std::result::Result<Option<Receipt>, D::Error> {
    Receipt::deserialize(deserializer).map(Some)
}

fn height(value: &str) -> Result<u64> {
    let n = value.parse::<u64>()?;
    ensure!(n > 0 && n.to_string() == value, "height");
    Ok(n)
}

fn validate(record: &Receipt, event: ContractEvent, state: &str) -> Result<()> {
    ensure!(
        record.event == event && record.contract_state_sha256 == state,
        "event or state"
    );
    for value in [
        &record.transaction_id,
        &record.contract_address,
        &record.block_hash,
        &record.finalized_hash,
        &record.extrinsic_hash,
    ] {
        ensure!(
            value.len() == 64
                && value
                    .bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
            "digest"
        );
    }
    let inclusion = height(&record.height)?;
    let head = height(&record.finalized_height)?;
    ensure!(
        inclusion <= head && (inclusion == head) == (record.block_hash == record.finalized_hash),
        "head"
    );
    Ok(())
}

fn parse(bytes: &[u8]) -> Result<Receipts> {
    ensure!(bytes.len() <= 16384, "input limit");
    let receipts: Receipts = serde_json::from_slice(bytes)?;
    let (deploy, call) = (&receipts.deployment, &receipts.call);
    validate(deploy, ContractEvent::Deploy, DEPLOY_SHA)?;
    validate(call, ContractEvent::Call, CALL_SHA)?;
    ensure!(
        deploy.contract_address == call.contract_address
            && deploy.transaction_id != call.transaction_id
            && height(&deploy.finalized_height)? < height(&call.height)?,
        "crossed pair"
    );
    if let Some(second) = &receipts.second_call {
        validate(second, ContractEvent::Call, SECOND_CALL_SHA)?;
        ensure!(
            call.contract_address == second.contract_address
                && height(&call.finalized_height)? < height(&second.height)?,
            "crossed continuation"
        );
        for earlier in [deploy, call] {
            ensure!(
                earlier.transaction_id != second.transaction_id
                    && earlier.extrinsic_hash != second.extrinsic_hash
                    && ![&earlier.block_hash, &earlier.finalized_hash]
                        .iter()
                        .any(|hash| [&second.block_hash, &second.finalized_hash].contains(hash)),
                "reused continuation identity"
            );
        }
    }
    Ok(receipts)
}

fn policy() -> NetworkPolicy {
    NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: DEVELOPMENT_GENESIS.into(),
        spec_version: 2_001_100,
        transaction_version: 4,
        profile: noctium_runtime::profile::NAME.into(),
        max_dust: 10u128.pow(22),
    }
}

fn state(bytes: &[u8], total: u64, pin: &str) -> Result<ContractState<Db>> {
    ensure!(bytes.len() == 1482 && digest(bytes) == pin, "state pin");
    let state: ContractState<Db> = decode(bytes)?;
    ensure!(
        encode(&state)? == bytes && state.operations.size() == 1,
        "canonical state"
    );
    let StateValue::Array(cells) = state.data.get_ref() else {
        anyhow::bail!("root")
    };
    let Some(StateValue::Cell(value)) = cells.get(0) else {
        anyhow::bail!("total")
    };
    ensure!(
        cells.len() == 1 && **value == field_value(Fr::from(total)),
        "wrong total"
    );
    let entry = state
        .operations
        .get(&EntryPointBuf(b"claim".to_vec()))
        .context("claim")?;
    ensure!(
        digest(&encode(entry.v3_vk().context("vk")?)?) == KEY_SHA,
        "claim key"
    );
    Ok(state)
}

fn initial_state() -> Result<ContractState<Db>> {
    let initial = state(DEPLOY, 0, DEPLOY_SHA)?;
    let mut after = state(CALL, FIRST_TOTAL, CALL_SHA)?;
    after.data = initial.data.clone();
    ensure!(encode(&after)? == DEPLOY, "change outside data");
    Ok(initial)
}

fn continuation_states(bytes: &[u8]) -> Result<(ContractState<Db>, Vec<u8>)> {
    let before = state(bytes, FIRST_TOTAL, CALL_SHA)?;
    let mut after = before.clone();
    let total = StateValue::Cell(Sp::new(field_value(Fr::from(SECOND_TOTAL))));
    after.data = ChargedState::new(StateValue::Array(vec![total].into()));
    let expected = encode(&after)?;
    state(&expected, SECOND_TOTAL, SECOND_CALL_SHA)?;
    Ok((before, expected))
}

fn check_claim_statement(fields: &[Fr], communication: Fr, total: u64) -> Result<()> {
    // Field zero comes from the ledger's signed intent binding. The next field
    // commits to the call, followed by the exact public transcript for the expected total.
    ensure!(
        fields.len() == 22
            && fields[1] == communication
            && fields[2..] == impact::expected(Fr::from(total)),
        "ScalarWitness statement"
    );
    Ok(())
}

fn verify_claim(
    bytes: &[u8],
    initial: &ContractState<Db>,
    total: u64,
    params: &ParamsVerifier,
) -> Result<()> {
    let tx: SealedTransaction = decode(bytes)?;
    let Transaction::Standard(tx) = tx else {
        anyhow::bail!("transaction type")
    };
    let intent = tx
        .intents
        .get(&CONTRACT_SEGMENT)
        .context("contract intent")?;
    let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
        anyhow::bail!("call")
    };
    ensure!(
        intent.actions.len() == 1 && call.entry_point.0 == b"claim",
        "entry point"
    );
    let ProofVersioned::V3(proof) = &call.proof else {
        anyhow::bail!("proof version")
    };
    let operation = initial
        .operations
        .get(&call.entry_point)
        .context("operation")?;
    let binding =
        <PureGeneratorPedersen as PedersenDowngradeable<Db>>::downgrade(&intent.binding_commitment);
    let fields = call.public_inputs(binding)?;
    check_claim_statement(&fields, call.communication_commitment, total)?;
    let verifier = operation.v3_vk().context("deployed verifier")?;
    // Check the same proof with both the SDK's pinned K7 parameters and the
    // ledger's standard verifier parameters for V3 contract operations.
    verifier.verify(params, proof, fields.iter().copied())?;
    verifier.verify(
        &transient_crypto::proofs::PARAMS_VERIFIER,
        proof,
        fields.iter().copied(),
    )?;
    // Exercise the deployed key and this exact on-chain proof against each
    // changed field, including both per-transaction commitments.
    for index in 0..fields.len() {
        let mut changed = fields.clone();
        changed[index] = Fr::from(u64::from(fields[index] == Fr::from(0u64)));
        ensure!(
            verifier.verify(params, proof, changed.into_iter()).is_err(),
            "accepted altered statement"
        );
    }
    Ok(())
}

fn hex_bytes(value: &Value) -> Result<Vec<u8>> {
    let text = value.as_str().context("hex string")?;
    Ok(hex::decode(text.strip_prefix("0x").unwrap_or(text))?)
}

// Decode only the bounded unsigned v4 envelope. Re-encoding against the node's
// pinned metadata below checks both pallet/call indices and canonical lengths.
fn native_bytes(mut encoded: &[u8]) -> Result<&[u8]> {
    let size = Compact::<u32>::decode(&mut encoded)?.0 as usize;
    ensure!(
        size == encoded.len() && size >= 4 && encoded[0] == 4,
        "extrinsic envelope"
    );
    encoded = &encoded[3..];
    let payload = Compact::<u32>::decode(&mut encoded)?.0 as usize;
    ensure!(
        (1..=4 * 1024 * 1024).contains(&payload) && payload == encoded.len(),
        "payload length"
    );
    Ok(encoded)
}

fn observe(
    node: &Node,
    rpc: &Rpc,
    record: &Receipt,
    expected: &[u8],
    claim: Option<(&ContractState<Db>, u64)>,
    params: &ParamsVerifier,
) -> Result<Receipt> {
    let included = height(&record.height)?;
    let block_hash = hex::encode(hex_bytes(
        &rpc.call("chain_getBlockHash", json!([included]))?,
    )?);
    ensure!(block_hash == record.block_hash, "inclusion hash");
    let block = rpc.call("chain_getBlock", json!([format!("0x{block_hash}")]))?;
    let encoded = hex_bytes(&block["block"]["extrinsics"][record.extrinsic_index as usize])?;
    let native = native_bytes(&encoded)?;
    ensure!(
        rpc.metadata(&block_hash)?.extrinsic(native)? == encoded,
        "extrinsic bytes"
    );
    let reference =
        PublicTransactionReference::from_bytes(policy(), native, included - 1, expected)?;
    ensure!(
        reference.transaction_id() == record.transaction_id
            && reference.contract_address() == record.contract_address
            && reference.event() == record.event,
        "transaction identity"
    );
    match (record.event, claim) {
        (ContractEvent::Call, Some((initial, total))) => {
            verify_claim(native, initial, total, params)?;
        }
        (ContractEvent::Deploy, None) => {}
        _ => anyhow::bail!("unexpected audit action"),
    }
    // Authenticate a fresh head, the linked block sequence from inclusion,
    // exact matching extrinsic, full-success events and cold contract state.
    let mut seen = node
        .observe_public_reference(&reference)?
        .context("missing receipt")?;
    reference.check_receipt(&seen)?;
    ensure!(
        seen.height == included
            && seen.block_hash == block_hash
            && seen.contract_state == expected
            && seen.secondary_states.is_empty(),
        "observed state"
    );

    // The observer's tip can advance. Authenticate the recorded head separately
    // against that finalized history and require the same cold state there.
    let archived = height(&record.finalized_height)?;
    ensure!(archived <= seen.finalized_height, "unfinalized height");
    let hash = hex::encode(hex_bytes(
        &rpc.call("chain_getBlockHash", json!([archived]))?,
    )?);
    ensure!(hash == record.finalized_hash, "archived head");
    node.finalized_ledger_parameters_at(&hash, archived)?;
    let head_state = hex_bytes(&rpc.call(
        "midnight_contractState",
        json!([seen.contract_address, format!("0x{hash}")]),
    )?)?;
    ensure!(head_state == expected, "head state");
    seen.finalized_hash = hash;
    seen.finalized_height = archived;
    reference.check_receipt(&seen)?;
    let verified = Receipt {
        event: seen.event,
        transaction_id: seen.transaction_id,
        contract_address: seen.contract_address,
        height: seen.height.to_string(),
        block_hash: seen.block_hash,
        finalized_height: seen.finalized_height.to_string(),
        finalized_hash: seen.finalized_hash,
        extrinsic_hash: seen.extrinsic_hash,
        extrinsic_index: seen.extrinsic_index,
        contract_state_sha256: digest(&seen.contract_state),
    };
    ensure!(&verified == record, "receipt mismatch");
    Ok(verified)
}

fn audit() -> Result<Receipts> {
    let [endpoint, srs]: [String; 2] = env::args()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| anyhow::anyhow!("arguments"))?;
    let url = reqwest::Url::parse(&endpoint)?;
    ensure!(
        url.scheme() == "http"
            && matches!(url.host_str(), Some("127.0.0.1" | "[::1]"))
            && url.port().is_some()
            && url.path() == "/"
            && url.query().is_none()
            && url.fragment().is_none(),
        "loopback URL"
    );
    let mut input = Vec::new();
    io::stdin().take(16385).read_to_end(&mut input)?;
    let receipts = parse(&input)?;
    let initial = initial_state()?;
    let mut bytes = Vec::new();
    File::open(srs)?.take(1 << 20).read_to_end(&mut bytes)?;
    ensure!(digest(&bytes) == K7_SHA, "K7 parameters");
    let params = ParamsVerifier::read(bytes.as_slice())?;
    let timeout = Duration::from_secs(30);
    let node = Node::connect(&endpoint, policy(), timeout, 64 << 20, 100_000)?;
    let (code, metadata) = node.runtime_fingerprint();
    ensure!(
        code == CODE_SHA && metadata == METADATA_SHA,
        "development runtime"
    );
    let rpc = Rpc::new(&endpoint, timeout, 64 << 20)?;
    let deployment = observe(&node, &rpc, &receipts.deployment, DEPLOY, None, &params)?;
    let call = observe(
        &node,
        &rpc,
        &receipts.call,
        CALL,
        Some((&initial, FIRST_TOTAL)),
        &params,
    )?;
    let second_call = if let Some(second) = &receipts.second_call {
        // The first receipt has already authenticated the pinned state at its finalized
        // head. Require those same bytes at the parent of the second inclusion block.
        let parent_height = height(&second.height)? - 1;
        let parent = hex::encode(hex_bytes(
            &rpc.call("chain_getBlockHash", json!([parent_height]))?,
        )?);
        node.finalized_ledger_parameters_at(&parent, parent_height)?;
        let bytes = hex_bytes(&rpc.call(
            "midnight_contractState",
            json!([second.contract_address, format!("0x{parent}")]),
        )?)?;
        let (before, expected) = continuation_states(&bytes)?;
        Some(observe(
            &node,
            &rpc,
            second,
            &expected,
            Some((&before, SECOND_TOTAL)),
            &params,
        )?)
    } else {
        None
    };
    Ok(Receipts {
        deployment,
        call,
        second_call,
    })
}

fn main() -> Result<()> {
    let verified =
        audit().map_err(|_| anyhow::anyhow!("ScalarWitness public receipt audit failed"))?;
    println!("{}", serde_json::to_string(&verified)?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use parity_scale_codec::Encode;

    #[test]
    fn exact_claim_communication_and_impact_fields() {
        let communication = Fr::from(7u64);
        let fields: Vec<_> = [Fr::from(9u64), communication]
            .into_iter()
            .chain(impact::expected(Fr::from(14u64)))
            .collect();
        check_claim_statement(&fields, communication, FIRST_TOTAL).unwrap();
        for n in 0..fields.len() {
            assert!(check_claim_statement(&fields[..n], communication, FIRST_TOTAL).is_err());
        }
        let mut extra = fields.clone();
        extra.push(Fr::from(0u64));
        assert!(check_claim_statement(&extra, communication, FIRST_TOTAL).is_err());
        for index in 1..fields.len() {
            let mut changed = fields.clone();
            changed[index] = Fr::from(u64::from(fields[index] == Fr::from(0u64)));
            assert!(check_claim_statement(&changed, communication, FIRST_TOTAL).is_err());
        }
        let mut different_claim = fields;
        different_claim[2..].copy_from_slice(&impact::expected(Fr::from(13u64)));
        assert!(check_claim_statement(&different_claim, communication, FIRST_TOTAL).is_err());
    }

    #[test]
    fn second_claim_requires_total_eighteen() {
        let communication = Fr::from(7u64);
        let fields = |total| {
            [Fr::from(9u64), communication]
                .into_iter()
                .chain(impact::expected(Fr::from(total)))
                .collect::<Vec<_>>()
        };
        assert!(check_claim_statement(&fields(18u64), communication, SECOND_TOTAL).is_ok());
        assert!(check_claim_statement(&fields(14u64), communication, SECOND_TOTAL).is_err());
    }

    #[test]
    fn retained_states_have_the_claim_key_and_only_change_total() {
        initial_state().unwrap();
        assert!(state(CALL, 0, CALL_SHA).is_err());
        assert!(state(DEPLOY, 14, DEPLOY_SHA).is_err());
        let mut changed = DEPLOY.to_vec();
        changed[90] ^= 1;
        assert!(state(&changed, 0, DEPLOY_SHA).is_err());
    }

    #[test]
    fn second_claim_extends_exact_first_state() {
        let (before, bytes) = continuation_states(CALL).unwrap();
        assert_eq!(encode(&before).unwrap(), CALL);
        assert_eq!(
            digest(&bytes),
            "ade9cb741907bddbc1f834e4dd6977425092b89dc272b5b8ae05116ec59bbb5c"
        );
        let mut after = state(&bytes, 18, SECOND_CALL_SHA).unwrap();
        after.data = before.data;
        assert_eq!(encode(&after).unwrap(), CALL);
        assert!(continuation_states(DEPLOY).is_err());
        assert!(continuation_states(&bytes).is_err());
    }

    #[test]
    fn exact_v4_envelope_without_trailing_data() {
        let payload = vec![42; 256];
        let mut envelope = vec![4, 38, 2];
        Compact(256u32).encode_to(&mut envelope);
        envelope.extend_from_slice(&payload);
        let mut encoded = Compact(envelope.len() as u32).encode();
        encoded.extend(envelope);
        assert_eq!(native_bytes(&encoded).unwrap(), payload);
        for n in 0..encoded.len() {
            assert!(native_bytes(&encoded[..n]).is_err());
        }
        let mut extra = encoded.clone();
        extra.push(0);
        assert!(native_bytes(&extra).is_err());
        encoded[2] = 5;
        assert!(native_bytes(&encoded).is_err());
    }

    #[test]
    fn strict_public_pair_and_order() {
        let row = |event: &str, tx: &str, n: u64, state: &str| {
            json!({
                "event": event, "transactionId": tx.repeat(64), "contractAddress":"a".repeat(64),
                "height": n.to_string(), "blockHash": "b".repeat(64),
                "finalizedHeight": (n + 1).to_string(), "finalizedHash": "c".repeat(64),
                "extrinsicIndex": 2, "extrinsicHash": "d".repeat(64), "contractStateSha256": state
            })
        };
        let pair = json!({"deployment":row("Deploy", "1", 10, DEPLOY_SHA),
            "call":row("Call", "2", 12, CALL_SHA)});
        let bytes = serde_json::to_vec(&pair).unwrap();
        assert_eq!(serde_json::to_value(parse(&bytes).unwrap()).unwrap(), pair);
        for (field, value) in [
            ("transactionId", json!("1".repeat(64))),
            ("event", json!("Deploy")),
            ("height", json!("11")),
            ("height", json!("012")),
            ("height", json!(12)),
            ("contractAddress", json!("e".repeat(64))),
            ("blockHash", json!("B".repeat(64))),
            ("finalizedHeight", json!("12")),
            ("finalizedHeight", json!("10")),
            ("finalizedHash", json!("b".repeat(64))),
            ("extrinsicIndex", json!(-1)),
            ("contractStateSha256", json!(DEPLOY_SHA)),
            ("unexpected", json!(true)),
        ] {
            let mut changed = pair.clone();
            changed["call"][field] = value;
            assert!(
                parse(&serde_json::to_vec(&changed).unwrap()).is_err(),
                "{field}"
            );
        }
    }

    #[test]
    fn strict_public_continuation_and_order() {
        let receipt = |event: &str, id: u64, n: u64, state: &str| {
            json!({
                "event": event, "transactionId": format!("{id:064x}"),
                "contractAddress": "a".repeat(64), "height": n.to_string(),
                "blockHash": format!("{n:064x}"), "finalizedHeight": (n + 1).to_string(),
                "finalizedHash": format!("{:064x}", n + 1),
                "extrinsicIndex": 2, "extrinsicHash": format!("{:064x}", 100 + id),
                "contractStateSha256": state
            })
        };
        let report = json!({
            "deployment": receipt("Deploy", 1, 10, DEPLOY_SHA),
            "call": receipt("Call", 2, 12, CALL_SHA),
            "secondCall": receipt("Call", 3, 14, SECOND_CALL_SHA),
        });
        let encode = |report: &Value| serde_json::to_vec(report).unwrap();
        assert_eq!(
            serde_json::to_value(parse(&encode(&report)).unwrap()).unwrap(),
            report
        );
        for (field, value) in [
            ("contractAddress", json!("e".repeat(64))),
            ("transactionId", report["call"]["transactionId"].clone()),
            (
                "extrinsicHash",
                report["deployment"]["extrinsicHash"].clone(),
            ),
            ("blockHash", report["call"]["finalizedHash"].clone()),
            ("event", json!("Deploy")),
            ("height", report["call"]["finalizedHeight"].clone()),
            ("contractStateSha256", json!(CALL_SHA)),
            ("unexpected", json!(true)),
        ] {
            let mut changed = report.clone();
            changed["secondCall"][field] = value;
            assert!(parse(&encode(&changed)).is_err(), "{field}");
        }
        let mut null = report;
        null["secondCall"] = Value::Null;
        assert!(parse(&encode(&null)).is_err());
    }
}
