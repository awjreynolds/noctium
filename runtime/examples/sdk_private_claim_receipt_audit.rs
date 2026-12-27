//! Independently verify the selected synthetic PrivateClaim K9 receipt pair.
//! Usage: sdk_private_claim_receipt_audit [--verified-public-suffix] LOOPBACK_URL K9_SRS < receipts.json
//! The development node supplies finalized history and exact extrinsics.
//! The audit checks a pinned key and proof and returns the validated public pair.
//! The optional summary covers the ordered transcript fields after both binding headers.

use anyhow::{Context, Result, anyhow, ensure};
use base_crypto::fab::AlignedValue;
use ledger::structure::{ContractAction, PedersenDowngradeable, ProofVersioned, Transaction};
use noctium_runtime::{
    Db,
    artifacts::digest,
    client::{ContractEvent, FinalizedReceipt, NetworkPolicy, PublicTransactionReference},
    deployment_audit::{decode, encode},
    funding::{CONTRACT_SEGMENT, SealedTransaction},
    localnet::{DEVELOPMENT_GENESIS, Node, Rpc},
};
use onchain_runtime::{
    ops::{Key, Op},
    result_mode::ResultModeVerify,
    state::{AlignedValueChecked, ContractState, EntryPointBuf, StateValue},
};
use parity_scale_codec::Compact;
use parity_scale_codec::Decode;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    env,
    fs::File,
    io::{self, Read},
    path::Path,
    time::Duration,
};
use storage::arena::Sp;
use transient_crypto::{
    commitment::PureGeneratorPedersen,
    curve::Fr,
    proofs::{PARAMS_VERIFIER, ParamsVerifier},
    repr::FieldRepr,
};

const DEPLOY_SHA: &str = "0f206d51701b46958af098d2d026cdc4358d09c67ade02da1b1787c30fdb0edb";
const CALL_SHA: &str = "843a8cbaa90dfd3a5846586091e068e8b2c293622b6eb693a360c9691a2950a3";
const KEY_SHA: &str = "4533a65273ee1513eab8c85fcfb2e027695fa89627589cfcf7704535a4cd6e84";
const K9_SHA: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";
const DEPLOY_BYTES: usize = 1693;
const CALL_BYTES: usize = 1878;
const K9_BYTES: u64 = 98_692;
const INPUT_LIMIT: usize = 16_384;
const CLAIM: &[u8] = b"claim";
const PUBLIC_SUFFIX_DOMAIN: &[u8] =
    b"noctium:PrivateClaim.claim:K9:midnight-ledger-10-zkir-4.0.0-rc.2:verified-public-suffix:v1\0";

#[derive(Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Receipt {
    event: ContractEvent,
    transaction_id: String,
    intent_id: String,
    contract_address: String,
    height: String,
    block_hash: String,
    finalized_height: String,
    finalized_hash: String,
    extrinsic_hash: String,
    extrinsic_index: u32,
    contract_state_sha256: String,
    contract_state_bytes: usize,
}

#[derive(Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct Pair {
    deployment: Receipt,
    call: Receipt,
}

#[derive(Debug, Serialize, PartialEq, Eq)]
struct PublicStatementSuffix {
    arity: u32,
    sha256: String,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct SuffixAudit<'a> {
    receipts: &'a Pair,
    public_statement_suffix: &'a PublicStatementSuffix,
}

fn height(value: &str) -> Result<u64> {
    let number = value.parse::<u64>()?;
    ensure!(number > 0 && number.to_string() == value, "height");
    Ok(number)
}

fn pinned_state(event: ContractEvent) -> Result<(&'static str, usize)> {
    match event {
        ContractEvent::Deploy => Ok((DEPLOY_SHA, DEPLOY_BYTES)),
        ContractEvent::Call => Ok((CALL_SHA, CALL_BYTES)),
        _ => Err(anyhow!("receipt event")),
    }
}

fn validate(record: &Receipt, event: ContractEvent) -> Result<()> {
    let (pin, len) = pinned_state(event)?;
    ensure!(
        record.event == event
            && record.contract_state_sha256 == pin
            && record.contract_state_bytes == len,
        "event or state"
    );
    for value in [
        &record.transaction_id,
        &record.intent_id,
        &record.contract_address,
        &record.block_hash,
        &record.finalized_hash,
        &record.extrinsic_hash,
    ] {
        ensure!(
            value.len() == 64
                && value
                    .bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
                && value.bytes().any(|b| b != b'0'),
            "digest"
        );
    }
    let included = height(&record.height)?;
    let finalized = height(&record.finalized_height)?;
    ensure!(
        included <= finalized
            && (included == finalized) == (record.block_hash == record.finalized_hash),
        "head"
    );
    Ok(())
}

fn parse(bytes: &[u8]) -> Result<Pair> {
    ensure!(bytes.len() <= INPUT_LIMIT, "input limit");
    let pair: Pair = serde_json::from_slice(bytes)?;
    let (deploy, call) = (&pair.deployment, &pair.call);
    validate(deploy, ContractEvent::Deploy)?;
    validate(call, ContractEvent::Call)?;
    ensure!(
        deploy.contract_address == call.contract_address
            && deploy.transaction_id != call.transaction_id
            && deploy.intent_id != call.intent_id
            && deploy.extrinsic_hash != call.extrinsic_hash
            && height(&deploy.finalized_height)? < height(&call.height)?,
        "crossed pair"
    );
    ensure!(
        [deploy.block_hash.as_str(), deploy.finalized_hash.as_str()]
            .iter()
            .all(|hash| *hash != call.block_hash && *hash != call.finalized_hash),
        "crossed block hashes"
    );
    Ok(pair)
}

fn policy() -> NetworkPolicy {
    NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: DEVELOPMENT_GENESIS.into(),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: noctium_runtime::profile::NAME.into(),
        max_dust: 10u128.pow(22),
    }
}

fn state(bytes: &[u8], event: ContractEvent) -> Result<ContractState<Db>> {
    let (pin, len) = pinned_state(event)?;
    ensure!(bytes.len() == len && digest(bytes) == pin, "state pin");
    let state: ContractState<Db> = decode(bytes)?;
    ensure!(
        encode(&state)? == bytes && state.operations.size() == 1,
        "canonical state"
    );
    let operation = state
        .operations
        .get(&EntryPointBuf(CLAIM.to_vec()))
        .context("claim")?;
    ensure!(
        digest(&encode(operation.v4_vk().context("verifier")?)?) == KEY_SHA,
        "claim key"
    );
    Ok(state)
}

fn cell(state: &StateValue<Db>) -> Result<AlignedValue> {
    let StateValue::Cell(value) = state else {
        return Err(anyhow!("claim cell"));
    };
    Ok((**value).clone())
}

fn checked(value: AlignedValue) -> Result<AlignedValueChecked> {
    value.try_into().map_err(|_| anyhow!("noncanonical field"))
}

fn claim_program(
    before: &ContractState<Db>,
    after: &ContractState<Db>,
) -> Result<Vec<Op<ResultModeVerify, Db>>> {
    let (StateValue::Array(initial), StateValue::Array(finalized)) =
        (before.data.get_ref(), after.data.get_ref())
    else {
        return Err(anyhow!("claim array"));
    };
    ensure!(
        initial.len() == 3 && finalized.len() == 3,
        "claim array length"
    );
    let root = cell(initial.get(0).context("root")?)?;
    let campaign = cell(initial.get(1).context("campaign")?)?;
    let (Some(StateValue::Map(empty)), Some(StateValue::Map(spent))) =
        (initial.get(2), finalized.get(2))
    else {
        return Err(anyhow!("claim map"));
    };
    ensure!(empty.is_empty() && spent.size() == 1, "spent shape");
    let entry = spent.iter().next().context("spent key")?;
    let (key, stored) = &*entry;
    let key = (**key).clone();
    let claimed = AlignedValue::from(true);
    ensure!(cell(stored)? == claimed, "spent value");
    let mut unchanged = after.clone();
    unchanged.data = before.data.clone();
    ensure!(
        encode(&unchanged)? == encode(before)?
            && cell(finalized.get(0).context("final root")?)? == root
            && cell(finalized.get(1).context("final campaign")?)? == campaign,
        "claim transition"
    );

    let push = |value: AlignedValue, storage| -> Result<_> {
        Ok(Op::Push {
            storage,
            value: StateValue::Cell(Sp::new(checked(value)?)),
        })
    };
    let pop = |result| Op::Popeq {
        cached: false,
        result,
    };
    let index = |slot: u8, push_path| -> Result<_> {
        Ok(Op::Idx {
            cached: false,
            push_path,
            path: vec![Key::Value(checked(AlignedValue::from(slot))?)].into(),
        })
    };
    Ok(vec![
        push(root.clone(), false)?,
        pop(root.clone()),
        push(campaign.clone(), false)?,
        pop(campaign.clone()),
        push(key.clone(), false)?,
        pop(key.clone()),
        Op::Dup { n: 0 },
        index(0, false)?,
        pop(root),
        Op::Dup { n: 0 },
        index(1, false)?,
        pop(campaign),
        Op::Dup { n: 0 },
        index(2, false)?,
        push(key.clone(), false)?,
        Op::Member,
        pop(false.into()),
        index(2, true)?,
        push(key, false)?,
        push(claimed, true)?,
        Op::Ins {
            cached: false,
            n: 2,
        },
    ])
}

fn public_statement_suffix(fields: &[Fr]) -> Result<PublicStatementSuffix> {
    let arity = u32::try_from(fields.len())?;
    let mut bytes = PUBLIC_SUFFIX_DOMAIN.to_vec();
    bytes.extend_from_slice(&arity.to_le_bytes());
    for field in fields {
        bytes.extend(field.as_le_bytes());
    }
    Ok(PublicStatementSuffix {
        arity,
        sha256: digest(&bytes),
    })
}

fn verify_claim(
    bytes: &[u8],
    before: &ContractState<Db>,
    after: &ContractState<Db>,
    params: &ParamsVerifier,
) -> Result<PublicStatementSuffix> {
    let tx: SealedTransaction = decode(bytes)?;
    ensure!(encode(&tx)? == bytes, "canonical native transaction");
    let Transaction::Standard(tx) = tx else {
        return Err(anyhow!("transaction type"));
    };
    let intent = tx
        .intents
        .get(&CONTRACT_SEGMENT)
        .context("contract intent")?;
    let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
        return Err(anyhow!("claim action"));
    };
    ensure!(
        intent.actions.len() == 1
            && call.entry_point.0 == CLAIM
            && call.fallible_transcript.is_none(),
        "claim identity"
    );
    let ProofVersioned::V4(proof) = &call.proof else {
        return Err(anyhow!("proof version"));
    };
    let expected = claim_program(before, after)?;
    let transcript = call
        .guaranteed_transcript
        .as_ref()
        .context("guaranteed transcript")?;
    ensure!(
        transcript.program.iter_deref().eq(expected.iter()),
        "claim program"
    );
    let operation = before
        .operations
        .get(&call.entry_point)
        .context("deployed operation")?;
    let verifier = operation.v4_vk().context("deployed verifier")?;
    let binding =
        <PureGeneratorPedersen as PedersenDowngradeable<Db>>::downgrade(&intent.binding_commitment);
    let fields = call.public_inputs(binding)?;
    let mut expected_fields = Vec::new();
    for op in &expected {
        op.field_repr(&mut expected_fields);
    }
    ensure!(
        fields.len() == expected_fields.len() + 2
            && fields[1] == call.communication_commitment
            && fields[2..] == expected_fields,
        "public statement"
    );
    verifier.verify(params, proof, fields.iter().copied())?;
    verifier.verify(&PARAMS_VERIFIER, proof, fields.iter().copied())?;
    for index in 0..fields.len() {
        let mut changed = fields.clone();
        changed[index] = Fr::from(u64::from(fields[index] == Fr::from(0u64)));
        ensure!(
            verifier.verify(params, proof, changed.into_iter()).is_err(),
            "altered public statement accepted"
        );
    }
    // The proof checks both headers. The comparable transcript excludes them.
    public_statement_suffix(&fields[2..])
}

fn hex_bytes(value: &Value) -> Result<Vec<u8>> {
    let text = value.as_str().context("hex string")?;
    Ok(hex::decode(text.strip_prefix("0x").unwrap_or(text))?)
}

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

fn observe(node: &Node, rpc: &Rpc, record: &Receipt) -> Result<(Vec<u8>, ContractState<Db>)> {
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
    let expected = hex_bytes(&rpc.call(
        "midnight_contractState",
        json!([record.contract_address, format!("0x{block_hash}")]),
    )?)?;
    let contract = state(&expected, record.event)?;
    let reference =
        PublicTransactionReference::from_bytes(policy(), native, included - 1, &expected)?;
    ensure!(
        reference.transaction_id() == record.transaction_id
            && reference.contract_address() == record.contract_address
            && reference.event() == record.event,
        "transaction identity"
    );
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

    // The observer validates a fresh tip. Link the earlier receipt head to it
    // and independently check the state at the exact recorded head.
    let archived = height(&record.finalized_height)?;
    ensure!(archived <= seen.finalized_height, "unfinalized height");
    let head = hex::encode(hex_bytes(
        &rpc.call("chain_getBlockHash", json!([archived]))?,
    )?);
    ensure!(head == record.finalized_hash, "archived head");
    node.finalized_ledger_parameters_at(&head, archived)?;
    let head_state = hex_bytes(&rpc.call(
        "midnight_contractState",
        json!([seen.contract_address, format!("0x{head}")]),
    )?)?;
    ensure!(head_state == expected, "archived state");
    seen.finalized_hash = head;
    seen.finalized_height = archived;
    reference.check_receipt(&seen)?;
    ensure!(project_receipt(seen) == *record, "receipt mismatch");
    Ok((native.to_vec(), contract))
}

fn project_receipt(seen: FinalizedReceipt) -> Receipt {
    Receipt {
        event: seen.event,
        transaction_id: seen.transaction_id,
        intent_id: seen.intent_id,
        contract_address: seen.contract_address,
        height: seen.height.to_string(),
        block_hash: seen.block_hash,
        finalized_height: seen.finalized_height.to_string(),
        finalized_hash: seen.finalized_hash,
        extrinsic_hash: seen.extrinsic_hash,
        extrinsic_index: seen.extrinsic_index,
        contract_state_sha256: digest(&seen.contract_state),
        contract_state_bytes: seen.contract_state.len(),
    }
}

fn read_parameters(path: &Path) -> Result<ParamsVerifier> {
    let mut bytes = Vec::new();
    File::open(path)?
        .take(K9_BYTES + 1)
        .read_to_end(&mut bytes)?;
    ensure!(
        bytes.len() as u64 == K9_BYTES && digest(&bytes) == K9_SHA,
        "K9 parameters"
    );
    Ok(ParamsVerifier::read(bytes.as_slice())?)
}

fn audit_arguments(args: &[String]) -> Result<(&str, &str, bool)> {
    match args {
        [endpoint, srs] if !endpoint.starts_with("--") => Ok((endpoint, srs, false)),
        [flag, endpoint, srs] if flag == "--verified-public-suffix" => Ok((endpoint, srs, true)),
        _ => Err(anyhow!("arguments")),
    }
}

fn public_output(
    receipts: &Pair,
    suffix: &PublicStatementSuffix,
    include_suffix: bool,
) -> Result<String> {
    if include_suffix {
        return Ok(serde_json::to_string(&SuffixAudit {
            receipts,
            public_statement_suffix: suffix,
        })?);
    }
    Ok(serde_json::to_string(receipts)?)
}

fn audit() -> Result<String> {
    let args: Vec<_> = env::args().skip(1).collect();
    let (endpoint, srs, include_suffix) = audit_arguments(&args)?;
    let url = reqwest::Url::parse(endpoint)?;
    ensure!(
        url.scheme() == "http"
            && matches!(url.host_str(), Some("127.0.0.1" | "[::1]"))
            && url.port().is_some()
            && url.path() == "/"
            && url.username().is_empty()
            && url.password().is_none()
            && url.query().is_none()
            && url.fragment().is_none(),
        "loopback URL"
    );
    let mut input = Vec::new();
    io::stdin()
        .take(INPUT_LIMIT as u64 + 1)
        .read_to_end(&mut input)?;
    let pair = parse(&input)?;
    let params = read_parameters(Path::new(srs))?;
    let timeout = Duration::from_secs(30);
    let node = Node::connect(endpoint, policy(), timeout, 64 << 20, 100_000)?;
    node.check_development_runtime()?;
    let rpc = Rpc::new(endpoint, timeout, 64 << 20)?;
    let (_, deployed) = observe(&node, &rpc, &pair.deployment)?;
    let (native, claimed) = observe(&node, &rpc, &pair.call)?;
    let suffix = verify_claim(&native, &deployed, &claimed, &params)?;
    public_output(&pair, &suffix, include_suffix)
}

fn main() -> Result<()> {
    let verified = audit().map_err(|_| anyhow!("PrivateClaim public receipt audit failed"))?;
    println!("{verified}");
    Ok(())
}

#[cfg(test)]
#[path = "../tests/common/refusal.rs"]
mod refusal;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::refusal::refused;
    use noctium_runtime::field_value;
    use onchain_runtime::state::ChargedState;
    use parity_scale_codec::Encode;
    use storage::storage::HashMap;

    fn row(event: ContractEvent, id: &str, included: u64) -> Value {
        let (pin, len) = pinned_state(event).unwrap();
        json!({
            "event": event, "transactionId": id.repeat(64), "intentId": id.repeat(64),
            "contractAddress": "a".repeat(64), "height": included.to_string(),
            "blockHash": id.repeat(64), "finalizedHeight": (included + 1).to_string(),
            "finalizedHash": if included == 10 {"c".repeat(64)} else {"d".repeat(64)}, "extrinsicHash": id.repeat(64),
            "extrinsicIndex": 2, "contractStateSha256": pin, "contractStateBytes": len,
        })
    }

    #[test]
    fn normalized_pair_is_strict() {
        let pair = json!({
            "deployment": row(ContractEvent::Deploy, "1", 10),
            "call": row(ContractEvent::Call, "2", 12),
        });
        let input = serde_json::to_vec(&pair).unwrap();
        assert_eq!(serde_json::to_value(parse(&input).unwrap()).unwrap(), pair);
        for (field, value, reason) in [
            ("event", json!("Deploy"), "event or state"),
            ("intentId", json!("1".repeat(64)), "crossed pair"),
            ("intentId", json!("0".repeat(64)), "digest"),
            (
                "extrinsicIndex",
                json!(-1),
                "invalid value: integer `-1`, expected u32",
            ),
            ("height", json!("012"), "height"),
            (
                "height",
                json!(12),
                "invalid type: integer `12`, expected a string",
            ),
            ("contractAddress", json!("e".repeat(64)), "crossed pair"),
            ("blockHash", json!("B".repeat(64)), "digest"),
            ("blockHash", json!("1".repeat(64)), "crossed block hashes"),
            (
                "finalizedHash",
                json!("c".repeat(64)),
                "crossed block hashes",
            ),
            ("finalizedHeight", json!("10"), "head"),
            ("finalizedHeight", json!("12"), "head"),
            ("contractStateSha256", json!(DEPLOY_SHA), "event or state"),
            ("contractStateBytes", json!(DEPLOY_BYTES), "event or state"),
            ("unexpected", json!(true), "unknown field `unexpected`"),
        ] {
            let mut changed = pair.clone();
            changed["call"][field] = value;
            refusal::refused_in(field, parse(&serde_json::to_vec(&changed).unwrap()), reason);
        }
        let duplicate = String::from_utf8(input).unwrap().replacen(
            "\"extrinsicIndex\":2",
            "\"extrinsicIndex\":2,\"extrinsicIndex\":2",
            1,
        );
        refused(
            parse(duplicate.as_bytes()),
            "duplicate field `extrinsicIndex`",
        );
        refused(parse(&vec![b' '; INPUT_LIMIT + 1]), "input limit");
    }

    #[test]
    fn suffix_output_requires_explicit_opt_in() {
        let mode = |args: &[&str]| {
            let args: Vec<_> = args.iter().map(ToString::to_string).collect();
            audit_arguments(&args).map(|(_, _, include_suffix)| include_suffix)
        };
        let endpoint = "http://127.0.0.1:9944/";
        let srs = "bls_midnight_2p9";
        let flag = "--verified-public-suffix";
        assert!(!mode(&[endpoint, srs]).unwrap());
        assert!(mode(&[flag, endpoint, srs]).unwrap());
        for args in [
            vec![flag, endpoint],
            vec![endpoint, srs, flag],
            vec!["--unknown", endpoint, srs],
            vec![flag, flag, endpoint, srs],
        ] {
            refused(mode(&args), "arguments");
        }

        let receipt_json = json!({
            "deployment": row(ContractEvent::Deploy, "1", 10),
            "call": row(ContractEvent::Call, "2", 12),
        });
        let pair = parse(&serde_json::to_vec(&receipt_json).unwrap()).unwrap();
        let one = Fr::from(1u64);
        let two = Fr::from(2u64);
        let suffix = public_statement_suffix(&[one, two]).unwrap();
        assert_ne!(
            suffix.sha256,
            public_statement_suffix(&[two, one]).unwrap().sha256
        );
        assert_ne!(
            suffix.sha256,
            public_statement_suffix(&[one]).unwrap().sha256
        );
        assert_eq!(
            public_output(&pair, &suffix, false).unwrap(),
            serde_json::to_string(&pair).unwrap()
        );
        let output: Value =
            serde_json::from_str(&public_output(&pair, &suffix, true).unwrap()).unwrap();
        assert_eq!(
            output,
            json!({"receipts": receipt_json,
                "publicStatementSuffix": {"arity": 2, "sha256": suffix.sha256}})
        );
    }

    #[test]
    fn unsigned_v4_payload_has_exact_lengths() {
        let payload = vec![42; 256];
        let mut envelope = vec![4, 38, 2];
        Compact(256u32).encode_to(&mut envelope);
        envelope.extend_from_slice(&payload);
        let mut encoded = Compact(envelope.len() as u32).encode();
        encoded.extend(envelope);
        assert_eq!(native_bytes(&encoded).unwrap(), payload);
        for n in 0..encoded.len() {
            refusal::refused_in(
                n,
                native_bytes(&encoded[..n]),
                if n < 2 {
                    "Not enough data to fill buffer"
                } else {
                    "extrinsic envelope"
                },
            );
        }
        let mut extra = encoded.clone();
        extra.push(0);
        refused(native_bytes(&extra), "extrinsic envelope");
        encoded[2] = 5;
        refused(native_bytes(&encoded), "extrinsic envelope");
    }

    fn claim_state(spent: Option<AlignedValue>) -> ContractState<Db> {
        let cell = |value: AlignedValue| StateValue::Cell(Sp::new(value));
        let mut entries = HashMap::new();
        if let Some(value) = spent {
            entries = entries.insert(field_value(Fr::from(7u64)), cell(value));
        }
        let slots = vec![
            cell(field_value(Fr::from(5u64))),
            cell(field_value(Fr::from(6u64))),
            StateValue::Map(entries),
        ];
        ContractState {
            data: ChargedState::new(StateValue::Array(slots.into())),
            ..Default::default()
        }
    }

    #[test]
    fn a_claim_stores_true_in_one_byte_and_uses_one_byte_slot_keys() {
        let before = claim_state(None);
        let after = claim_state(Some(AlignedValue::from(true)));
        let program = claim_program(&before, &after).unwrap();
        let slots: Vec<_> = program
            .iter()
            .filter_map(|op| match op {
                Op::Idx { path, .. } => Some(path.iter_deref().cloned().collect::<Vec<_>>()),
                _ => None,
            })
            .collect();
        let key = |slot: u8| vec![Key::Value(checked(AlignedValue::from(slot)).unwrap())];
        assert_eq!(slots, [key(0), key(1), key(2), key(2)]);
        for wrong in [
            field_value(Fr::from(1u64)),
            AlignedValue::from(false),
            AlignedValue::from(2u8),
            AlignedValue::from(1u16),
        ] {
            refused(
                claim_program(&before, &claim_state(Some(wrong))),
                "spent value",
            );
        }
    }

    fn archive_envelope(native: &[u8], pallet: u8, call: u8) -> Vec<u8> {
        let mut payload = vec![4, pallet, call];
        Compact(u32::try_from(native.len()).unwrap()).encode_to(&mut payload);
        payload.extend_from_slice(native);
        let mut encoded = Compact(u32::try_from(payload.len()).unwrap()).encode();
        encoded.extend(payload);
        encoded
    }

    fn extrinsic_hash(encoded: &[u8]) -> String {
        use blake2::{Blake2b, Digest, digest::consts::U32};
        hex::encode(Blake2b::<U32>::digest(encoded))
    }

    fn submitted_call_fields(transaction: &SealedTransaction) -> Vec<Fr> {
        let Transaction::Standard(standard) = transaction else {
            panic!("archived standard transaction");
        };
        let intent = standard.intents.get(&CONTRACT_SEGMENT).unwrap();
        let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
            panic!("archived claim call");
        };
        let binding = <PureGeneratorPedersen as PedersenDowngradeable<Db>>::downgrade(
            &intent.binding_commitment,
        );
        call.public_inputs(binding).unwrap()
    }

    fn reject_rebound_claims(
        deployment: &[u8],
        claim: &[u8],
        claimed: &FinalizedReceipt,
        before: &ContractState<Db>,
        after: &ContractState<Db>,
        params: &ParamsVerifier,
    ) {
        let Transaction::Standard(deployed) = decode::<SealedTransaction>(deployment).unwrap()
        else {
            panic!("archived deployment");
        };
        let other_intent = deployed.intents.get(&CONTRACT_SEGMENT).unwrap();
        let original: SealedTransaction = decode(claim).unwrap();
        let original_fields = submitted_call_fields(&original);
        for expected_index in [0, 1] {
            let mut altered = original.clone();
            let Transaction::Standard(standard) = &mut altered else {
                panic!("archived claim");
            };
            let mut intent = (*standard.intents.get(&CONTRACT_SEGMENT).unwrap()).clone();
            if expected_index == 0 {
                intent.binding_commitment = other_intent.binding_commitment.clone();
            } else {
                let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
                    panic!("archived claim call");
                };
                let mut changed = (**call).clone();
                changed.communication_commitment = call.communication_commitment + Fr::from(1u64);
                intent.actions = vec![ContractAction::Call(Sp::new(changed))].into();
            }
            standard.intents = standard.intents.insert(CONTRACT_SEGMENT, intent);
            let changed_fields = submitted_call_fields(&altered);
            assert_eq!(changed_fields.len(), original_fields.len());
            let changed: Vec<_> = original_fields
                .iter()
                .zip(&changed_fields)
                .enumerate()
                .filter_map(|(index, (original, altered))| (original != altered).then_some(index))
                .collect();
            assert_eq!(changed, [expected_index]);
            assert_eq!(
                public_statement_suffix(&changed_fields[2..]).unwrap(),
                public_statement_suffix(&original_fields[2..]).unwrap()
            );

            let bytes = encode(&altered).unwrap();
            let reference = PublicTransactionReference::from_bytes(
                policy(),
                &bytes,
                claimed.height - 1,
                &claimed.contract_state,
            )
            .unwrap();
            assert_eq!(reference.contract_address(), claimed.contract_address);
            assert_eq!(reference.event(), ContractEvent::Call);
            assert_ne!(reference.transaction_id(), claimed.transaction_id);
            assert!(reference.check_receipt(claimed).is_err());
            assert!(verify_claim(&bytes, before, after, params).is_err());
        }
    }

    fn reject_other_cell_forms(
        claim: &[u8],
        before: &ContractState<Db>,
        after: &ContractState<Db>,
        params: &ParamsVerifier,
    ) {
        let original: SealedTransaction = decode(claim).unwrap();
        let altered = |operation: usize, replacement: Op<ResultModeVerify, Db>| {
            let mut altered = original.clone();
            let Transaction::Standard(standard) = &mut altered else {
                panic!("archived claim");
            };
            let mut intent = (*standard.intents.get(&CONTRACT_SEGMENT).unwrap()).clone();
            let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
                panic!("archived claim call");
            };
            let mut changed = (**call).clone();
            let mut transcript = (**changed.guaranteed_transcript.as_ref().unwrap()).clone();
            let mut program: Vec<_> = transcript.program.iter_deref().cloned().collect();
            assert_ne!(program[operation], replacement);
            program[operation] = replacement;
            transcript.program = program.into();
            changed.guaranteed_transcript = Some(Sp::new(transcript));
            intent.actions = vec![ContractAction::Call(Sp::new(changed))].into();
            standard.intents = standard.intents.insert(CONTRACT_SEGMENT, intent);
            encode(&altered).unwrap()
        };
        let slot = |value| Op::Idx {
            cached: false,
            push_path: false,
            path: vec![Key::Value(checked(value).unwrap())].into(),
        };
        let stored = |value| Op::Push {
            storage: true,
            value: StateValue::Cell(Sp::new(checked(value).unwrap())),
        };
        for (operation, replacement) in [
            (7, slot(field_value(Fr::from(0u64)))),
            (19, stored(field_value(Fr::from(1u64)))),
            (19, stored(AlignedValue::from(false))),
        ] {
            refused(
                verify_claim(&altered(operation, replacement), before, after, params),
                "claim program",
            );
        }
    }

    #[test]
    #[ignore = "requires NOCTIUM_PUBLIC_PRIVATE_CLAIM_RAW with the retained public audit files"]
    fn archived_k9_proof_and_pinned_states() {
        let raw = std::path::PathBuf::from(
            env::var_os("NOCTIUM_PUBLIC_PRIVATE_CLAIM_RAW").expect("public audit directory"),
        );
        assert!(raw.is_absolute());
        let pins: Value =
            serde_json::from_str(include_str!("../../scripts/record-pins/private-claim.json"))
                .unwrap();
        let mut bytes = Vec::new();
        File::open(raw.join("execution/deployment.json"))
            .unwrap()
            .take(16 * 1024 * 1024)
            .read_to_end(&mut bytes)
            .unwrap();
        assert_eq!(digest(&bytes), pins["deployment"]);
        let archive: Value = serde_json::from_slice(&bytes).unwrap();
        let native_and_receipt = |role: &str, event: ContractEvent| {
            let entry = &archive[role];
            let receipt: FinalizedReceipt =
                serde_json::from_value(entry["receipt"].clone()).unwrap();
            assert_eq!(receipt.event, event);
            let native = hex_bytes(&entry["nativeTransactionHex"]).unwrap();
            // These call indices reconstruct the exact envelopes in this pinned archive.
            let encoded = archive_envelope(&native, 5, 0);
            let decoded = native_bytes(&encoded).unwrap();
            assert_eq!(decoded, native);
            assert_eq!(extrinsic_hash(&encoded), receipt.extrinsic_hash);
            let different_call = archive_envelope(&native, 5, 1);
            assert_eq!(native_bytes(&different_call).unwrap(), decoded);
            assert_ne!(extrinsic_hash(&different_call), receipt.extrinsic_hash);
            let reference = PublicTransactionReference::from_bytes(
                policy(),
                decoded,
                receipt.height - 1,
                &receipt.contract_state,
            )
            .unwrap();
            reference.check_receipt(&receipt).unwrap();
            (native, receipt)
        };
        let (deployment, deployed) = native_and_receipt("deployment", ContractEvent::Deploy);
        let (proof_tx, claimed) = native_and_receipt("call", ContractEvent::Call);
        let before = state(&deployed.contract_state, ContractEvent::Deploy).unwrap();
        let after = state(&claimed.contract_state, ContractEvent::Call).unwrap();
        assert!(state(&deployed.contract_state, ContractEvent::Call).is_err());
        assert!(state(&claimed.contract_state, ContractEvent::Deploy).is_err());
        let mut altered_state = claimed.contract_state.clone();
        altered_state[90] ^= 1;
        assert!(state(&altered_state, ContractEvent::Call).is_err());
        let params = read_parameters(&raw.join("params/bls_midnight_2p9")).unwrap();
        assert!(verify_claim(&deployment, &before, &after, &params).is_err());
        assert!(verify_claim(&proof_tx[..proof_tx.len() - 1], &before, &after, &params).is_err());
        let suffix = verify_claim(&proof_tx, &before, &after, &params).unwrap();
        assert_eq!(suffix.arity, 75);
        assert_eq!(
            suffix.sha256,
            "0af16c3eae73e872694156ac19ba675f6b2597eb2ff884f30f7ef609719d0958"
        );
        reject_rebound_claims(&deployment, &proof_tx, &claimed, &before, &after, &params);
        reject_other_cell_forms(&proof_tx, &before, &after, &params);
        let normalized = Pair {
            deployment: project_receipt(deployed),
            call: project_receipt(claimed),
        };
        assert!(parse(&serde_json::to_vec(&normalized).unwrap()).is_ok());
    }
}
