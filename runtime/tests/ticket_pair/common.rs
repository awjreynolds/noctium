//! Artifacts, contract states and ledger verdicts shared by the live run and the audit.
use anyhow::{Context, Result, bail, ensure};
use coin_structure::contract::ContractAddress;
use ledger::{
    error::{EffectsCheckError, MalformedTransaction, SequencingCheckError, TransactionInvalid},
    semantics::{TransactionContext, TransactionResult},
    structure::{ContractAction, ContractCall, LedgerState, ProofMarker, Transaction},
    verify::WellFormedStrictness,
};
use noctium_runtime::{
    Db, Plan,
    certified_pair::{CertifiedContract, CertifiedPair, Refusal, Side},
    create_state, field_decimal,
    funding::{CONTRACT_SEGMENT, SealedTransaction},
};
use onchain_runtime::{
    context::{BlockContext, QueryContext},
    error::TranscriptRejected,
    state::{ChargedState, ContractOperation, ContractState, EntryPointBuf},
    vm_error::OnchainProgramError,
};
use serde_json::{Value as Json, json};
use serialize::{Deserializable, Serializable, Tagged, tagged_deserialize, tagged_serialize};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, path::PathBuf};

pub type ProvedCall = ContractCall<ProofMarker, Db>;

pub fn sha(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

pub fn encode<T: Serializable + Tagged>(value: &T) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    tagged_serialize(value, &mut bytes)?;
    Ok(bytes)
}

pub fn decode<T: Deserializable + Tagged>(mut bytes: &[u8]) -> Result<T> {
    let value = tagged_deserialize(&mut bytes)?;
    ensure!(bytes.is_empty(), "trailing bytes");
    Ok(value)
}

pub fn text<'a>(value: &'a Json, key: &str) -> Result<&'a str> {
    value[key]
        .as_str()
        .with_context(|| format!("missing {key}"))
}

pub fn number(value: &Json, key: &str) -> Result<u64> {
    value[key]
        .as_u64()
        .with_context(|| format!("missing {key}"))
}

pub fn payload(value: &Json, key: &str) -> Result<Vec<u8>> {
    Ok(hex::decode(text(value, key)?)?)
}

pub fn root() -> Result<PathBuf> {
    Ok(env::var("NOCTIUM_PAIR_ROOT")?.into())
}

/// The public digests which the caller of this test authenticated.
pub fn pins() -> Result<Json> {
    Ok(serde_json::from_str(&env::var("NOCTIUM_PAIR_PINS")?)?)
}

pub fn address(value: &str) -> Result<ContractAddress> {
    let bytes = hex::decode(value)?
        .try_into()
        .map_err(|_| anyhow::anyhow!("address length"))?;
    Ok(ContractAddress(base_crypto::hash::HashOutput(bytes)))
}

pub fn booth_data(plan: &Plan, quota: &ContractAddress, sold: u64) -> Result<ChargedState<Db>> {
    Ok(create_state(
        plan,
        &BTreeMap::from([
            ("quota".into(), json!({"kind":"bytes","values":quota.0.0})),
            ("sold".into(), json!(sold.to_string())),
        ]),
    )?)
}

pub fn quota_data(plan: &Plan, left: u64) -> Result<ChargedState<Db>> {
    Ok(create_state(
        plan,
        &BTreeMap::from([("left".into(), json!(left.to_string()))]),
    )?)
}

/// The exact state of a contract with one installed operation.
pub fn contract_state(
    data: ChargedState<Db>,
    entrypoint: &str,
    operation: ContractOperation,
) -> Result<ContractState<Db>> {
    let mut state = ContractState::<Db>::default();
    state.data = data;
    state.operations = state
        .operations
        .insert(EntryPointBuf(entrypoint.as_bytes().to_vec()), operation);
    Ok(state)
}

/// The actions of the only intent which touches a contract.
fn actions(transaction: &SealedTransaction) -> Result<Vec<ContractAction<ProofMarker, Db>>> {
    let Transaction::Standard(standard) = transaction else {
        bail!("expected a standard transaction");
    };
    let mut found = vec![];
    for entry in standard.intents.iter() {
        let (segment, intent) = (*entry.0, &entry.1);
        ensure!(
            segment == CONTRACT_SEGMENT || intent.actions.is_empty(),
            "contract actions outside the contract intent"
        );
        found.extend(intent.actions.iter_deref().cloned());
    }
    Ok(found)
}

/// The calls of the transaction's contract intent, in their recorded order.
pub fn calls(transaction: &SealedTransaction) -> Result<Vec<ProvedCall>> {
    actions(transaction)?
        .into_iter()
        .map(|action| match action {
            ContractAction::Call(call) => Ok((*call).clone()),
            _ => bail!("expected only calls"),
        })
        .collect()
}

/// The address and state which a deployment transaction creates.
pub fn deployed(transaction: &SealedTransaction) -> Result<(String, ContractState<Db>)> {
    let actions = actions(transaction)?;
    let [ContractAction::Deploy(deploy)] = actions.as_slice() else {
        bail!("expected one deployment");
    };
    Ok((
        hex::encode(deploy.address().0.0),
        deploy.initial_state.clone(),
    ))
}

/// The public view of one call: where it goes, what it commits to and what it claims.
pub fn describe(call: &ProvedCall) -> Json {
    let claims = call
        .guaranteed_transcript
        .iter()
        .chain(&call.fallible_transcript)
        .flat_map(|transcript| transcript.effects.claimed_contract_calls.iter())
        .map(|claim| {
            let (_, target, selector, commitment) = (*claim).into_inner();
            json!({"target": hex::encode(target.0.0), "selector": hex::encode(selector.0),
                "commitment": field_decimal(commitment)})
        })
        .collect::<Vec<_>>();
    json!({
        "address": hex::encode(call.address.0.0),
        "entrypoint": String::from_utf8_lossy(&call.entry_point.0),
        "selector": hex::encode(call.entry_point.ep_hash().0),
        "commitment": field_decimal(call.communication_commitment),
        "claims": claims,
    })
}

/// Run a call's public transcripts from `data`. `Err` holds the ledger's reason.
pub fn run_transcripts(
    call: &ProvedCall,
    data: &ChargedState<Db>,
    ledger: &LedgerState<Db>,
) -> std::result::Result<ChargedState<Db>, String> {
    let mut context = QueryContext::new(data.clone(), call.address);
    for part in call
        .guaranteed_transcript
        .iter()
        .chain(&call.fallible_transcript)
    {
        context = context
            .run_transcript(part, &ledger.parameters.cost_model.runtime_cost_model)
            .map_err(|error| transcript_reason(&error))?
            .context;
    }
    Ok(context.state)
}

fn transcript_reason(error: &TranscriptRejected<Db>) -> String {
    match error {
        TranscriptRejected::Execution(OnchainProgramError::ReadMismatch { .. }) => {
            "ReadMismatch".into()
        }
        other => format!("Transcript: {other}"),
    }
}

fn malformed_reason(error: &MalformedTransaction<Db>) -> String {
    match error {
        MalformedTransaction::EffectsCheckFailure(
            EffectsCheckError::RealCallsSubsetCheckFailure(_),
        ) => "ClaimedCallMissing".into(),
        MalformedTransaction::SequencingCheckFailure(
            SequencingCheckError::CallSequencingViolation { .. },
        ) => "CallSequencingViolation".into(),
        MalformedTransaction::InvalidProof(_) => "InvalidProof".into(),
        other => format!("Malformed: {other}"),
    }
}

/// Apply the pinned ledger's own rules. `Ok` means it accepts every segment.
pub fn verdict(
    transaction: &SealedTransaction,
    ledger: &LedgerState<Db>,
    block: &BlockContext,
    strictness: WellFormedStrictness,
) -> std::result::Result<(), String> {
    let verified = transaction
        .well_formed(ledger, strictness, block.tblock)
        .map_err(|error| malformed_reason(&error))?;
    let context = TransactionContext {
        ref_state: ledger.clone(),
        block_context: block.clone(),
        whitelist: None,
    };
    match ledger.apply(&verified, &context).1 {
        TransactionResult::Success(_) => Ok(()),
        TransactionResult::Failure(TransactionInvalid::Transcript(error)) => {
            Err(transcript_reason(&error))
        }
        TransactionResult::Failure(other) => Err(format!("Invalid: {other}")),
        TransactionResult::PartialSuccess(..) => Err("PartialSuccess".into()),
    }
}

/// Ask the library whether a deployed pair is the certified booth and quota. The record
/// groups the library's reasons, so translate them. Any other reason is not expected here.
pub fn admit(
    booth: &ContractState<Db>,
    quota: (&ContractAddress, &ContractState<Db>),
    plans: (&Plan, &Plan),
    totals: (u64, u64),
    verifiers: (&[u8], &[u8]),
) -> Result<Option<&'static str>> {
    let total = |name: &str, value: u64| BTreeMap::from([(name.into(), json!(value.to_string()))]);
    let pair = CertifiedPair {
        caller: CertifiedContract {
            plan: plans.0,
            verifier: &decode(verifiers.0)?,
            values: total("sold", totals.0),
        },
        callee: CertifiedContract {
            plan: plans.1,
            verifier: &decode(verifiers.1)?,
            values: total("left", totals.1),
        },
        callee_cell: "quota",
    };
    match pair.admit(booth, quota.0, quota.1) {
        Ok(()) => Ok(None),
        Err(Refusal::OperationNames(Side::Caller) | Refusal::VerifierKey(Side::Caller)) => {
            Ok(Some("caller operation"))
        }
        Err(Refusal::OperationNames(Side::Callee) | Refusal::VerifierKey(Side::Callee)) => {
            Ok(Some("callee operation"))
        }
        Err(Refusal::CalleeAddress | Refusal::State(Side::Caller)) => {
            Ok(Some("caller state or callee address"))
        }
        Err(Refusal::State(Side::Callee)) => Ok(Some("callee state")),
        Err(other) => Err(other.into()),
    }
}
