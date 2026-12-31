use super::*;
use ledger::{
    error::TransactionInvalid,
    structure::{ContractCall, ProofMarker},
};
use onchain_runtime::{error::TranscriptRejected, vm_error::OnchainProgramError};

pub(super) fn state(plan: &Plan, step: &Step, actual: &ContractState<Db>) -> Result<()> {
    ensure!(
        crate::replay_state(plan, &step.state)?.get_ref() == actual.data.get_ref(),
        "{}: wrong application state",
        step.id
    );
    Ok(())
}

pub(super) fn time_read(
    call: &ContractCall<ProofMarker, Db>,
    before: &ContractState<Db>,
    parameters: &LedgerParameters,
    deadline: u64,
) -> Result<()> {
    let guaranteed = call
        .guaranteed_transcript
        .as_ref()
        .context("no guaranteed reads")?;
    let program = guaranteed.program.iter_deref().cloned().collect::<Vec<_>>();
    let mut context = QueryContext::new(before.data.clone(), call.address);
    let cost = &parameters.cost_model.runtime_cost_model;
    context.call_context.tblock = Timestamp::from_secs(deadline - 1);
    context.query(&program, None, cost)?;
    context.call_context.tblock = Timestamp::from_secs(deadline);
    ensure!(
        matches!(
            context.query(&program, None, cost),
            Err(TranscriptRejected::Execution(
                OnchainProgramError::ReadMismatch { .. }
            ))
        ),
        "release has no guaranteed deadline read"
    );
    Ok(())
}

pub(super) fn refusal(
    tx: &SealedTransaction,
    snapshot: &Snapshot,
    delay: bool,
    deadline: u64,
) -> Result<&'static str> {
    let block = &snapshot.block;
    let verified = tx.well_formed(
        &snapshot.state,
        WellFormedStrictness::default(),
        block.tblock,
    )?;
    let context = TransactionContext {
        ref_state: snapshot.state.clone(),
        block_context: block.clone(),
        whitelist: None,
    };
    let Err(reason) = snapshot.state.apply_guaranteed_only(verified, &context) else {
        anyhow::bail!("guaranteed execution succeeded")
    };
    let mismatch = matches!(
        reason,
        TransactionInvalid::Transcript(TranscriptRejected::Execution(
            OnchainProgramError::ReadMismatch { .. }
        ))
    );
    if delay {
        ensure!(
            mismatch && block.tblock.to_secs() >= deadline,
            "wrong deadline refusal: {reason}"
        );
        let (_, call) = tx.calls().next().context("missing release")?;
        let state = snapshot
            .state
            .contract
            .get(&call.address)
            .context("missing escrow")?;
        time_read(&call, &state, &snapshot.state.parameters, deadline)?;
        Ok("ReadMismatch")
    } else {
        match reason {
            TransactionInvalid::ReplayProtectionViolation(_) => Ok("ReplayProtectionViolation"),
            TransactionInvalid::DustDoubleSpend(_) => Ok("DustDoubleSpend"),
            _ if mismatch => Ok("ReadMismatch"),
            _ => anyhow::bail!("unexpected replay refusal: {reason}"),
        }
    }
}

pub(super) fn event(step: &Step, address: &str, logs: &[FinalizedContractLog]) -> Result<Json> {
    if step.id != "P.pause" {
        ensure!(logs.is_empty(), "unexpected log");
        return Ok(Json::Null);
    }
    let [log] = logs else {
        anyhow::bail!("expected one pause event")
    };
    let raw = encode(&log.item)?;
    let item: VersionedLogItem<Db> = native_decode(&raw)?;
    ensure!(
        hex::encode(log.address.0.0) == address
            && log.entry_point.0 == b"pause"
            && item.version == 1
            && item.event_type == LogEventType::Paused,
        "wrong log identity"
    );
    let StateValue::Cell(data) = &item.data else {
        anyhow::bail!("expected byte payload")
    };
    ensure!(
        data.alignment == Alignment::singleton(AlignmentAtom::Bytes { length: 0 })
            && data.value.0.len() == 1
            && data.value.0[0].0.is_empty(),
        "expected Bytes<0>"
    );
    Ok(
        json!({"address":address,"entry":"pause","version":1,"tag":8,"payload":"",
        "raw":hex::encode(&raw),"sha256":hex::encode(sha2::Sha256::digest(&raw))}),
    )
}

fn lifetime(tx: &SealedTransaction) -> Result<(u64, u64)> {
    let ttl = tx
        .intents()
        .map(|(_, i)| i.ttl.to_secs())
        .min()
        .context("no TTL")?;
    let ctime = tx
        .intents()
        .find_map(|(_, i)| i.dust_actions.as_ref().map(|d| d.ctime.to_secs()))
        .context("missing DUST time")?;
    Ok((ttl, ctime))
}

pub(super) fn sealed(
    node: &Node,
    step: &Step,
    bound: &BoundTransaction,
    host: &Json,
    snapshot: &Snapshot,
) -> Result<Json> {
    let bytes = bound.bytes();
    let tx: SealedTransaction = native_decode(bytes)?;
    let params = &snapshot.state.parameters;
    ensure!(
        params.global_ttl.as_seconds() == 1_209_600
            && params.dust.dust_grace_period.as_seconds() == 10_800,
        "unexpected TTL or DUST policy"
    );
    let reference = PublicTransactionReference::from_bytes(
        node.policy.clone(),
        bytes,
        bound.after_height(),
        bound.expected_state(),
    )?
    .bound_view();
    ensure!(
        reference.transaction_id() == bound.transaction_id()
            && reference.intent_id() == bound.intent_id()
            && reference.contract_address() == bound.contract_address(),
        "sealed identity"
    );
    if !step.entry.is_empty() {
        let (_, call) = tx.calls().next().context("missing sealed call")?;
        ensure!(
            call.entry_point.0 == step.entry.as_bytes()
                && crate::field_decimal(call.communication_commitment) == host["commitment"],
            "sealed call differs from checked result"
        );
    }
    let (ttl, ctime) = lifetime(&tx)?;
    Ok(
        json!({"transaction":hex::encode(bytes), "sha256":hex::encode(sha2::Sha256::digest(bytes)),
        "extrinsic":hex::encode(node.metadata.extrinsic(bytes)?), "id":bound.transaction_id(),
        "intent":bound.intent_id(), "address":bound.contract_address(), "ttl":ttl, "ctime":ctime}),
    )
}

fn audit_call(
    row: &Json,
    step: &Step,
    tx: &SealedTransaction,
    prepared: &Prepared,
    before: &(ContractAddress, ContractState<Db>),
    params: &LedgerParameters,
    deadline: u64,
) -> Result<()> {
    let (_, call) = tx.calls().next().context("missing sealed call")?;
    let expected = prepared
        .intent
        .calls()
        .next()
        .context("missing prepared call")?;
    ensure!(
        call.address == before.0
            && call.entry_point == expected.entry_point
            && call.communication_commitment == expected.communication_commitment
            && call.guaranteed_transcript == expected.guaranteed_transcript
            && call.fallible_transcript == expected.fallible_transcript
            && row["host"] == prepared.host,
        "call or host evidence differs from rebuilt operation"
    );
    if step.id == "R.delay" {
        time_read(&call, &before.1, params, deadline)?;
    }
    if step.id == "P.pause" {
        let raw = hex_bytes(&row["event"]["raw"])?;
        let log = FinalizedContractLog {
            address: call.address,
            entry_point: call.entry_point.clone(),
            item: native_decode(&raw)?,
        };
        ensure!(
            event(step, &hex::encode(call.address.0.0), &[log])? == row["event"],
            "event bytes"
        );
    }
    Ok(())
}

fn audit_step(
    all: &Relations,
    step: &Step,
    row: &Json,
    deadline: u64,
    before: Option<&(ContractAddress, ContractState<Db>)>,
) -> Result<(ContractAddress, ContractState<Db>)> {
    let sealed = &row["sealed"];
    let bytes = hex_bytes(&sealed["transaction"])?;
    let tx: SealedTransaction = native_decode(&bytes)?;
    let params: LedgerParameters = native_decode(&hex_bytes(&row["parameters"])?)?;
    let block = BlockContext {
        tblock: Timestamp::from_secs(row["proof"]["time"].as_u64().context("time")?),
        ..Default::default()
    };
    let prepared = prepare(all, step, before, &params, &block)?;
    let policy = NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: DEVELOPMENT_GENESIS.into(),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: crate::profile::NAME.into(),
        max_dust: 10u128.pow(22),
    };
    let reference =
        PublicTransactionReference::from_bytes(policy, &bytes, 0, &encode(&prepared.after)?)?
            .bound_view();
    ensure!(
        sealed["id"] == reference.transaction_id()
            && sealed["intent"] == reference.intent_id()
            && sealed["address"] == reference.contract_address(),
        "sealed identity"
    );
    let (ttl, ctime) = lifetime(&tx)?;
    ensure!(
        sealed["ttl"] == ttl && sealed["ctime"] == ctime,
        "sealed lifetime"
    );
    if let Some(before) = before {
        audit_call(row, step, &tx, &prepared, before, &params, deadline)?;
        if step.id == "R.delay" {
            return Ok(before.clone());
        }
    }
    let receipt: FinalizedReceipt = serde_json::from_value(row["receipt"].clone())?;
    reference.check_receipt(&receipt)?;
    let state: ContractState<Db> = native_decode(&receipt.contract_state)?;
    ensure!(
        state == prepared.after
            && row["state"]
                == serde_json::to_value(crate::ledger_fields(
                    &relation(all, step).plan,
                    &state.data
                )?)?,
        "decoded state differs"
    );
    let address = ContractAddress(HashOutput(
        hex::decode(reference.contract_address())?
            .try_into()
            .map_err(|_| anyhow::anyhow!("address"))?,
    ));
    Ok((address, state))
}

#[test]
#[ignore = "requires compiled contracts, parameters and a captured development run"]
fn audit() -> Result<()> {
    let all = block_on(relations(&cache()?))?;
    let capture: Json = serde_json::from_slice(&fs::read(root()?.join("capture.json"))?)?;
    ensure!(
        capture["materials"] == materials(&all)?,
        "wrong circuit, plan or keys"
    );
    let deadline = capture["deadline"].as_u64().context("deadline")?;
    let steps = steps(deadline)?;
    let rows = capture["rows"].as_array().context("rows")?;
    ensure!(steps.len() == rows.len(), "missing or extra call");
    let mut states = BTreeMap::new();
    for (index, (step, row)) in steps.iter().zip(rows).enumerate() {
        ensure!(row["id"] == step.id, "wrong step");
        if step.id == "R.replay" {
            ensure!(row["sealed"] == rows[index - 1]["sealed"], "changed replay");
            continue;
        }
        let after = audit_step(&all, step, row, deadline, states.get(&step.lane))
            .with_context(|| step.id.clone())?;
        states.insert(step.lane.clone(), after);
    }
    Ok(())
}
