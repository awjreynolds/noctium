use super::{CheckedNativeCall, Db, nonzero_random, ordered_calls};
use anyhow::{Context, Result, bail, ensure};
use base_crypto::time::Timestamp;
use coin_structure::coin::PublicAddress;
use ledger::{
    error::{EffectsCheckError, MalformedTransaction, SequencingCheckError},
    semantics::{TransactionContext, TransactionResult},
    structure::{
        ContractAction, ContractCall, Intent, LedgerState, Signature, StandardTransaction,
        Transaction,
    },
    verify::WellFormedStrictness,
};
use onchain_runtime::{
    context::{BlockContext, CallContext, Effects, QueryContext},
    ops::Op,
    state::ContractState,
};
use rand::rngs::OsRng;
use transient_crypto::commitment::PedersenRandomness;

#[cfg(test)]
mod tests;

#[derive(Debug)]
pub enum Verdict {
    Accepted,
    Refused(Box<MalformedTransaction<Db>>),
}

fn strictness() -> WellFormedStrictness {
    let mut checks = WellFormedStrictness::default();
    checks.enforce_balancing = false;
    checks.verify_contract_proofs = false;
    checks
}

fn judge(
    actions: &[ContractCall<(), Db>],
    state: &LedgerState<Db>,
    block: BlockContext,
    expected: &[&QueryContext<Db>],
) -> Result<Verdict> {
    let time = block.tblock;
    let ttl = Timestamp::from_secs(
        time.to_secs()
            .checked_add(1)
            .context("invalid replay clock")?,
    );
    let intent = Intent::<Signature, (), PedersenRandomness, Db> {
        actions: actions.iter().cloned().map(ContractAction::from).collect(),
        ttl,
        guaranteed_unshielded_offer: None,
        fallible_unshielded_offer: None,
        dust_actions: None,
        binding_commitment: rand::random(),
    };
    let tx = Transaction::Standard(StandardTransaction {
        network_id: state.network_id.clone(),
        binding_randomness: intent.binding_commitment,
        intents: [(1, intent)].into_iter().collect(),
        guaranteed_coins: None,
        fallible_coins: Default::default(),
    });
    match tx.well_formed(state, strictness(), time) {
        Ok(verified) => {
            tx.fees(&state.parameters, true)?;
            if let [first, second] = actions {
                ensure!(
                    first.communication_commitment != second.communication_commitment,
                    "native intent requires unique communication commitments"
                );
            }
            let context = TransactionContext {
                ref_state: state.clone(),
                block_context: block,
                whitelist: None,
            };
            let (after, result) = state.apply(&verified, &context);
            ensure!(
                matches!(result, TransactionResult::Success(_)),
                "ledger replay failed: {result:?}"
            );
            ensure!(actions.len() == expected.len(), "missing replay prediction");
            for (action, prepared) in actions.iter().zip(expected) {
                let applied = after
                    .contract
                    .get(&action.address)
                    .context("missing applied contract")?;
                ensure!(
                    action.address == prepared.address
                        && applied.data == prepared.state
                        && applied.balance == prepared.call_context.balance,
                    "ledger state differs from preparation"
                );
            }
            Ok(Verdict::Accepted)
        }
        Err(
            error @ (MalformedTransaction::EffectsCheckFailure(
                EffectsCheckError::RealCallsSubsetCheckFailure(_)
                | EffectsCheckError::ClaimedCallsUniquenessFailure(_),
            )
            | MalformedTransaction::SequencingCheckFailure(
                SequencingCheckError::CallSequencingViolation { .. },
            )),
        ) => Ok(Verdict::Refused(Box::new(error))),
        Err(error) => Err(error.into()),
    }
}

fn block(context: &CallContext<Db>) -> BlockContext {
    BlockContext {
        tblock: context.tblock,
        tblock_err: context.tblock_err,
        parent_block_hash: context.parent_block_hash,
        last_block_time: context.last_block_time,
    }
}

fn install(state: &mut LedgerState<Db>, context: &QueryContext<Db>) {
    let contract = ContractState {
        data: context.state.clone(),
        balance: context.call_context.balance.clone(),
        ..Default::default()
    };
    state.contract = state.contract.insert(context.address, contract);
}

fn check_shielded(actions: &[crate::ShieldedAction]) -> Result<()> {
    ensure!(actions.is_empty(), "shielded actions in replay");
    Ok(())
}

fn check_action(
    action: &ContractCall<(), Db>,
    root: coin_structure::contract::ContractAddress,
) -> Result<()> {
    let effects = check_effects(action)?;
    ensure!(
        effects.claimed_contract_calls.is_empty() == (action.address != root),
        "expected an active parent and a leaf"
    );
    Ok(())
}

fn check_effects(action: &ContractCall<(), Db>) -> Result<&Effects<Db>> {
    let transcript = match (&action.guaranteed_transcript, &action.fallible_transcript) {
        (Some(whole), None) | (None, Some(whole)) => whole,
        (Some(_), Some(_)) => bail!("one call in two transaction parts"),
        (None, None) => bail!("missing transcript"),
    };
    let mut effects = transcript.effects.clone();
    effects.claimed_contract_calls = Default::default();
    ensure!(effects == Effects::default(), "asset effects in replay");
    Ok(&transcript.effects)
}

/// Checks pair cost and applied states at initial parameters with supplied balances and block, without proofs, keys, payment or inclusion.
pub fn replay_pair(
    first: CheckedNativeCall<'_>,
    second: Option<CheckedNativeCall<'_>>,
) -> Result<Verdict> {
    let shared = block(&first.initial_context.call_context);
    let mut calls = [Some(first), second];
    let mut roots = calls
        .iter()
        .flatten()
        .filter(|call| call.initial_context.call_context.caller.is_none());
    let root = roots
        .next()
        .context("missing replay root")?
        .initial_context
        .address;
    ensure!(roots.next().is_none(), "multiple replay roots");
    let mut state = LedgerState::<Db>::new("offline");

    let offers = calls
        .iter_mut()
        .flatten()
        .map(|call| {
            let context = &call.initial_context;
            if context.call_context.caller.is_none() {
                call.communication_commitment_rand = nonzero_random(&mut OsRng)?;
            } else {
                ensure!(
                    context.address != root
                        && context.call_context.caller == Some(PublicAddress::Contract(root)),
                    "invalid replay caller"
                );
            }
            ensure!(
                context.call_context.tblock == shared.tblock
                    && context.call_context.tblock_err == shared.tblock_err
                    && context.call_context.parent_block_hash == shared.parent_block_hash
                    && context.call_context.last_block_time == shared.last_block_time,
                "different replay clocks"
            );
            check_shielded(call.execution.shielded_actions())?;
            install(&mut state, context);
            ensure!(
                !call
                    .execution
                    .program
                    .iter()
                    .any(|op| matches!(op, Op::Ckpt)),
                "checkpoint in replay"
            );
            call.composition_offer(&state.parameters)
        })
        .collect::<Result<Vec<_>>>()?;
    let actions = ordered_calls(&offers, &state.parameters)?;
    for action in &actions {
        check_action(action, root)?;
    }
    let expected = calls
        .iter()
        .flatten()
        .map(|call| &call.execution.after)
        .collect::<Vec<_>>();
    judge(&actions, &state, shared, &expected)
}

pub fn result_fields(execution: &crate::Execution) -> Result<Vec<transient_crypto::curve::Fr>> {
    let mut fields = Vec::new();
    for (_, value) in execution.returns() {
        fields.extend(crate::value::encoding::call_fields(value)?);
    }
    Ok(fields)
}

pub fn root_opening() -> Result<transient_crypto::curve::Fr> {
    nonzero_random(&mut OsRng)
}

pub struct ChangedCall {
    pub before: QueryContext<Db>,
    pub after: QueryContext<Db>,
    pub program: crate::Program,
    pub commitment: transient_crypto::curve::Fr,
    pub entry: onchain_runtime::state::EntryPointBuf,
}

pub fn replay_changed(calls: &[&ChangedCall]) -> Result<Verdict> {
    let (first, rest) = calls.split_first().context("no changed call")?;
    let root = first.before.address;
    let shared = block(&first.before.call_context);
    ensure!(
        first.before.call_context.caller.is_none()
            && rest.iter().all(|call| {
                call.before.address != root
                    && call.before.call_context.caller == Some(PublicAddress::Contract(root))
                    && call.before.call_context.tblock == shared.tblock
            }),
        "changed pair context"
    );
    let mut state = LedgerState::<Db>::new("offline");
    let mut offers = Vec::new();
    for call in calls {
        ensure!(
            !call.program.iter().any(|op| matches!(op, Op::Ckpt)),
            "checkpoint in changed pair"
        );
        install(&mut state, &call.before);
        offers.push(super::CompositionOffer {
            pre_transcript: super::PreTranscript {
                context: call.before.clone(),
                program: call.program.clone(),
                comm_comm: Some(call.commitment),
            },
            entry_point: call.entry.clone(),
            activity: vec![],
        });
    }
    let actions = ordered_calls(&offers, &state.parameters)?;
    for action in &actions {
        if rest.is_empty() {
            check_effects(action)?;
        } else {
            check_action(action, root)?;
        }
    }
    let expected: Vec<_> = calls.iter().map(|call| &call.after).collect();
    judge(&actions, &state, shared, &expected)
}
