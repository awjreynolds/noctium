use super::{CheckedNativeCall, Db, checked_forest, nonzero_random, ordered_calls};
use anyhow::{Context, Result, ensure};
use base_crypto::time::Timestamp;
use coin_structure::coin::PublicAddress;
use ledger::{
    error::{EffectsCheckError, MalformedTransaction, SequencingCheckError},
    structure::{
        ContractAction, ContractCall, Intent, LedgerState, Signature, StandardTransaction,
        Transaction,
    },
    verify::WellFormedStrictness,
};
use onchain_runtime::{context::Effects, ops::Op};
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
    time: Timestamp,
) -> Result<Verdict> {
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
        Ok(_) => Ok(Verdict::Accepted),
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

#[doc = "Checks ordered call structure on the offline ledger without checking proofs, installed keys, fees or inclusion."]
pub fn replay_pair(
    first: CheckedNativeCall<'_>,
    second: Option<CheckedNativeCall<'_>>,
) -> Result<Verdict> {
    let time = first.initial_context.call_context.tblock;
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
    let state = LedgerState::<Db>::new("offline");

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
                call.initial_context.call_context.tblock == time,
                "different replay clocks"
            );
            ensure!(
                call.execution.shielded_actions().is_empty(),
                "shielded actions in replay"
            );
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
        ensure!(action.fallible_transcript.is_none(), "fallible replay");
        let transcript = action
            .guaranteed_transcript
            .as_ref()
            .context("missing guaranteed transcript")?;
        ensure!(
            transcript.effects.claimed_contract_calls.is_empty() == (action.address != root),
            "expected an active parent and a leaf"
        );
        let mut effects = transcript.effects.clone();
        effects.claimed_contract_calls = Default::default();
        ensure!(effects == Effects::default(), "asset effects in replay");
    }
    let verdict = judge(&actions, &state, time)?;
    if matches!(verdict, Verdict::Accepted) {
        let forest = checked_forest(&offers, actions, &state.parameters)?;
        ensure!(
            forest.parents == [None, Some(0)],
            "expected one active claim and one leaf"
        );
    }
    Ok(verdict)
}
