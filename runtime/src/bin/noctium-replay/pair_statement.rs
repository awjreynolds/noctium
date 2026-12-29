use super::*;
use noctium_runtime::assembly::replay::ChangedCall;
use onchain_runtime::state::EntryPointBuf;

pub(crate) enum ResultOfChange {
    Circuit,
    Ledger,
    Untried,
    Ready(ChangedCall),
}

pub(crate) fn change(
    op: &Operation,
    honest: &Execution,
    original: &Fields,
    inputs: &Fields,
    before: QueryContext<Db>,
    opening: Fr,
) -> Result<ResultOfChange> {
    let subject = Subject::new(&op.plan, &op.circuit)?;
    let mut assignment = subject.assignment(&op.circuit, honest)?;
    ensure!(inputs.keys().eq(original.keys()), "pair input names");
    for (name, value) in inputs {
        if value == &original[name] {
            continue;
        }
        let fields = input_fields(&op.plan, name, value)?;
        let mut rest = fields.as_slice();
        let mut varied = false;
        for slot in subject.owned(name) {
            ensure!(rest.len() >= slot.width, "pair input width");
            let (own, next) = rest.split_at(slot.width);
            varied |= assignment.values(slot) != own;
            assignment = assignment.with_values(slot, own);
            rest = next;
        }
        ensure!(rest.is_empty() && varied, "pair input not varied");
    }
    let mut seed = honest.preimage.clone();
    seed.communications_commitment = Some((Fr::from(0u64), opening));
    let Some(adapted) = subject.with_ledger_reads(&op.circuit, &assignment, &seed, &before)? else {
        return Ok(ResultOfChange::Untried);
    };
    Ok(match subject.attempt(&adapted, &seed, &before)? {
        Outcome::CircuitRefuses => ResultOfChange::Circuit,
        Outcome::LedgerRefuses => ResultOfChange::Ledger,
        Outcome::LedgerUnsupported => ResultOfChange::Untried,
        Outcome::Accepted(statement, after) => ResultOfChange::Ready(ChangedCall {
            program: statement::program(&statement.fields)
                .map_err(|_| anyhow::anyhow!("pair program"))?,
            commitment: statement.commitment,
            entry: EntryPointBuf(seed.key_location.0.as_bytes().to_vec()),
            before,
            after: *after,
        }),
    })
}

pub(crate) fn public_fields(circuit: &CheckedCircuit, execution: &Execution) -> Result<usize> {
    let seed = &execution.preimage;
    let length = seed.public_transcript_inputs.len();
    for index in 0..=length {
        let mut changed = seed.clone();
        if index == length {
            let (commitment, opening) =
                seed.communications_commitment.context("pair commitment")?;
            changed.communications_commitment = Some((commitment + 1.into(), opening));
        } else {
            changed.public_transcript_inputs[index] =
                seed.public_transcript_inputs[index] + 1.into();
        }
        let error = changed
            .check(circuit.as_ir())
            .err()
            .context("changed pair public statement accepted")?;
        let text = error.to_string();
        ensure!(
            if index == length {
                text == "Communications commitment mismatch"
            } else {
                computed_field(&text)?.is_some_and(|(i, _)| i == index)
            },
            "unexpected changed statement error"
        );
    }
    Ok(length + 1)
}
