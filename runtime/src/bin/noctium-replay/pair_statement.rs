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
