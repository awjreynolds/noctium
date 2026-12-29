use super::*;
use noctium_runtime::assembly::replay::ChangedCall;
use onchain_runtime::state::EntryPointBuf;

pub(crate) enum ResultOfChange {
    Circuit,
    Ledger,
    Untried(&'static str),
    Ready(Box<ChangedCall>),
}

pub(crate) struct Change<'a> {
    pub(crate) names: &'a [String],
    pub(crate) inputs: &'a Fields,
    pub(crate) before: &'a Fields,
    pub(crate) duplicate: bool,
    pub(crate) opening: Fr,
    pub(crate) context: QueryContext<Db>,
}

#[derive(Default)]
pub(crate) struct LegCounts {
    pub(crate) circuit: usize,
    pub(crate) ledger: usize,
    pub(crate) agrees: usize,
    pub(crate) untried: usize,
    pub(crate) names: BTreeSet<String>,
}

pub(crate) struct Leg<'a> {
    op: &'a Operation,
    subject: Subject<'a>,
    call: Call,
    before: QueryContext<Db>,
    tally: Tally,
}

impl<'a> Leg<'a> {
    pub(crate) fn new(op: &'a Operation, call: Call, before: QueryContext<Db>) -> Result<Self> {
        Ok(Self {
            subject: Subject::new(&op.plan, &op.circuit)?,
            op,
            call,
            before,
            tally: Tally::default(),
        })
    }

    fn trial(&mut self) -> Result<Trial<'_>> {
        let honest = prepare_replay(
            &self.op.plan,
            &self.call.inputs,
            self.before.clone(),
            offline_parameters(),
            self.call.block_time_seconds.is_some(),
        )?;
        let assignment = self.subject.assignment(&self.op.circuit, &honest)?;
        Ok(Trial {
            subject: &self.subject,
            circuit: &self.op.circuit,
            honest,
            assignment,
            call: &self.call,
            before: self.before.clone(),
            tally: &mut self.tally,
            fresh: true,
            varied: (0..self.subject.slots.len()).collect(),
        })
    }

    pub(crate) fn alone(&mut self) -> Result<()> {
        let mut trial = self.trial()?;
        let original = trial.assignment.clone();
        let outcome = trial
            .subject
            .attempt(&original, &trial.honest.preimage, &trial.before)?;
        let Outcome::Accepted(statement, after) = outcome else {
            bail!("the source call does not pass the changed-value check")
        };
        ensure!(
            trial.unchanged(&statement) && after.state == trial.honest.after.state,
            "the changed-value check does not reproduce the source call"
        );
        trial.encodes_the_source_call()?;
        trial.statement()?;
        trial.reads()?;
        trial.flags_with_values()?;
        trial.ranges()?;
        trial.wires()
    }

    pub(crate) fn change(&mut self, change: &Change<'_>) -> Result<ResultOfChange> {
        let mut trial = self.trial()?;
        let plan = trial.subject.plan;
        let original = &trial.call.inputs;
        ensure!(
            change.inputs.keys().eq(original.keys()),
            "changed input names"
        );
        let mut assignment = trial.assignment.clone();
        for (name, value) in change.inputs {
            if value == &original[name] {
                continue;
            }
            let fields = input_fields(plan, name, value)?;
            let mut rest = fields.as_slice();
            let mut varied = false;
            for slot in trial.subject.owned(name) {
                ensure!(rest.len() >= slot.width, "changed input width");
                let (own, next) = rest.split_at(slot.width);
                varied |= assignment.values(slot) != own;
                assignment = assignment.with_values(slot, own);
                rest = next;
            }
            ensure!(
                rest.is_empty() && varied,
                "the change of '{name}' does not change its wires"
            );
        }
        let mut before = change.context.clone();
        before.state = replay_state(plan, change.before)?;
        let mut seed = trial.honest.preimage.clone();
        seed.communications_commitment = Some((Fr::from(0u64), change.opening));
        let other_caller = before.call_context.caller != trial.before.call_context.caller;
        let adapted = trial
            .subject
            .with_ledger_reads(trial.circuit, &assignment, &seed, &before)?
            .or_else(|| other_caller.then(|| assignment.clone()));
        let Some(adapted) = adapted else {
            return Ok(ResultOfChange::Untried(if change.duplicate {
                DUPLICATE_UNJUDGED
            } else {
                NO_READS
            }));
        };
        let (statement, after) = match trial.subject.attempt(&adapted, &seed, &before)? {
            Outcome::CircuitRefuses => return Ok(ResultOfChange::Circuit),
            Outcome::LedgerRefuses | Outcome::LedgerUnsupported if change.duplicate => {
                return Ok(ResultOfChange::Untried(DUPLICATE_UNJUDGED));
            }
            Outcome::LedgerRefuses => return Ok(ResultOfChange::Ledger),
            Outcome::LedgerUnsupported => return Ok(ResultOfChange::Untried(UNJUDGED)),
            Outcome::Accepted(statement, after) => (statement, after),
        };
        let same_context = before.call_context.caller == trial.before.call_context.caller
            && before.call_context.tblock == trial.before.call_context.tblock
            && before.address == trial.before.address;
        if same_context && change.before == &trial.call.before {
            trial.ranges_after(change.names, &adapted)?;
        }
        Ok(ResultOfChange::Ready(Box::new(ChangedCall {
            program: statement::program(&statement.fields)
                .map_err(|_| anyhow::anyhow!("changed program"))?,
            commitment: statement.commitment,
            entry: EntryPointBuf(seed.key_location.0.as_bytes().to_vec()),
            before,
            after: *after,
        })))
    }

    pub(crate) fn finish(self, side: &str) -> Result<LegCounts> {
        let Tally {
            left,
            faults,
            tried,
            refused,
            ..
        } = self.tally;
        if let Some(fault) = faults.first() {
            bail!("{side}: {fault}");
        }
        let mut counts = LegCounts {
            circuit: refused,
            ..Default::default()
        };
        let mut judged = refused;
        for (reason, values) in left {
            let alone: usize = values.values().map(|kept| kept.alone).sum();
            let joint: usize = values.values().map(|kept| kept.with_others).sum();
            let total = alone + joint / 2;
            match reason {
                LEDGER => counts.ledger += total,
                INACTIVE | NO_EFFECT => counts.agrees += total,
                _ => {
                    counts.untried += total;
                    for name in values.keys() {
                        counts.names.insert(format!("{side}.{name} ({reason})"));
                    }
                }
            }
            if [LEDGER, INACTIVE, NO_EFFECT, UNJUDGED].contains(&reason) {
                judged += total;
            }
        }
        ensure!(judged == tried, "{side}: a changed value has no verdict");
        Ok(counts)
    }
}
