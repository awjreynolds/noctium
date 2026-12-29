use super::*;
use crate::dishonest::pair_statement::{ResultOfChange, change};
use noctium_runtime::assembly::replay::{ChangedCall, replay_changed};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Variation {
    left: Source,
    right: Source,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Source {
    before: Fields,
    visit: Visit,
    refused: Option<bool>,
}

#[derive(Default, Serialize)]
pub(super) struct Counts {
    pub(super) sampled: usize,
    pub(super) unsampled: usize,
    circuit: usize,
    ledger: usize,
    agrees: usize,
    untried: usize,
    other: BTreeSet<String>,
    skipped: BTreeSet<String>,
}

impl Counts {
    pub(super) fn report(&self) -> Result<()> {
        println!(
            "Changed pairs: {} refused by circuit, {} refused by ledger, {} agree with source, {} not tried",
            self.circuit, self.ledger, self.agrees, self.untried
        );
        println!(
            "{} sampled, {} NOT TRIED beyond four accepted pairs per operation pair",
            self.sampled, self.unsampled
        );
        for name in &self.other {
            println!("valid other pair: {name}");
        }
        for name in &self.skipped {
            println!("NOT TRIED: {name}");
        }
        println!(
            "Not pinned to one value: seconds within the window or absent on an untimed first call, initial parent address, child opening on duplicate or failed child, failed transfer amount or receiver, failed withdrawal amount or opening."
        );
        eprintln!("{}", serde_json::to_string(self)?);
        Ok(())
    }
}

struct Leg<'a> {
    source: &'a Source,
    book: &'a Book,
    honest: &'a Prepared<'a>,
    opening: Fr,
}

impl Leg<'_> {
    fn names(&self, side: &str) -> Result<Vec<String>> {
        let visit = self.book.visit.as_ref().context("missing honest visit")?;
        ensure!(
            visit.operation == self.source.visit.operation,
            "changed pair entry"
        );
        let mut names = Vec::new();
        for (key, value) in &visit.inputs {
            if self.source.visit.inputs.get(key) != Some(value) {
                names.push(format!("{side}.{key}"));
            }
        }
        for (key, value) in &self.book.before {
            if self.source.before.get(key) != Some(value) {
                names.push(format!("{side}.starting {key}"));
            }
        }
        Ok(names)
    }

    fn attempt(&self, ops: &Operations) -> Result<ResultOfChange> {
        let visit = self.book.visit.as_ref().context("missing honest visit")?;
        let op = &ops[&format!("{}.{}", self.book.contract, visit.operation)];
        let mut before = self.honest.context.clone();
        before.state = replay_state(&op.plan, &self.source.before)?;
        change(
            op,
            &self.honest.execution,
            &visit.inputs,
            &self.source.visit.inputs,
            before,
            self.opening,
        )
    }

    fn compare(&self, ops: &Operations, call: &ChangedCall, seconds: Option<u64>) -> Result<()> {
        ensure!(
            self.source.refused == Some(false),
            "changed pair accepted despite source refusal"
        );
        let state = State {
            contract: self.book.contract.clone(),
            address: call.before.address,
            data: call.before.state.clone(),
            wallet: self.book.wallet.clone(),
        };
        let caller = match call.before.call_context.caller {
            Some(PublicAddress::Contract(address)) => Some(address),
            _ => None,
        };
        let Outcome::Ready(source) =
            prepare_visit(ops, self.book, &self.source.visit, &state, caller, seconds)?
        else {
            bail!("changed pair source refusal")
        };
        let offer = source
            .call(self.opening)
            .composition_offer(offline_parameters())?;
        ensure!(
            offer.commitment() == call.commitment
                && source.execution.program == call.program
                && source.execution.after.effects == call.after.effects
                && source.execution.after.state == call.after.state,
            "changed pair source mismatch"
        );
        Ok(())
    }
}

pub(super) fn check(
    row: &Transaction,
    ops: &Operations,
    parent: &Prepared,
    child: &Prepared,
    opening: Fr,
    counts: &mut Counts,
) -> Result<()> {
    let mut coverage = [false; 3];
    let root = noctium_runtime::assembly::replay::root_opening()?;
    for prepared in [parent, child] {
        counts.circuit +=
            crate::dishonest::pair_statement::public_fields(prepared.circuit, &prepared.execution)?;
    }
    for variation in row.changes.as_ref().context("missing pair changes")? {
        let a = Leg {
            source: &variation.left,
            book: &row.left,
            honest: parent,
            opening: root,
        };
        let b = Leg {
            source: &variation.right,
            book: &row.right,
            honest: child,
            opening,
        };
        let left = a.names("parent")?;
        let right = b.names("child")?;
        let index = match (left.is_empty(), right.is_empty()) {
            (false, true) => 0,
            (true, false) => 1,
            (false, false) => 2,
            _ => bail!("unchanged pair"),
        };
        let names = [left, right].concat().join(" and ");
        if a.source.refused.is_none() || b.source.refused.is_none() {
            counts.untried += 1;
            counts
                .skipped
                .insert(format!("{names} (source evaluation unavailable)"));
            continue;
        }
        match (a.attempt(ops)?, b.attempt(ops)?) {
            (ResultOfChange::Untried, _) | (_, ResultOfChange::Untried) => {
                counts.untried += 1;
                counts
                    .skipped
                    .insert(format!("{names} (no readable statement)"));
                continue;
            }
            (ResultOfChange::Circuit, _) | (_, ResultOfChange::Circuit) => counts.circuit += 1,
            (ResultOfChange::Ledger, _) | (_, ResultOfChange::Ledger) => counts.ledger += 1,
            (ResultOfChange::Ready(x), ResultOfChange::Ready(y)) => {
                let calls = [x, y];
                match replay_changed(&calls)? {
                    Verdict::Refused(_) => counts.ledger += 1,
                    Verdict::Accepted => {
                        a.compare(ops, &calls[0], row.seconds)?;
                        b.compare(ops, &calls[1], row.seconds)?;
                        counts.agrees += 1;
                        counts.other.insert(names);
                    }
                }
            }
        }
        coverage[index] = true;
    }
    ensure!(
        coverage == [true; 3],
        "missing parent, child or joint changed pair coverage"
    );
    Ok(())
}
