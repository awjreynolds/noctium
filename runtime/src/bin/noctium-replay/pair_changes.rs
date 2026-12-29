use super::*;
use crate::dishonest::pair_statement::{Change, Leg, ResultOfChange};
use noctium_runtime::assembly::replay::{ChangedCall, replay_changed, root_opening};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Variation {
    left: Rerun,
    right: Rerun,
    opening: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Rerun {
    before: Fields,
    wallet: Fields,
    visit: Visit,
    refused: Option<bool>,
    duplicate: bool,
}

#[derive(Default, Serialize)]
#[serde(rename_all = "camelCase")]
struct Verdicts {
    accepted: usize,
    refused_by_circuit: usize,
    refused_before_circuit: usize,
    refused_by_ledger: usize,
}

#[derive(Default, Serialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct Changed {
    pairs: usize,
    refused_by_circuit: usize,
    refused_by_ledger: usize,
    agree_with_source: usize,
    not_tried: usize,
    other_valid_pairs: BTreeSet<String>,
    not_tried_names: BTreeSet<String>,
}

#[derive(Default, Serialize)]
struct PairTally {
    #[serde(flatten)]
    verdicts: Verdicts,
    changed: Changed,
}

#[derive(Default, Serialize)]
pub(super) struct Counts {
    operations: BTreeMap<String, PairTally>,
}

impl Counts {
    pub(super) fn verdict(&mut self, name: &str, label: &str) -> Result<()> {
        let verdicts = &mut self.operations.entry(name.into()).or_default().verdicts;
        *match label {
            "accepted" => &mut verdicts.accepted,
            BY_CIRCUIT => &mut verdicts.refused_by_circuit,
            BEFORE_CIRCUIT => &mut verdicts.refused_before_circuit,
            SUBSET | UNIQUE => &mut verdicts.refused_by_ledger,
            _ => bail!("unknown pair verdict"),
        } += 1;
        Ok(())
    }

    pub(super) fn sampled(&mut self, name: &str) -> &mut Changed {
        let changed = &mut self.operations.entry(name.into()).or_default().changed;
        changed.pairs += 1;
        changed
    }

    pub(super) fn report(&self, labels: &[&str]) -> Result<()> {
        println!("  {} pairs in order: {}", labels.len(), labels.join(", "));
        for (name, PairTally { verdicts, changed }) in &self.operations {
            println!(
                "  {name}: {} accepted, {} refused by a circuit, {} refused before a circuit, {} refused by the ledger",
                verdicts.accepted,
                verdicts.refused_by_circuit,
                verdicts.refused_before_circuit,
                verdicts.refused_by_ledger
            );
            ensure!(
                verdicts.accepted == 0 || changed.pairs > 0,
                "{name}: accepted pairs without changed values"
            );
            if verdicts.accepted == 0 {
                println!("    changed values NOT CHECKED, no accepted pair");
                continue;
            }
            println!(
                "    changes to {} accepted pairs: {} refused by a circuit, {} refused by the ledger, {} agree with the source, {} not tried",
                changed.pairs,
                changed.refused_by_circuit,
                changed.refused_by_ledger,
                changed.agree_with_source,
                changed.not_tried
            );
            if verdicts.accepted > changed.pairs {
                println!(
                    "    NOT TRIED: changes to {} more or equal accepted pairs",
                    verdicts.accepted - changed.pairs
                );
            }
            for other in &changed.other_valid_pairs {
                println!("    another valid pair: {other}");
            }
            for skipped in &changed.not_tried_names {
                println!("    NOT TRIED: {skipped}");
            }
        }
        println!("  {NOT_PINNED}");
        println!("  No proof, key, fee or node. This is a sample.");
        eprintln!("{}", serde_json::to_string(self)?);
        Ok(())
    }
}

const NOT_PINNED: &str = "Not compared with one value: seconds inside the allowed time, parent address before the first pair, child opening beside two equal claims, results that a parent claims for a refused child, inputs of a refused call after its first failing rule.";

struct Side<'a> {
    label: &'static str,
    book: &'a Book,
    leg: Leg<'a>,
    tried: BTreeSet<String>,
}

impl<'a> Side<'a> {
    fn new(
        label: &'static str,
        ops: &'a Operations,
        book: &'a Book,
        prepared: &Prepared<'_>,
        seconds: Option<u64>,
    ) -> Result<Self> {
        let source = Source {
            contract: &book.contract,
            visit: book.visit.as_ref().context("missing honest visit")?,
            before: &book.before,
            wallet: &book.wallet,
            context: prepared.context.clone(),
            seconds,
        };
        let mut leg = Leg::new(
            &ops[&book.name()],
            source.as_call(false),
            prepared.context.clone(),
        )?;
        leg.alone().map_err(|e| anyhow::anyhow!("{label}: {e}"))?;
        Ok(Self {
            label,
            book,
            leg,
            tried: BTreeSet::new(),
        })
    }

    fn names(&self, rerun: &Rerun) -> Result<Vec<String>> {
        let visit = self.book.visit.as_ref().context("missing honest visit")?;
        ensure!(
            visit.operation == rerun.visit.operation,
            "changed pair entry"
        );
        let mut names = Vec::new();
        for (key, value) in &visit.inputs {
            if rerun.visit.inputs.get(key) != Some(value) {
                names.push(format!("{}.{key}", self.label));
            }
        }
        for (key, value) in &self.book.before {
            if rerun.before.get(key) != Some(value) {
                names.push(format!("{}.starting {key}", self.label));
            }
        }
        Ok(names)
    }

    fn attempt(
        &mut self,
        ops: &Operations,
        rerun: &Rerun,
        names: &[String],
        opening: Fr,
        seconds: Option<u64>,
    ) -> Result<ResultOfChange> {
        let result = self.leg.change(&Change {
            names,
            inputs: &rerun.visit.inputs,
            before: &rerun.before,
            duplicate: rerun.duplicate,
            opening,
        })?;
        if let ResultOfChange::Ready(call) = &result {
            self.compare(ops, rerun, call, opening, seconds)?;
        }
        Ok(result)
    }

    fn compare(
        &self,
        ops: &Operations,
        rerun: &Rerun,
        call: &ChangedCall,
        opening: Fr,
        seconds: Option<u64>,
    ) -> Result<()> {
        ensure!(
            rerun.refused == Some(false),
            "accepted, but the source refuses it"
        );
        let source = Source {
            contract: &self.book.contract,
            visit: &rerun.visit,
            before: &rerun.before,
            wallet: &rerun.wallet,
            context: call.before.clone(),
            seconds,
        };
        let Outcome::Ready(source) = source.prepare(ops)? else {
            bail!("accepted, but its new source run refuses it")
        };
        let offer = source
            .call(opening)
            .composition_offer(offline_parameters())?;
        ensure!(
            offer.commitment() == call.commitment
                && source.execution.program == call.program
                && source.execution.after.effects == call.after.effects
                && source.execution.after.state == call.after.state,
            "accepted with a result that the source does not give"
        );
        Ok(())
    }

    fn finish(self, changed: &mut Changed) -> Result<()> {
        let visit = self.book.visit.as_ref().context("missing honest visit")?;
        for name in visit.inputs.keys() {
            let name = format!("{}.{name}", self.label);
            if !self.tried.contains(&name) {
                changed
                    .not_tried_names
                    .insert(format!("{name} (no verdict for a change of it alone)"));
            }
        }
        let expected = !visit.inputs.is_empty();
        ensure!(
            !expected || !self.tried.is_empty(),
            "no changed value of the {} was judged",
            self.label
        );
        let counts = self.leg.finish(self.label)?;
        changed.refused_by_circuit += counts.circuit;
        changed.refused_by_ledger += counts.ledger;
        changed.agree_with_source += counts.agrees;
        changed.not_tried += counts.untried;
        changed.not_tried_names.extend(counts.names);
        Ok(())
    }
}

fn judge(calls: [ChangedCall; 2], names: &str, changed: &mut Changed) -> Result<bool> {
    if calls[0].after.effects.claimed_contract_calls.is_empty() {
        changed.not_tried += 1;
        changed.not_tried_names.insert(format!(
            "{names} (the parent then makes NO CLAIM, check that it gives nothing)"
        ));
        return Ok(false);
    }
    match replay_changed(&calls)? {
        Verdict::Refused(_) => changed.refused_by_ledger += 1,
        Verdict::Accepted => {
            changed.agree_with_source += 1;
            changed.other_valid_pairs.insert(names.into());
        }
    }
    Ok(true)
}

pub(super) fn check(
    row: &Transaction,
    ops: &Operations,
    [parent, child]: [&Prepared; 2],
    opening: Fr,
    changed: &mut Changed,
) -> Result<()> {
    let root = root_opening()?;
    let mut a = Side::new("parent", ops, &row.left, parent, row.seconds)?;
    let mut b = Side::new("child", ops, &row.right, child, row.seconds)?;
    let mut joint = false;
    for variation in row.changes.as_ref().context("missing pair changes")? {
        let other = field(&variation.opening)?;
        ensure!(other != Fr::from(0u64), "invalid changed opening");
        let (left, mut right) = (a.names(&variation.left)?, b.names(&variation.right)?);
        if other != opening {
            right.push("child opening".into());
        }
        ensure!(!left.is_empty() || !right.is_empty(), "unchanged pair");
        let all = [left.as_slice(), right.as_slice()].concat();
        let names = all.join(" and ");
        let fault = |error| anyhow::anyhow!("changed {names}: {error}");
        if variation.left.refused.is_none() || variation.right.refused.is_none() {
            changed.not_tried += 1;
            changed
                .not_tried_names
                .insert(format!("{names} (the source cannot judge it)"));
            continue;
        }
        let first = a
            .attempt(ops, &variation.left, &left, root, row.seconds)
            .map_err(fault)?;
        let second = b
            .attempt(ops, &variation.right, &right, other, row.seconds)
            .map_err(fault)?;
        let judged = match (first, second) {
            (ResultOfChange::Untried(reason), _) | (_, ResultOfChange::Untried(reason)) => {
                changed.not_tried += 1;
                changed
                    .not_tried_names
                    .insert(format!("{names} ({reason})"));
                false
            }
            (ResultOfChange::Circuit, _) | (_, ResultOfChange::Circuit) => {
                changed.refused_by_circuit += 1;
                true
            }
            (ResultOfChange::Ledger, _) | (_, ResultOfChange::Ledger) => {
                changed.refused_by_ledger += 1;
                true
            }
            (ResultOfChange::Ready(x), ResultOfChange::Ready(y)) => {
                judge([*x, *y], &names, changed).map_err(fault)?
            }
        };
        if judged {
            joint |= !left.is_empty() && !right.is_empty();
            if let [name] = all.as_slice() {
                a.tried.insert(name.clone());
                b.tried.insert(name.clone());
            }
        }
    }
    if !joint {
        changed.not_tried_names.insert(
            "both calls together (no input of the child has the value of a parent input)".into(),
        );
    }
    a.finish(changed)?;
    b.finish(changed)
}
