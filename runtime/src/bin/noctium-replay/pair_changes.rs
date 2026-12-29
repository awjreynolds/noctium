use super::*;
use crate::dishonest::pair_statement::{Change, Leg, ResultOfChange};
use noctium_runtime::assembly::replay::{ChangedCall, replay_changed, root_opening};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Variation {
    left: Option<Rerun>,
    right: Option<Rerun>,
    opening: String,
    address: [u8; 32],
    seconds: Option<u64>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Rerun {
    before: Fields,
    wallet: Fields,
    visit: Visit,
    refused: Option<bool>,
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
struct Tried {
    tried: usize,
    valid: usize,
}

const ARGUMENTS: &str = "child arguments from the changed claim";
const ADDRESS: &str = "child address from the changed claim";
const DIRECT: &str = "child without the parent";
const TIME: &str = "block time";
const CONDITIONS: [(&str, &str); 4] = [
    (
        ARGUMENTS,
        "no change of the parent gave the child other arguments",
    ),
    (
        ADDRESS,
        "no input of the parent moved its claim to another address",
    ),
    (DIRECT, "the source cannot judge it"),
    (TIME, "the test sets no time"),
];

#[derive(Default, Serialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct Changed {
    pairs: usize,
    refused_by_circuit: usize,
    refused_by_ledger: usize,
    agree_with_source: usize,
    without_call: usize,
    not_tried: usize,
    conditions: BTreeMap<&'static str, Tried>,
    same_claim_other_book: BTreeSet<String>,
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
        println!("  {} steps in order: {}", labels.len(), labels.join(", "));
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
                "{name}: accepted calls without changed values"
            );
            if verdicts.accepted == 0 {
                println!("    changed values NOT CHECKED, no accepted call");
                continue;
            }
            println!(
                "    changes to {} accepted: {} refused by a circuit, {} refused by the ledger, {} agree with the source, {} without a call and without a changed book, {} not tried",
                changed.pairs,
                changed.refused_by_circuit,
                changed.refused_by_ledger,
                changed.agree_with_source,
                changed.without_call,
                changed.not_tried
            );
            if verdicts.accepted > changed.pairs {
                println!(
                    "    NOT TRIED: changes to {} more or equal accepted calls",
                    verdicts.accepted - changed.pairs
                );
            }
            let tried = changed.conditions.iter().filter(|(_, row)| row.tried > 0);
            for (condition, Tried { tried, valid }) in tried {
                println!("    {condition}: {tried} tried, {valid} valid");
            }
            for name in &changed.same_claim_other_book {
                println!("    one claim for different values, with another book: {name}");
            }
            for other in &changed.other_valid_pairs {
                println!("    valid with another value: {other}");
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

const NOT_PINNED: &str = "Not compared with one value: seconds inside the allowed time, addresses before the first pair, child opening beside two equal claims, results that a parent claims for a refused child, inputs of a refused call after its first failing rule.";

struct Side<'a> {
    label: &'static str,
    book: &'a Book,
    honest: &'a Prepared<'a>,
    leg: Leg<'a>,
    tried: BTreeSet<String>,
}

struct Attempt<'a> {
    rerun: &'a Rerun,
    names: Vec<String>,
    opening: Fr,
    context: QueryContext<Db>,
    seconds: Option<u64>,
}

impl<'a> Side<'a> {
    fn new(
        label: &'static str,
        ops: &'a Operations,
        book: &'a Book,
        honest: &'a Prepared<'a>,
        seconds: Option<u64>,
    ) -> Result<Self> {
        let source = Source {
            contract: &book.contract,
            visit: book.visit.as_ref().context("missing honest visit")?,
            before: &book.before,
            wallet: &book.wallet,
            context: honest.context.clone(),
            seconds,
        };
        let mut leg = Leg::new(
            &ops[&book.name()],
            source.as_call(false),
            honest.context.clone(),
        )?;
        leg.alone().map_err(|e| anyhow::anyhow!("{label}: {e}"))?;
        Ok(Self {
            label,
            book,
            honest,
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

    fn attempt(&mut self, ops: &Operations, attempt: &Attempt) -> Result<ResultOfChange> {
        let rerun = attempt.rerun;
        let visit = &rerun.visit;
        let refusal = visit.refusal.as_ref();
        let source = self.source(ops, attempt)?;
        let result = self.leg.change(&Change {
            names: &attempt.names,
            inputs: &visit.inputs,
            before: &rerun.before,
            duplicate: refusal.is_some_and(|r| r.kind == Some(PreparationRefusal::DuplicateKey)),
            opening: attempt.opening,
            context: attempt.context.clone(),
        })?;
        match (&result, source) {
            (ResultOfChange::Ready(_), None) => bail!("accepted, but the source refuses it"),
            (ResultOfChange::Ready(call), Some(source)) => {
                let source = source.offered(attempt.opening)?;
                ensure!(
                    source.commitment == call.commitment
                        && source.program == call.program
                        && source.after.effects == call.after.effects
                        && source.after.state == call.after.state,
                    "accepted with a result that the source does not give"
                );
            }
            (ResultOfChange::Circuit, Some(_)) => {
                bail!("the source accepts it, but the circuit refuses it")
            }
            (ResultOfChange::Ledger, Some(_)) => {
                bail!("the source accepts it, but the ledger refuses it")
            }
            _ => (),
        }
        Ok(result)
    }

    fn source<'b>(
        &self,
        ops: &'b Operations,
        attempt: &Attempt,
    ) -> Result<Option<Box<Prepared<'b>>>> {
        let rerun = attempt.rerun;
        let mut context = attempt.context.clone();
        context.state = replay_state(&ops[&self.book.name()].plan, &rerun.before)?;
        let source = Source {
            contract: &self.book.contract,
            visit: &rerun.visit,
            before: &rerun.before,
            wallet: &rerun.wallet,
            context,
            seconds: attempt.seconds,
        };
        if rerun.refused == Some(false) {
            let Outcome::Ready(call) = source.prepare(ops)? else {
                bail!("the source accepts it, but its compiled run refuses it")
            };
            return Ok(Some(call));
        }
        source.unchanged()?;
        if rerun.visit.refusal.is_some() {
            let Outcome::Failed { label, .. } = source.prepare(ops)? else {
                bail!("the source refuses it, but its compiled run accepts it")
            };
            ensure!(label == BEFORE_CIRCUIT, "refused at another place");
        }
        Ok(None)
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

fn credited(call: &ChangedCall) -> bool {
    call.after.state != call.before.state
}

fn judge(calls: &[&ChangedCall], left: &str, names: &str, changed: &mut Changed) -> Result<bool> {
    let claims = |call: &ChangedCall| call.after.effects.claimed_contract_calls.clone();
    if let [parent, _] = calls
        && claims(parent).is_empty()
    {
        let Verdict::Accepted = replay_changed(&calls[..1])? else {
            bail!("the ledger refuses a parent without a claim")
        };
        ensure!(!credited(parent), "credits without a call: {left}");
        changed.without_call += 1;
        return Ok(false);
    }
    let Verdict::Accepted = replay_changed(calls)? else {
        changed.refused_by_ledger += 1;
        return Ok(false);
    };
    changed.agree_with_source += 1;
    changed.other_valid_pairs.insert(names.into());
    Ok(true)
}

type SameClaim = BTreeMap<String, Vec<(Claim, Fields)>>;

fn compare_claims(claims: &mut SameClaim, name: &str, rerun: &Rerun, changed: &mut Changed) {
    let [claim] = rerun.visit.claims.as_slice() else {
        return;
    };
    let seen = claims.entry(name.into()).or_default();
    if seen
        .iter()
        .any(|(other, after)| other.same_call(claim) && after != &rerun.visit.after)
    {
        changed.same_claim_other_book.insert(name.into());
    }
    seen.push((claim.clone(), rerun.visit.after.clone()));
}

struct Trials<'a> {
    row: &'a Transaction,
    sides: [Option<Side<'a>>; 2],
    root: Fr,
    opening: Fr,
    claims: SameClaim,
}

impl<'a> Trials<'a> {
    fn attempt(&self, side: usize, variation: &'a Variation) -> Result<Option<Attempt<'a>>> {
        let rerun = [&variation.left, &variation.right][side];
        let Some(rerun) = rerun else {
            return Ok(None);
        };
        let honest = self.sides[side]
            .as_ref()
            .context("change of an absent call")?;
        let mut names = honest.names(rerun)?;
        let mut context = honest.honest.context.clone();
        let mut opening = self.root;
        if side == 1 && !self.row.alone {
            opening = field(&variation.opening)?;
            ensure!(opening != Fr::from(0u64), "invalid changed opening");
            if opening != self.opening {
                names.push("child opening".into());
            }
            context.address = ContractAddress(HashOutput(variation.address));
            if context.address != honest.honest.context.address {
                names.push("child address".into());
            }
            if variation.left.is_none() {
                context.call_context.caller = None;
                names.push(DIRECT.into());
            }
        }
        if let Some(seconds) = variation.seconds {
            context.call_context.tblock = Timestamp::from_secs(seconds);
        }
        Ok(Some(Attempt {
            rerun,
            names,
            opening,
            context,
            seconds: variation.seconds.or(self.row.seconds),
        }))
    }

    fn run(
        &mut self,
        ops: &Operations,
        variation: &'a Variation,
        changed: &mut Changed,
    ) -> Result<()> {
        let attempts = [self.attempt(0, variation)?, self.attempt(1, variation)?];
        let part = |side: usize| attempts[side].as_ref().map_or(&[][..], |a| &a.names);
        let mut all = [part(0), part(1)].concat();
        if variation.seconds.is_some() && variation.seconds != self.row.seconds {
            all.push(TIME.into());
        }
        ensure!(!all.is_empty(), "unchanged pair");
        let names = all.join(" and ");
        let left = part(0).join(" and ");
        let stored = part(0).iter().any(|name| name.contains(".starting "));
        if let ([name], Some(attempt), false) = (part(0), &attempts[0], stored) {
            compare_claims(&mut self.claims, name, attempt.rerun, changed);
        }
        let mut calls = Vec::new();
        let mut outcome = None;
        for (side, attempt) in self.sides.iter_mut().zip(&attempts) {
            let (Some(side), Some(attempt)) = (side, attempt) else {
                continue;
            };
            let result = if attempt.rerun.refused.is_none() {
                ResultOfChange::Untried("the source cannot judge it")
            } else {
                side.attempt(ops, attempt)
                    .map_err(|error| anyhow::anyhow!("changed {names}: {error}"))?
            };
            match (result, &outcome) {
                (ResultOfChange::Ready(call), _) => calls.push(call),
                (ResultOfChange::Untried(reason), _) => {
                    outcome = Some(ResultOfChange::Untried(reason));
                }
                (other, None | Some(ResultOfChange::Ledger)) => outcome = Some(other),
                _ => (),
            }
        }
        let valid = match outcome {
            Some(ResultOfChange::Untried(reason)) => {
                changed.not_tried += 1;
                changed
                    .not_tried_names
                    .insert(format!("{names} ({reason})"));
                None
            }
            Some(ResultOfChange::Circuit) => {
                changed.refused_by_circuit += 1;
                Some(false)
            }
            Some(_) => {
                changed.refused_by_ledger += 1;
                Some(false)
            }
            None => {
                let calls: Vec<_> = calls.iter().map(Box::as_ref).collect();
                Some(judge(&calls, &left, &names, changed)?)
            }
        };
        let arguments = !left.is_empty() && part(1).iter().any(|name| name.starts_with("child."));
        for (condition, tried) in [
            (ARGUMENTS, arguments),
            (
                ADDRESS,
                !stored && all.iter().any(|name| name == "child address"),
            ),
            (DIRECT, all.iter().any(|name| name == DIRECT)),
            (TIME, all.iter().any(|name| name == TIME)),
        ] {
            if tried {
                let count = changed.conditions.entry(condition).or_default();
                count.tried += usize::from(valid.is_some());
                count.valid += usize::from(valid == Some(true));
            }
        }
        if let ([name], Some(_)) = (all.as_slice(), valid) {
            for side in self.sides.iter_mut().flatten() {
                side.tried.insert(name.clone());
            }
        }
        Ok(())
    }
}

pub(super) fn check<'a>(
    row: &'a Transaction,
    ops: &'a Operations,
    [parent, child]: [Option<&'a Prepared<'a>>; 2],
    changed: &mut Changed,
) -> Result<()> {
    let side = |label, book, honest: Option<&'a Prepared<'a>>| {
        honest
            .map(|honest| Side::new(label, ops, book, honest, row.seconds))
            .transpose()
    };
    let labels = if row.alone {
        ["call", "call"]
    } else {
        ["parent", "child"]
    };
    let mut trials = Trials {
        row,
        sides: [
            side(labels[0], &row.left, parent)?,
            side(labels[1], &row.right, child)?,
        ],
        root: root_opening()?,
        opening: row.opening.as_deref().map_or(Ok(Fr::from(0u64)), field)?,
        claims: SameClaim::new(),
    };
    for variation in row.changes.as_ref().context("missing pair changes")? {
        trials.run(ops, variation, changed)?;
    }
    if !row.alone {
        for (condition, reason) in CONDITIONS {
            if !changed.conditions.contains_key(condition) {
                changed
                    .not_tried_names
                    .insert(format!("{condition} ({reason})"));
            }
        }
    }
    for side in trials.sides.into_iter().flatten() {
        side.finish(changed)?;
    }
    Ok(())
}
