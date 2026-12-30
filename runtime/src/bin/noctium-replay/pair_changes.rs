use super::*;
use crate::dishonest::{Change, Tally};
use onchain_runtime::{
    error::TranscriptRejected,
    vm_error::OnchainProgramError::{ExpectedCell, ReadMismatch},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Variation {
    left: Option<Change>,
    right: Option<Change>,
    opening: String,
    address: [u8; 32],
    seconds: Option<u64>,
    direct: bool,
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
    refused_by_ledger: usize,
    valid: usize,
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
    #[serde(skip_serializing_if = "Option::is_none")]
    changed: Option<Changed>,
}

#[derive(Default, Serialize)]
pub(super) struct Counts {
    operations: BTreeMap<String, PairTally>,
    legs: BTreeMap<String, Tally>,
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

    pub(super) fn sample(&mut self, made: &[Option<Made>; 2]) -> Result<()> {
        for Made {
            name,
            call,
            operation,
            ..
        } in made.iter().flatten()
        {
            let changes = call.changes.as_ref().context("missing changed values")?;
            let tally = self.legs.entry(name.clone()).or_default();
            dishonest::check(call, changes, &operation.plan, &operation.circuit, tally)
                .map_err(|error| anyhow::anyhow!("{name}: changed values: {error}"))?;
        }
        Ok(())
    }

    pub(super) fn changed(&mut self, name: &str) -> &mut Changed {
        let tally = self.operations.entry(name.into()).or_default();
        let changed = tally.changed.get_or_insert_default();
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
            let pair = name.contains(" + ");
            ensure!(
                verdicts.accepted == 0 || !pair || changed.is_some(),
                "{name}: accepted pairs without changed values"
            );
            match changed {
                Some(changed) => changed.print(verdicts.accepted),
                None if pair => println!("    changed pairs NOT CHECKED, no accepted pair"),
                None => (),
            }
        }
        dishonest::report(self.legs.keys(), &self.legs)?;
        println!("  {NOT_PINNED}");
        println!("  No proof, key, fee or node.");
        eprintln!("{}", serde_json::to_string(self)?);
        Ok(())
    }
}

const NOT_PINNED: &str = "Not compared with one value: seconds inside the allowed time, addresses before the first pair, child opening beside two equal claims, results that a parent claims for a refused child, inputs of a refused call after its first failing rule, words of a refusal before the circuit.";

impl Changed {
    fn print(&self, accepted: usize) {
        println!(
            "    changes to {} accepted pairs: {} refused by the ledger, {} valid, {} without a call and without a changed book, {} not tried",
            self.pairs, self.refused_by_ledger, self.valid, self.without_call, self.not_tried
        );
        if accepted > self.pairs {
            println!(
                "    NOT TRIED: changes to {} more or equal accepted pairs",
                accepted - self.pairs
            );
        }
        for (condition, Tried { tried, valid }) in &self.conditions {
            println!("    {condition}: {tried} tried, {valid} valid");
        }
        for name in &self.same_claim_other_book {
            println!("    one claim for different values, with another book: {name}");
        }
        for other in &self.other_valid_pairs {
            println!("    valid with another value: {other}");
        }
        for skipped in &self.not_tried_names {
            println!("    NOT TRIED: {skipped}");
        }
    }

    fn judge(&mut self, calls: &[&ChangedCall], left: &str, names: &str) -> Result<bool> {
        if let [parent, _] = calls
            && parent.after.effects.claimed_contract_calls.is_empty()
        {
            let Verdict::Accepted = replay_changed(&calls[..1])? else {
                bail!("the ledger refuses a parent without a claim")
            };
            ensure!(
                parent.after.state == parent.before.state,
                "credits without a call: {left}"
            );
            self.without_call += 1;
            return Ok(false);
        }
        let Verdict::Accepted = replay_changed(calls)? else {
            self.refused_by_ledger += 1;
            return Ok(false);
        };
        self.valid += 1;
        self.other_valid_pairs.insert(names.into());
        Ok(true)
    }
}

enum Leg {
    Made(Box<ChangedCall>),
    Refused,
    Unjudged,
}

struct Trials<'a> {
    made: [&'a Made<'a>; 2],
    openings: [Fr; 2],
    claims: BTreeMap<String, Vec<ChangedCall>>,
}

impl Trials<'_> {
    fn leg(&self, side: usize, variation: &Variation, opening: Fr) -> Result<Leg> {
        let made = self.made[side];
        let change = [&variation.left, &variation.right][side];
        let Some(change) = change else {
            return Ok(Leg::Made(Box::new(made.offered(opening)?)));
        };
        let mut call = change.source_call(made.call);
        call.block_time_seconds = variation.seconds.or(call.block_time_seconds);
        if side == 1 {
            call.scope.address = variation.address;
            if variation.direct {
                call.scope.caller = None;
            }
        }
        let Operation {
            plan,
            circuit: compiled,
            ..
        } = made.operation;
        match change.refused {
            None => return Ok(Leg::Unjudged),
            Some(false) => (),
            Some(true) => {
                let before = replay_state(plan, &call.before)?;
                if let Ok(run) = call.execution(plan, &call.inputs, &before) {
                    ensure!(
                        circuit::refuses(compiled, &run.preimage, true)?,
                        "the circuit accepts it, but the source refuses it"
                    );
                }
                let same_values = change.describe(made.call).is_empty();
                if same_values {
                    let context = call.context(replay_state(plan, &call.before)?);
                    let cost = &offline_parameters().cost_model.runtime_cost_model;
                    let Err(refusal) = context.query(&made.execution.program, None, cost) else {
                        bail!("the source refuses it, but the ledger accepts it")
                    };
                    let other_read = "ledger refuses it for another reason than a read";
                    let TranscriptRejected::Execution(ReadMismatch { .. } | ExpectedCell(_)) =
                        refusal
                    else {
                        bail!(other_read)
                    };
                }
                return Ok(Leg::Refused);
            }
        }
        let execution = replay(&call, plan, compiled)?
            .context("the source accepts it, but the circuit refuses it")?;
        let call = offer(&call, made.operation, &execution, opening)?;
        Ok(Leg::Made(Box::new(call)))
    }

    fn compare_claims(&mut self, name: &str, call: ChangedCall, changed: &mut Changed) {
        let seen = self.claims.entry(name.into()).or_default();
        let effects = |call: &ChangedCall| call.after.effects.claimed_contract_calls.clone();
        if !effects(&call).is_empty()
            && seen.iter().any(|other| {
                effects(other) == effects(&call) && other.after.state != call.after.state
            })
        {
            changed.same_claim_other_book.insert(name.into());
        }
        seen.push(call);
    }

    fn run(&mut self, variation: &Variation, changed: &mut Changed) -> Result<()> {
        let opening = field(&variation.opening)?;
        ensure!(opening != Fr::from(0u64), "invalid changed opening");
        let describe = |side: usize, label: &str| -> Vec<String> {
            let change = [&variation.left, &variation.right][side];
            let names = change.as_ref().map(|c| c.describe(self.made[side].call));
            let names = names.unwrap_or_default().into_iter();
            names.map(|name| format!("{label}.{name}")).collect()
        };
        let left = describe(0, "parent");
        let right = describe(1, "child");
        let moved = variation.address != self.made[1].call.scope.address;
        let stored = left.iter().any(|name| name.starts_with("parent.starting "));
        let mut all = [left.as_slice(), right.as_slice()].concat();
        for (name, present) in [
            ("child opening", opening != self.openings[1]),
            ("child address", moved),
            (DIRECT, variation.direct),
            (TIME, variation.seconds.is_some()),
        ] {
            if present {
                all.push(name.into());
            }
        }
        ensure!(!all.is_empty(), "unchanged pair");
        let names = all.join(" and ");
        let fault = |error| anyhow::anyhow!("changed {names}: {error}");
        let mut legs = Vec::new();
        if !variation.direct {
            legs.push(self.leg(0, variation, self.openings[0]).map_err(fault)?);
        }
        legs.push(self.leg(1, variation, opening).map_err(fault)?);
        let mut calls = Vec::new();
        let mut unjudged = false;
        for leg in &legs {
            match leg {
                Leg::Made(call) => calls.push(call.as_ref()),
                Leg::Unjudged => unjudged = true,
                Leg::Refused => (),
            }
        }
        let verdict = if unjudged {
            changed.not_tried += 1;
            changed
                .not_tried_names
                .insert(format!("{names} (the source cannot judge it)"));
            None
        } else if calls.len() < legs.len() {
            Some(false)
        } else {
            Some(changed.judge(&calls, &left.join(" and "), &names)?)
        };
        if let ([name], false, Some(Leg::Made(call))) =
            (left.as_slice(), stored, legs.into_iter().next())
        {
            self.compare_claims(name, *call, changed);
        }
        for (condition, met) in [
            (ARGUMENTS, !left.is_empty() && !right.is_empty()),
            (ADDRESS, moved && !stored),
            (DIRECT, variation.direct),
            (TIME, variation.seconds.is_some()),
        ] {
            if let (true, Some(valid)) = (met, verdict) {
                let count = changed.conditions.entry(condition).or_default();
                count.tried += 1;
                count.valid += usize::from(valid);
            }
        }
        Ok(())
    }
}

pub(super) fn check(
    variations: &[Variation],
    made: &[Option<Made>; 2],
    opening: Fr,
    changed: &mut Changed,
) -> Result<()> {
    let [Some(parent), Some(child)] = made else {
        bail!("changes without a pair")
    };
    let mut trials = Trials {
        made: [parent, child],
        openings: [root_opening()?, opening],
        claims: BTreeMap::new(),
    };
    for variation in variations {
        trials.run(variation, changed)?;
    }
    for (condition, reason) in CONDITIONS {
        if !changed.conditions.contains_key(condition) {
            changed
                .not_tried_names
                .insert(format!("{condition} ({reason})"));
        }
    }
    Ok(())
}
