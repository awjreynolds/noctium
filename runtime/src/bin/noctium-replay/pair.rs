use super::*;
#[path = "pair_changes.rs"]
mod changes;
#[path = "pair_claims.rs"]
mod claims;
use changes::{Counts, Variation};
use claims::{Child, Claim};
use coin_structure::contract::ContractAddress;
use ledger::error::{EffectsCheckError, MalformedTransaction};
use noctium_runtime::{
    Db, Execution,
    assembly::{
        CheckedNativeCall,
        replay::{ChangedCall, Verdict, replay_changed, replay_pair, result_fields, root_opening},
    },
    input_fields,
};
use num_bigint::BigUint;
use onchain_runtime::state::{ChargedState, EntryPointBuf};
use transient_crypto::curve::Fr;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Step {
    pair: bool,
    start: bool,
    expected: String,
    opening: Option<String>,
    #[serde(default)]
    alone: bool,
    addresses: [[u8; 32]; 2],
    claims: Vec<Claim>,
    books: [Option<[Fields; 2]>; 2],
    left: Option<Call>,
    right: Option<Call>,
    changes: Option<Vec<Variation>>,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Row {
    Step(Box<Step>),
    Deployment(deployment::Deployment),
}

fn field(text: &str) -> Result<Fr> {
    ensure!(text.len() <= 78, "oversized field");
    let n = text.parse::<BigUint>()?;
    ensure!(n.to_string() == text, "noncanonical field");
    Fr::from_le_bytes(&n.to_bytes_le()).context("invalid field")
}

struct Book {
    contract: String,
    data: ChargedState<Db>,
    wallet: Fields,
}

#[derive(Default)]
struct World {
    addresses: [[u8; 32]; 2],
    books: [Option<Book>; 2],
    clock: Option<u64>,
}

struct Made<'a> {
    name: String,
    call: &'a Call,
    operation: &'a Operation,
    execution: Execution,
}

impl Made<'_> {
    fn offered(&self, opening: Fr) -> Result<ChangedCall> {
        offer(self.call, self.operation, &self.execution, opening)
    }

    fn checked(&self, opening: Fr) -> Result<CheckedNativeCall<'_>> {
        checked(self.call, self.operation, &self.execution, opening)
    }
}

fn checked<'a>(
    call: &Call,
    operation: &'a Operation,
    execution: &'a Execution,
    opening: Fr,
) -> Result<CheckedNativeCall<'a>> {
    Ok(CheckedNativeCall {
        execution,
        circuit: &operation.circuit,
        initial_context: call.context(replay_state(&operation.plan, &call.before)?),
        entry_point: EntryPointBuf(execution.preimage.key_location.0.as_bytes().to_vec()),
        communication_commitment_rand: opening,
    })
}

fn offer(
    call: &Call,
    operation: &Operation,
    execution: &Execution,
    opening: Fr,
) -> Result<ChangedCall> {
    let checked = checked(call, operation, execution, opening)?;
    let commitment = checked
        .composition_offer(offline_parameters())?
        .commitment();
    Ok(ChangedCall {
        before: checked.initial_context,
        after: execution.after.clone(),
        program: execution.program.clone(),
        commitment,
        entry: checked.entry_point,
    })
}

const BY_CIRCUIT: &str = "circuit assertion";
const BEFORE_CIRCUIT: &str = "refused before the circuit";
const SUBSET: &str = "RealCallsSubsetCheckFailure";
const UNIQUE: &str = "ClaimedCallsUniquenessFailure";

fn ledger_refusal(verdict: &Verdict) -> Result<Option<&'static str>> {
    let Verdict::Refused(error) = verdict else {
        return Ok(None);
    };
    match error.as_ref() {
        MalformedTransaction::EffectsCheckFailure(
            EffectsCheckError::RealCallsSubsetCheckFailure(_),
        ) => Ok(Some(SUBSET)),
        MalformedTransaction::EffectsCheckFailure(
            EffectsCheckError::ClaimedCallsUniquenessFailure(_),
        ) => Ok(Some(UNIQUE)),
        _ => bail!("unexpected ledger refusal"),
    }
}

struct Judged<'a> {
    expected: String,
    label: &'static str,
    made: [Option<Made<'a>>; 2],
}

impl<'a> Judged<'a> {
    fn refused(expected: String, label: &'static str) -> Self {
        Self {
            expected,
            label,
            made: [None, None],
        }
    }

    fn accepted(left: Option<Made<'a>>, right: Option<Made<'a>>) -> Self {
        Self {
            expected: "accepted".into(),
            label: "accepted",
            made: [left, right],
        }
    }
}

impl World {
    fn enter(&mut self, step: &Step, ops: &Operations) -> Result<()> {
        if step.start {
            *self = Self {
                addresses: step.addresses,
                ..Self::default()
            };
        }
        let [root, target] = step.addresses;
        ensure!(
            step.pair && root != target && root != [0; 32] && target != [0; 32],
            "invalid pair addresses"
        );
        ensure!(self.addresses == step.addresses, "pair address changed");
        if let (Some(left), Some(right)) = (&step.left, &step.right) {
            ensure!(
                left.block_time_seconds == right.block_time_seconds,
                "two times in one pair"
            );
        }
        for (side, call) in [&step.left, &step.right].into_iter().enumerate() {
            let Some(call) = call else { continue };
            ensure!(
                call.block_time_seconds >= self.clock,
                "pair clock moved backwards"
            );
            self.clock = call.block_time_seconds;
            match (&self.books[side], &call.constructor) {
                (None, Some(_)) => (),
                (Some(book), None) => {
                    let (_, operation) = find_operation(ops, call)?;
                    let before = replay_state(&operation.plan, &call.before)?;
                    ensure!(
                        call.contract.as_ref() == Some(&book.contract)
                            && call.wallet == book.wallet
                            && before.get_ref() == book.data.get_ref(),
                        "pair starting state: use the state that the last step returned"
                    );
                }
                _ => bail!("pair deployment order: use the state that the last step returned"),
            }
        }
        Ok(())
    }

    fn settle(&mut self, step: &Step, ops: &Operations, accepted: bool) -> Result<()> {
        for (side, call) in [&step.left, &step.right].into_iter().enumerate() {
            let Some([state, wallet]) = &step.books[side] else {
                ensure!(
                    call.is_none() && self.books[side].is_none(),
                    "missing pair book"
                );
                continue;
            };
            if let Some(call) = call {
                let (_, operation) = find_operation(ops, call)?;
                let (after, kept) = if accepted {
                    (&call.after, &call.wallet_after)
                } else {
                    (&call.before, &call.wallet)
                };
                ensure!(state == after && wallet == kept, "pair commit mismatch");
                self.books[side] = Some(Book {
                    contract: call.contract.clone().context("missing pair contract")?,
                    data: replay_state(&operation.plan, state)?,
                    wallet: wallet.clone(),
                });
            } else {
                let book = self.books[side].as_ref().context("unknown pair book")?;
                let plan = &ops
                    .iter()
                    .find(|(name, _)| owner(name) == Some(&book.contract))
                    .context("unknown pair contract")?
                    .1
                    .plan;
                ensure!(
                    wallet == &book.wallet
                        && replay_state(plan, state)?.get_ref() == book.data.get_ref(),
                    "pair commit mismatch"
                );
            }
        }
        Ok(())
    }
}

enum Outcome<'a> {
    Made(Box<Made<'a>>),
    Refused(String, &'static str),
}

fn make<'a>(
    ops: &'a Operations,
    call: &'a Call,
    expected: &str,
    refused_alone: &mut RefusedAlone,
) -> Result<Outcome<'a>> {
    let (name, operation) = find_operation(ops, call)?;
    let address = hex::encode(call.scope.address);
    check_wallet(call, operation, &address, 1)
        .map_err(|error| anyhow::anyhow!("{name}: {error}"))?;
    let replayed = replay(call, &operation.plan, &operation.circuit)
        .map_err(|error| anyhow::anyhow!("{name}: {}", refusal_reason(&error)))?;
    replayed.note_alone(name, refused_alone);
    Ok(match replayed {
        Replayed::Accepted(execution) => Outcome::Made(Box::new(Made {
            name: name.clone(),
            call,
            operation,
            execution: *execution,
        })),
        Replayed::RefusedByCircuit { message, .. } => {
            let message =
                message.with_context(|| format!("{name}: refused without a named rule"))?;
            Outcome::Refused(format!("{name}: {message}"), BY_CIRCUIT)
        }
        Replayed::RefusedByLedger => bail!("ledger operation refusals require a single call"),
        Replayed::RefusedEarly => {
            let named = expected.starts_with(&format!("{name}: "));
            let message = if named { expected } else { name.as_str() };
            Outcome::Refused(message.into(), BEFORE_CIRCUIT)
        }
    })
}

impl Step {
    fn judge<'a>(
        &'a self,
        ops: &'a Operations,
        refused_alone: &mut RefusedAlone,
    ) -> Result<Judged<'a>> {
        let opening = self.opening.as_deref().map(field).transpose()?;
        if self.alone {
            let (left, right) = (self.left.as_ref(), self.right.as_ref());
            let call = left.xor(right).context("expected one call")?;
            ensure!(opening.is_none(), "opening without a pair");
            let made = match make(ops, call, &self.expected, refused_alone)? {
                Outcome::Refused(message, label) => return Ok(Judged::refused(message, label)),
                Outcome::Made(made) => made,
            };
            let verdict = replay_changed(&[&made.offered(root_opening()?)?])?;
            ensure!(
                ledger_refusal(&verdict)?.is_none(),
                "{} makes a contract call claim, use callPair or refusePair",
                made.name
            );
            return Ok(if left.is_some() {
                Judged::accepted(Some(*made), None)
            } else {
                Judged::accepted(None, Some(*made))
            });
        }
        ensure!(
            opening.is_some() == self.right.is_some() && opening != Some(Fr::from(0u64)),
            "invalid child opening"
        );
        let first = self.left.as_ref().context("missing parent")?;
        let parent = match make(ops, first, &self.expected, refused_alone)? {
            Outcome::Refused(message, label) => {
                ensure!(self.right.is_none(), "visit after failed parent");
                return Ok(Judged::refused(message, label));
            }
            Outcome::Made(parent) => parent,
        };
        claims::check(&parent.execution, &self.claims)?;
        let root = &parent.name;
        ensure!(
            !self.claims.is_empty(),
            "{root} made no contract call claim. The ledger accepts it without another call"
        );
        let zero = Fr::from(0u64);
        let (Some(opening), Some(second)) = (opening, &self.right) else {
            let verdict = replay_pair(parent.checked(zero)?, None)?;
            let label = ledger_refusal(&verdict)?.context("the ledger accepts the parent alone")?;
            return Ok(Judged::refused(
                unmatched(label, &self.claims, None)?,
                label,
            ));
        };
        let child = match make(ops, second, &self.expected, refused_alone)? {
            Outcome::Refused(message, label) => {
                let (leaf, operation) = find_operation(ops, second)?;
                let child = Child::new(&operation.plan, second, opening, None)?;
                if let Some(parts) = claims::difference(&self.claims, Some(&child))? {
                    bail!("the refused {leaf} is not the call that {root} claims: {parts}");
                }
                let verdict = replay_pair(parent.checked(zero)?, None)?;
                ensure!(
                    ledger_refusal(&verdict)? == Some(SUBSET),
                    "the ledger accepts {root} without the refused {leaf}"
                );
                return Ok(Judged::refused(message, label));
            }
            Outcome::Made(child) => child,
        };
        let effects = &child.execution.after.effects;
        ensure!(
            effects.claimed_contract_calls.is_empty(),
            "{} makes a contract call claim. A pair has one parent and one child",
            child.name
        );
        let verdict = replay_pair(parent.checked(zero)?, Some(child.checked(opening)?))?;
        if let Some(label) = ledger_refusal(&verdict)? {
            let plan = &child.operation.plan;
            let source = Child::new(plan, second, opening, Some(&child.execution))?;
            let message = unmatched(label, &self.claims, Some(&source))?;
            return Ok(Judged::refused(message, label));
        }
        Ok(Judged::accepted(Some(*parent), Some(*child)))
    }

    fn name(&self, ops: &Operations) -> Result<String> {
        let name = |call: &Option<Call>| match call {
            Some(call) => Ok(Some(find_operation(ops, call)?.0.clone())),
            None => anyhow::Ok(None),
        };
        Ok(match (name(&self.left)?, name(&self.right)?) {
            (Some(left), Some(right)) => format!("{left} + {right}"),
            (Some(left), None) if !self.alone => format!("{left} + no call"),
            (left, right) => left.or(right).context("empty step")?,
        })
    }
}

fn unmatched(label: &str, claims: &[Claim], child: Option<&Child>) -> Result<String> {
    if label == UNIQUE {
        return Ok("duplicate claim".into());
    }
    let parts = claims::difference(claims, child)?.context("ledger refuses a matching claim")?;
    Ok(format!("unmatched claim: {parts}"))
}

pub(super) fn only_in_pairs(limit: &str) -> bool {
    [
        "claimcontractcall",
        "readContractAddress",
        "requireContractCaller",
    ]
    .iter()
    .any(|op| limit.ends_with(&format!(": operation {op}")))
}

pub(super) fn run(ops: &Operations) -> Result<()> {
    let mut rows: Vec<Row> =
        serde_json::from_reader(io::stdin().lock()).context("invalid pair input")?;
    let mut counts = Counts::default();
    let mut world = World::default();
    let mut labels = Vec::new();
    for (index, row) in rows.iter_mut().enumerate() {
        let step = match row {
            Row::Deployment(row) => {
                row.check(ops, index + 1)
                    .map_err(|error| anyhow::anyhow!(refusal_reason(&error)))?;
                continue;
            }
            Row::Step(step) => step,
        };
        let number = labels.len() + 1;
        PHASE.set(("pair replay", number));
        let [root, target] = step.addresses;
        let caller = (!step.alone).then_some(ContractAddress(HashOutput(root)));
        if let Some(call) = &mut step.left {
            call.scope = Scope {
                address: root,
                caller: None,
            };
        }
        if let Some(call) = &mut step.right {
            call.scope = Scope {
                address: target,
                caller,
            };
        }
        let label = advance(step, ops, &mut world, &mut counts)
            .map_err(|error| anyhow::anyhow!("pair {number}: {}", refusal_reason(&error)))?;
        labels.push(label);
    }
    ensure!(!labels.is_empty(), "empty pair trace");
    counts.report(&labels)
}

fn advance(
    step: &Step,
    ops: &Operations,
    world: &mut World,
    counts: &mut Counts,
) -> Result<&'static str> {
    world.enter(step, ops)?;
    let judged = step.judge(ops, &mut counts.refused_alone)?;
    ensure!(
        step.expected == judged.expected,
        "pair refusal mismatch: expected {}, actual {}",
        step.expected,
        judged.expected
    );
    let name = step.name(ops)?;
    counts.verdict(&name, judged.label)?;
    let accepted = judged.label == "accepted";
    if let Some(variations) = &step.changes {
        ensure!(accepted, "changes after a refused pair");
        counts.sample(&judged.made)?;
        if !step.alone {
            let opening = field(step.opening.as_deref().context("missing opening")?)?;
            changes::check(variations, &judged.made, opening, counts.changed(&name))?;
        }
    }
    world.settle(step, ops, accepted)?;
    Ok(judged.label)
}
