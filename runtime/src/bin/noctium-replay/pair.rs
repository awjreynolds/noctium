use super::*;
#[path = "pair_changes.rs"]
mod changes;
use base_crypto::{hash::HashOutput, time::Timestamp};
use coin_structure::{coin::PublicAddress, contract::ContractAddress};
use ledger::error::{EffectsCheckError, MalformedTransaction};
use noctium_runtime::{
    Db, Execution,
    assembly::{
        CheckedNativeCall,
        replay::{Verdict, replay_pair},
    },
    prepare_with_context,
};
use num_bigint::BigUint;
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, EntryPointBuf},
};
use transient_crypto::{curve::Fr, hash::transient_hash};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Claim {
    sequence: u64,
    address: [u8; 32],
    selector: [u8; 32],
    fields: Vec<String>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Visit {
    operation: String,
    inputs: Fields,
    outputs: Fields,
    after: Fields,
    wallet_after: Fields,
    claims: Vec<Claim>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Book {
    contract: String,
    address: [u8; 32],
    constructor: Option<Fields>,
    before: Fields,
    wallet: Fields,
    visit: Option<Visit>,
    committed: Fields,
    wallet_committed: Fields,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Transaction {
    pair: bool,
    changes: Option<Vec<changes::Variation>>,
    expected: String,
    seconds: Option<u64>,
    opening: Option<String>,
    left: Book,
    right: Book,
}

fn field(text: &str) -> Result<Fr> {
    ensure!(text.len() <= 78, "oversized field");
    let n = text.parse::<BigUint>()?;
    ensure!(n.to_string() == text, "noncanonical field");
    Fr::from_le_bytes(&n.to_bytes_le()).context("invalid field")
}

fn check_claims(execution: &Execution, claims: &[Claim]) -> Result<()> {
    let mut actual = execution
        .guaranteed
        .iter()
        .chain(execution.fallible.iter())
        .flat_map(|t| t.effects.claimed_contract_calls.iter())
        .map(|claim| claim.into_inner())
        .collect::<Vec<_>>();
    actual.sort_by_key(|row| row.0);
    ensure!(claims.len() == actual.len(), "claim count");
    for (i, (claim, (seq, target, selector, digest))) in claims.iter().zip(actual).enumerate() {
        let fields = claim
            .fields
            .iter()
            .map(|value| field(value))
            .collect::<Result<Vec<_>>>()?;
        ensure!(
            !fields.is_empty()
                && seq == i as u64
                && claim.sequence == seq
                && target.0.0 == claim.address
                && selector.0 == claim.selector
                && transient_hash(&fields) == digest,
            "source and query claims differ"
        );
    }
    Ok(())
}

struct State {
    contract: String,
    address: ContractAddress,
    data: ChargedState<Db>,
    wallet: Fields,
}

impl Book {
    fn start(&self, ops: &Operations, previous: Option<State>) -> Result<State> {
        let address = ContractAddress(HashOutput(self.address));
        ensure!(self.address != [0; 32], "zero pair address");
        let plan = &ops
            .iter()
            .find(|(key, _)| {
                key.rsplit_once('.')
                    .is_some_and(|(name, _)| name == self.contract)
            })
            .context("unknown pair contract")?
            .1
            .plan;
        let state = match (previous, &self.constructor) {
            (None, Some(args)) => State {
                address,
                contract: self.contract.clone(),
                data: construct_state(plan, args)?,
                wallet: self.wallet.clone(),
            },
            (Some(state), None) => state,
            _ => bail!("pair deployment order"),
        };
        ensure!(
            state.address == address
                && state.contract == self.contract
                && state.wallet == self.wallet
                && state.data.get_ref() == replay_state(plan, &self.before)?.get_ref(),
            "pair starting state"
        );
        Ok(state)
    }

    fn commit(&self, mut state: State, accepted: Option<&Prepared>) -> Result<State> {
        let (ledger, wallet) = if let Some(prepared) = accepted {
            let visit = self.visit.as_ref().context("unvisited accepted call")?;
            state.data = prepared.execution.after.state.clone();
            state.wallet = visit.wallet_after.clone();
            (&visit.after, &visit.wallet_after)
        } else {
            (&self.before, &self.wallet)
        };
        ensure!(
            ledger == &self.committed && wallet == &self.wallet_committed,
            "pair commit mismatch"
        );
        Ok(state)
    }
}

struct Prepared<'a> {
    execution: Execution,
    context: QueryContext<Db>,
    circuit: &'a CheckedCircuit,
}

impl Prepared<'_> {
    fn call(&self, opening: Fr) -> CheckedNativeCall<'_> {
        CheckedNativeCall {
            execution: &self.execution,
            circuit: self.circuit,
            initial_context: self.context.clone(),
            entry_point: EntryPointBuf(self.execution.preimage.key_location.0.as_bytes().to_vec()),
            communication_commitment_rand: opening,
        }
    }
}

enum Outcome<'a> {
    Ready(Prepared<'a>),
    Failed(String),
}

fn prepare<'a>(
    ops: &'a Operations,
    book: &Book,
    state: &State,
    caller: Option<ContractAddress>,
    seconds: Option<u64>,
) -> Result<Outcome<'a>> {
    let visit = book.visit.as_ref().context("missing pair visit")?;
    prepare_visit(ops, book, visit, state, caller, seconds)
}

fn prepare_visit<'a>(
    ops: &'a Operations,
    book: &Book,
    visit: &Visit,
    state: &State,
    caller: Option<ContractAddress>,
    seconds: Option<u64>,
) -> Result<Outcome<'a>> {
    let name = format!("{}.{}", book.contract, visit.operation);
    let op = ops.get(&name).context("unknown pair operation")?;
    let plan = &op.plan;
    let mut context = QueryContext::new(state.data.clone(), state.address);
    context.call_context.caller = caller.map(PublicAddress::Contract);
    if let Some(time) = seconds {
        context.call_context.tblock = Timestamp::from_secs(time);
    } else {
        ensure!(
            !plan
                .operations
                .iter()
                .any(|step| operation_name(bare(step)) == "blockTimeCompare"),
            "missing block time"
        );
    }
    let env = environment(plan, &visit.inputs)?;
    let execution =
        prepare_with_context(plan, &visit.inputs, context.clone(), offline_parameters())?;
    let refusal = match execution.preimage.check(op.circuit.as_ir()) {
        Ok(_) => None,
        Err(error) => {
            ensure!(
                error
                    .chain()
                    .any(|cause| cause.to_string() == "Failed direct assertion"),
                "pair preimage fault"
            );
            Some(
                execution
                    .assertion_message()
                    .context("missing pair assertion")?,
            )
        }
    };
    if let Some(host) = &op.witness {
        let call = Call {
            operation: visit.operation.clone(),
            block_time_seconds: seconds,
            inputs: visit.inputs.clone(),
            before: book.before.clone(),
            after: visit.after.clone(),
            outputs: visit.outputs.clone(),
            wallet: book.wallet.clone(),
            wallet_after: visit.wallet_after.clone(),
            refused: refusal.is_some(),
            constructor: None,
            preparation_refusal: None,
            refusal_site: None,
            changes: None,
        };
        host.check(&call, 1, &hex::encode(book.address))?;
    } else {
        ensure!(
            book.wallet.is_empty() && visit.wallet_after.is_empty(),
            "unexpected pair wallet"
        );
    }
    if let Some(message) = refusal {
        ensure!(
            visit.after == book.before
                && visit.wallet_after == book.wallet
                && visit.outputs.is_empty()
                && visit.claims.is_empty(),
            "failed pair candidate"
        );
        return Ok(Outcome::Failed(format!("{name}: {message}")));
    }
    check(&execution, &op.circuit)?;
    check_claims(&execution, &visit.claims)?;
    let mut outputs = execution.returns_json();
    for output in &plan.circuit.outputs {
        outputs.insert(
            output.name.clone(),
            env.get(&output.name).context("pair output")?.public_json(),
        );
    }
    ensure!(
        outputs == visit.outputs
            && replay_state(plan, &visit.after)?.get_ref() == execution.after.state.get_ref(),
        "pair candidate mismatch"
    );
    Ok(Outcome::Ready(Prepared {
        execution,
        context,
        circuit: &op.circuit,
    }))
}

impl Transaction {
    fn replay(
        &self,
        ops: &Operations,
        previous: Option<(State, State)>,
        counts: Option<&mut changes::Counts>,
    ) -> Result<(State, State, &'static str)> {
        ensure!(
            self.pair && self.left.address != self.right.address,
            "invalid pair"
        );
        let (a, b) = previous.unzip();
        let left = self.left.start(ops, a)?;
        let right = self.right.start(ops, b)?;
        let opening = self.opening.as_deref().map(field).transpose()?;
        ensure!(
            opening.is_some() == self.right.visit.is_some() && opening != Some(Fr::from(0u64)),
            "invalid child opening"
        );
        let first = prepare(ops, &self.left, &left, None, self.seconds)?;
        let second = match (&first, &self.right.visit) {
            (Outcome::Ready(_), Some(_)) => Some(prepare(
                ops,
                &self.right,
                &right,
                Some(left.address),
                self.seconds,
            )?),
            (Outcome::Failed(_), Some(_)) => bail!("visit after failed parent"),
            (_, None) => None,
        };
        let (expected, label) = match (&first, &second) {
            (Outcome::Failed(message), _) | (_, Some(Outcome::Failed(message))) => {
                (message.as_str(), "circuit assertion")
            }
            (Outcome::Ready(parent), child) => {
                let child = match child {
                    Some(Outcome::Ready(call)) => {
                        Some(call.call(opening.context("missing opening")?))
                    }
                    None => None,
                    _ => bail!("failed child"),
                };
                match replay_pair(parent.call(Fr::from(0u64)), child)? {
                    Verdict::Accepted => {
                        ensure!(self.expected == "accepted", "unexpected pair acceptance");
                        let Some(Outcome::Ready(child)) = &second else {
                            bail!("accepted without child")
                        };
                        if let Some(counts) = counts {
                            changes::check(
                                self,
                                ops,
                                parent,
                                child,
                                opening.context("child opening")?,
                                counts,
                            )?;
                        }
                        return Ok((
                            self.left.commit(left, Some(parent))?,
                            self.right.commit(right, Some(child))?,
                            "accepted",
                        ));
                    }
                    Verdict::Refused(error) => match *error {
                        MalformedTransaction::EffectsCheckFailure(
                            EffectsCheckError::RealCallsSubsetCheckFailure(_),
                        ) => ("unmatched claim", "RealCallsSubsetCheckFailure"),
                        MalformedTransaction::EffectsCheckFailure(
                            EffectsCheckError::ClaimedCallsUniquenessFailure(_),
                        ) => ("duplicate claim", "ClaimedCallsUniquenessFailure"),
                        _ => bail!("unexpected ledger refusal"),
                    },
                }
            }
        };
        ensure!(self.expected == expected, "pair refusal mismatch");
        Ok((
            self.left.commit(left, None)?,
            self.right.commit(right, None)?,
            label,
        ))
    }
}

pub(super) fn run(ops: &Operations, limits: &BTreeSet<String>, changed: bool) -> Result<()> {
    ensure!(
        limits
            .iter()
            .all(|limit| limit.ends_with(": operation claimcontractcall")),
        "unsupported pair bundle"
    );
    let rows: Vec<Transaction> =
        serde_json::from_reader(io::stdin().lock()).context("invalid pair input")?;
    ensure!(!rows.is_empty(), "empty pair trace");
    let mut counts = changes::Counts::default();
    let mut samples = BTreeMap::new();
    let mut previous = None;
    let mut clock = None;
    let mut labels = Vec::new();
    for (index, row) in rows.iter().enumerate() {
        ensure!(row.seconds >= clock, "pair clock moved backwards");
        clock = row.seconds;
        let sample = if changed && row.expected == "accepted" {
            let key = |book: &Book| {
                (
                    book.contract.clone(),
                    book.visit.as_ref().map(|v| v.operation.clone()),
                )
            };
            let count = samples
                .entry((key(&row.left), key(&row.right)))
                .or_insert(0);
            *count += 1;
            if *count <= 4 {
                counts.sampled += 1;
                true
            } else {
                counts.unsampled += 1;
                false
            }
        } else {
            false
        };
        ensure!(
            !changed || sample || row.changes.is_none(),
            "unexpected pair changes"
        );
        let (left, right, label) = row
            .replay(ops, previous, sample.then_some(&mut counts))
            .map_err(|error| anyhow::anyhow!("pair {}: {error}", index + 1))?;
        previous = Some((left, right));
        labels.push(label);
    }
    if changed {
        counts.report()?;
    }
    println!("internal pair replay: {}", labels.join(", "));
    Ok(())
}
