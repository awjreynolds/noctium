use super::*;
#[path = "pair_changes.rs"]
mod changes;
#[path = "pair_claims.rs"]
mod claims;
use base_crypto::{hash::HashOutput, time::Timestamp};
use changes::Counts;
use claims::{Child, Claim};
use coin_structure::{coin::PublicAddress, contract::ContractAddress};
use ledger::error::{EffectsCheckError, MalformedTransaction};
use noctium_runtime::{
    Db, Execution,
    assembly::{
        CheckedNativeCall,
        replay::{Verdict, replay_pair, result_fields},
    },
    input_fields,
};
use num_bigint::BigUint;
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, EntryPointBuf},
};
use transient_crypto::curve::Fr;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct EarlyRefusal {
    kind: PreparationRefusal,
    site: RefusalSite,
    message: String,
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
    refusal: Option<EarlyRefusal>,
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

struct State {
    contract: String,
    address: ContractAddress,
    data: ChargedState<Db>,
    wallet: Fields,
}

impl Book {
    fn name(&self) -> String {
        match &self.visit {
            Some(visit) => format!("{}.{}", self.contract, visit.operation),
            None => self.contract.clone(),
        }
    }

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
            "pair starting state: use the state that the last callPair or refusePair returned"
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

    fn call<'a>(
        &'a self,
        state: &State,
        caller: Option<ContractAddress>,
        seconds: Option<u64>,
    ) -> Result<Source<'a>> {
        let mut context = QueryContext::new(state.data.clone(), state.address);
        context.call_context.caller = caller.map(PublicAddress::Contract);
        if let Some(time) = seconds {
            context.call_context.tblock = Timestamp::from_secs(time);
        }
        Ok(Source {
            contract: &self.contract,
            visit: self.visit.as_ref().context("missing pair visit")?,
            before: &self.before,
            wallet: &self.wallet,
            context,
            seconds,
        })
    }
}

struct Source<'a> {
    contract: &'a str,
    visit: &'a Visit,
    before: &'a Fields,
    wallet: &'a Fields,
    context: QueryContext<Db>,
    seconds: Option<u64>,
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
    Ready(Box<Prepared<'a>>),
    Failed {
        message: String,
        label: &'static str,
    },
}

const BY_CIRCUIT: &str = "circuit assertion";
const BEFORE_CIRCUIT: &str = "refused before the circuit";

impl Source<'_> {
    fn as_call(&self, refused: bool) -> Call {
        Call {
            operation: self.visit.operation.clone(),
            block_time_seconds: self.seconds,
            inputs: self.visit.inputs.clone(),
            before: self.before.clone(),
            after: self.visit.after.clone(),
            outputs: self.visit.outputs.clone(),
            wallet: self.wallet.clone(),
            wallet_after: self.visit.wallet_after.clone(),
            refused,
            constructor: None,
            preparation_refusal: None,
            refusal_site: None,
            changes: None,
        }
    }

    fn refused_early(&self, op: &Operation, error: &anyhow::Error) -> Result<String> {
        let kind = error.downcast_ref::<PreparationRefusal>().copied();
        let site = kind.and_then(|kind| refusal_site(&op.plan, error.downcast_ref()?, kind));
        if let (Some(source), Some(kind), Some(site)) = (&self.visit.refusal, kind, site)
            && source.kind == kind
            && source.site == site
        {
            return Ok(source.message.clone());
        }
        let step = match error.downcast_ref::<PreparationOperation>() {
            Some(step @ PreparationOperation::Step(index)) => {
                format!("{step} {}", operation_name(&op.plan.operations[*index]))
            }
            Some(stage) => stage.to_string(),
            None => PreparationOperation::Finalization.to_string(),
        };
        let reason = kind.map_or_else(|| "unknown fault".into(), |kind| kind.to_string());
        bail!("preparation failed: {step}: {reason} (source mismatch)")
    }

    fn prepare<'a>(&self, ops: &'a Operations) -> Result<Outcome<'a>> {
        let name = format!("{}.{}", self.contract, self.visit.operation);
        let op = ops.get(&name).context("unknown pair operation")?;
        self.prepare_operation(op, &name)
            .map_err(|error| anyhow::anyhow!("{name}: {error}"))
    }

    fn prepare_operation<'a>(&self, op: &'a Operation, name: &str) -> Result<Outcome<'a>> {
        let plan = &op.plan;
        let visit = self.visit;
        let env = environment(plan, &visit.inputs)?;
        let execution = prepare_replay(
            plan,
            &visit.inputs,
            self.context.clone(),
            offline_parameters(),
            self.seconds.is_some(),
        );
        let failure = match &execution {
            Err(error) => Some((self.refused_early(op, error)?, BEFORE_CIRCUIT)),
            Ok(execution) => {
                ensure!(visit.refusal.is_none(), "source refuses before the circuit");
                circuit_refusal(execution, &op.circuit)?.map(|message| (message, BY_CIRCUIT))
            }
        };
        if let Some(host) = &op.witness {
            let address = hex::encode(self.context.address.0.0);
            host.check(&self.as_call(failure.is_some()), 1, &address)?;
        } else {
            ensure!(
                self.wallet == &visit.wallet_after,
                "unexpected private state change"
            );
        }
        if let Some((message, label)) = failure {
            ensure!(
                &visit.after == self.before
                    && &visit.wallet_after == self.wallet
                    && visit.outputs.is_empty()
                    && visit.claims.is_empty(),
                "failed pair candidate"
            );
            return Ok(Outcome::Failed {
                message: format!("{name}: {message}"),
                label,
            });
        }
        let execution = execution?;
        check(&execution, &op.circuit)?;
        claims::check(&execution, &visit.claims)?;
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
        Ok(Outcome::Ready(Box::new(Prepared {
            execution,
            context: self.context.clone(),
            circuit: &op.circuit,
        })))
    }
}

fn circuit_refusal(execution: &Execution, circuit: &CheckedCircuit) -> Result<Option<String>> {
    let Err(error) = execution.preimage.check(circuit.as_ir()) else {
        return Ok(None);
    };
    ensure!(
        error
            .chain()
            .any(|cause| cause.to_string() == "Failed direct assertion"),
        "pair preimage fault"
    );
    let message = execution.assertion_message();
    Ok(Some(message.context("missing pair assertion")?.into()))
}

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
    calls: Option<(Box<Prepared<'a>>, Box<Prepared<'a>>, Fr)>,
}

impl Transaction {
    fn judge<'a>(&self, ops: &'a Operations, left: &State, right: &State) -> Result<Judged<'a>> {
        let refused = |expected: String, label| Judged {
            expected,
            label,
            calls: None,
        };
        let opening = self.opening.as_deref().map(field).transpose()?;
        ensure!(
            opening.is_some() == self.right.visit.is_some() && opening != Some(Fr::from(0u64)),
            "invalid child opening"
        );
        let parent = match self.left.call(left, None, self.seconds)?.prepare(ops)? {
            Outcome::Failed { message, label } => {
                ensure!(self.right.visit.is_none(), "visit after failed parent");
                return Ok(refused(message, label));
            }
            Outcome::Ready(parent) => parent,
        };
        let root = self.left.name();
        let claims = &self.left.visit.as_ref().context("parent visit")?.claims;
        ensure!(
            !claims.is_empty(),
            "{root} made no contract call claim. The ledger accepts it without a call to {}",
            self.right.name()
        );
        let zero = Fr::from(0u64);
        let Some(opening) = opening else {
            let verdict = replay_pair(parent.call(zero), None)?;
            let label = ledger_refusal(&verdict)?.context("the ledger accepts the parent alone")?;
            return Ok(refused(unmatched(label, claims, None)?, label));
        };
        let leaf = self.right.name();
        let inner = self
            .right
            .call(right, Some(left.address), self.seconds)?
            .prepare(ops)?;
        let child = match inner {
            Outcome::Failed { message, label } => {
                let child = Child::new(ops, &self.right, opening, None)?;
                if let Some(parts) = claims::difference(claims, Some(&child))? {
                    bail!("the refused {leaf} is not the call that {root} claims: {parts}");
                }
                let verdict = replay_pair(parent.call(zero), None)?;
                ensure!(
                    ledger_refusal(&verdict)? == Some(SUBSET),
                    "the ledger accepts {root} without the refused {leaf}"
                );
                return Ok(refused(message, label));
            }
            Outcome::Ready(child) => child,
        };
        ensure!(
            child
                .execution
                .after
                .effects
                .claimed_contract_calls
                .is_empty(),
            "{leaf} makes a contract call claim. A pair has one parent and one child"
        );
        let verdict = replay_pair(parent.call(zero), Some(child.call(opening)))?;
        let source = Child::new(ops, &self.right, opening, Some(&child.execution))?;
        if let Some(label) = ledger_refusal(&verdict)? {
            return Ok(refused(unmatched(label, claims, Some(&source))?, label));
        }
        ensure!(
            claims::difference(claims, Some(&source))?.is_none(),
            "accepted child differs from its claim"
        );
        Ok(Judged {
            expected: "accepted".into(),
            label: "accepted",
            calls: Some((parent, child, opening)),
        })
    }

    fn replay(
        &self,
        ops: &Operations,
        previous: Option<(State, State)>,
        counts: &mut Counts,
    ) -> Result<(State, State, &'static str)> {
        ensure!(
            self.pair && self.left.address != self.right.address,
            "invalid pair"
        );
        let deployed = self.left.constructor.is_some() && self.right.constructor.is_some();
        let (a, b) = previous.filter(|_| !deployed).unzip();
        let left = self.left.start(ops, a)?;
        let right = self.right.start(ops, b)?;
        let judged = self.judge(ops, &left, &right)?;
        ensure!(
            self.expected == judged.expected,
            "pair refusal mismatch: expected {}, actual {}",
            self.expected,
            judged.expected
        );
        let name = format!("{} + {}", self.left.name(), self.right.name());
        counts.verdict(&name, judged.label)?;
        if let (Some((parent, child, opening)), Some(_)) = (&judged.calls, &self.changes) {
            changes::check(self, ops, [parent, child], *opening, counts.sampled(&name))?;
        }
        let (parent, child) = judged.calls.map(|(a, b, _)| (a, b)).unzip();
        Ok((
            self.left.commit(left, parent.as_deref())?,
            self.right.commit(right, child.as_deref())?,
            judged.label,
        ))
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
    ["claimcontractcall", "requireContractCaller"]
        .iter()
        .any(|op| limit.ends_with(&format!(": operation {op}")))
}

pub(super) fn run(ops: &Operations) -> Result<()> {
    let rows: Vec<Transaction> =
        serde_json::from_reader(io::stdin().lock()).context("invalid pair input")?;
    ensure!(!rows.is_empty(), "empty pair trace");
    let mut counts = Counts::default();
    let mut previous = None;
    let mut clock = None;
    let mut labels = Vec::new();
    for (index, row) in rows.iter().enumerate() {
        if row.left.constructor.is_some() && row.right.constructor.is_some() {
            clock = None;
        }
        ensure!(row.seconds >= clock, "pair clock moved backwards");
        clock = row.seconds;
        ensure!(
            row.expected == "accepted" || row.changes.is_none(),
            "changes after a refused pair"
        );
        let (left, right, label) = row
            .replay(ops, previous, &mut counts)
            .map_err(|error| anyhow::anyhow!("pair {}: {error}", index + 1))?;
        previous = Some((left, right));
        labels.push(label);
    }
    counts.report(&labels)
}
