use anyhow::{Context, Result, bail, ensure};
use base_crypto::hash::HashOutput;
use coin_structure::{coin::PublicAddress, contract::ContractAddress};
use noctium_runtime::{
    CheckedCircuit, CompilerRecord, FailedAssertion, Instruction, LedgerStep, Plan,
    PreparationOperation, PreparationRefusal, RefusedCall, call_values, check, construct_state,
    environment, ledger_refuses, prepare_refused, prepare_replay, refusal_reason, replay_state,
    size_or,
};
use serde::{Deserialize, Serialize};
use serde_json::Value as Json;
use std::{
    cell::Cell,
    collections::{BTreeMap, BTreeSet},
    fs, io,
    path::Path,
};
use transient_crypto::proofs::Zkir;

#[path = "noctium-replay/circuit.rs"]
mod circuit;
#[path = "noctium-replay/deployment.rs"]
mod deployment;
#[path = "noctium-replay/dishonest.rs"]
mod dishonest;
#[path = "noctium-replay/failure.rs"]
mod failure;
use failure::Failure;
#[path = "noctium-replay/hash.rs"]
mod hash;
#[path = "noctium-replay/hosted.rs"]
mod hosted;
#[path = "noctium-replay/later_refusal.rs"]
mod later_refusal;
use later_refusal::LaterRefusal;
#[path = "noctium-replay/pair.rs"]
mod pair;
type RefusedAlone = BTreeMap<String, BTreeMap<String, Alone>>;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "camelCase")]
enum Alone {
    Judged,
    CastFailed,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Summary<'a> {
    refused_by_host: usize,
    refused_by_ledger: usize,
    changed_values: &'a BTreeMap<String, dishonest::Tally>,
    refused_alone: &'a RefusedAlone,
}

struct Operation {
    plan: Plan,
    circuit: CheckedCircuit,
    circuit_sha256: String,
    witness: Option<hosted::Hosted>,
}

type Operations = BTreeMap<String, Operation>;
type Fields = BTreeMap<String, Json>;

impl hosted::Hosted {
    fn load(
        dir: &Path,
        metadata: &Json,
        name: &str,
        op: &str,
        circuit: &[u8],
    ) -> Result<Option<Self>> {
        let Some(plans) = metadata.get("hostWitnessPlans") else {
            return Ok(None);
        };
        let mut matches = plans
            .as_array()
            .context("witness plans")?
            .iter()
            .filter(|row| {
                row["target"] == "entrypoint" && row["contract"] == name && row["entrypoint"] == op
            });
        let Some(row) = matches.next() else {
            return Ok(None);
        };
        ensure!(matches.next().is_none(), "duplicate witness plan");
        let file = row["controlFile"].as_str().context("control file")?;
        ensure!(
            Path::new(file).file_name() == Some(file.as_ref())
                && metadata["artifacts"]
                    .as_array()
                    .context("artifacts")?
                    .iter()
                    .any(|a| a["role"] == "witness" && a["file"] == file),
            "witness inventory"
        );
        let control: Json = serde_json::from_slice(&read_artifact(dir, file, "witness file")?)
            .context("witness file: invalid JSON")?;
        Ok(Some(Self::new(control, name, op, circuit).context(
            "witness binding does not match the entry or circuit",
        )?))
    }
}

#[cfg(test)]
#[path = "noctium-replay/metadata_tests.rs"]
mod metadata_tests;

fn replay_limits(plan: &Json) -> BTreeSet<String> {
    let mut limits = BTreeSet::new();
    fn rows(value: &Json) -> impl Iterator<Item = &Json> {
        value.as_array().into_iter().flatten()
    }
    for state in rows(&plan["state"]) {
        let kind = &state["kind"];
        if kind["cell"].is_string()
            || kind["map"].is_array()
            || kind == &serde_json::json!({"opaqueString":true})
        {
            continue;
        }
        let schema = kind.get("tree").unwrap_or(kind);
        let mut leaf = schema;
        let mut depth = 0;
        while let Some(child) = leaf.get("map").and_then(|parts| parts.get(1)) {
            depth += 1;
            leaf = child;
        }
        if depth > 16 {
            let field = state["name"].as_str().unwrap_or("unknown");
            limits.insert(format!("field {field} has depth {depth}, maximum 16"));
        }
        let name = schema
            .as_object()
            .and_then(|fields| fields.keys().find(|key| *key != "historic"))
            .map(String::as_str)
            .unwrap_or("storage");
        if !matches!(
            name,
            "set" | "counter" | "list" | "map" | "composite" | "scalar"
        ) {
            limits.insert(format!("state {name}"));
        }
    }
    for instruction in rows(&plan["operations"]) {
        let mut step = instruction;
        while step["op"] == "guarded" {
            step = &step["operation"];
        }
        let op = step["op"].as_str().unwrap_or("unknown");
        if !matches!(
            op,
            "dup"
                | "index"
                | "push"
                | "popeq"
                | "insert"
                | "new"
                | "member"
                | "indexPath"
                | "pushFields"
                | "popeqFields"
                | "mapSize"
                | "mapIsEmpty"
                | "mapRemove"
                | "addImmediate"
                | "subImmediate"
                | "counterLessThan"
                | "counterRaiseTo"
                | "counterLowerTo"
                | "listLength"
                | "listHead"
                | "listPushFront"
                | "listPopFront"
                | "listReset"
                | "emitEvent"
                | "blockTimeCompare"
        ) {
            limits.insert(format!("operation {op}"));
        }
    }
    if rows(&plan["continuations"]).next().is_some() {
        limits.insert("a typed call does not run yet, a pair test needs claimContractCall".into());
    }
    constructor_limits(&plan["constructor"], &mut limits);
    limits
}

fn constructor_limits(constructor: &Json, limits: &mut BTreeSet<String>) {
    for action in constructor["actions"].as_array().into_iter().flatten() {
        let kind = action["kind"].as_str().unwrap_or("unknown");
        let name = action["effect"]["op"].as_str().unwrap_or(kind);
        if kind == "step"
            && matches!(
                name,
                "pushFront"
                    | "insert"
                    | "require"
                    | "read"
                    | "lookup"
                    | "member"
                    | "remove"
                    | "reset"
                    | "decrement"
            )
        {
            continue;
        }
        if !matches!(
            kind,
            "mapInsert"
                | "counterIncrement"
                | "initializeNestedMap"
                | "insertNestedScalarMap"
                | "initializeRecordCell"
                | "insertRecordMap"
        ) {
            limits.insert(format!("constructor {name}"));
        }
    }
    if !constructor["witness"].is_null() {
        limits.insert("constructor witness".into());
    }
}

#[test]
fn replay_accepts_direct_and_guarded_events_but_reports_unknown_steps() {
    let plan = serde_json::json!({"operations":[
        {"op":"emitEvent"},
        {"op":"blockTimeCompare"},
        {"op":"guarded","operation":{"op":"blockTimeCompare"}},
        {"op":"guarded","operation":{"op":"emitEvent"}},
        {"op":"guarded","operation":{"op":"unknown"}}
    ]});
    assert_eq!(
        replay_limits(&plan),
        BTreeSet::from(["operation unknown".into()])
    );
}

#[test]
fn replay_accepts_pushes_inserts_and_assertions_but_reports_unknown_steps() {
    let plan = serde_json::json!({"constructor":{"actions":[
        {"kind":"step","effect":{"op":"pushFront"}},
        {"kind":"step","effect":{"op":"insert"}},
        {"kind":"step","effect":{"op":"require"}},
        {"kind":"step","effect":{"op":"unknown"}}
    ]}});
    assert_eq!(
        replay_limits(&plan),
        BTreeSet::from(["constructor unknown".into()])
    );
}

fn read_artifact(dir: &Path, file: &str, role: &str) -> Result<Vec<u8>> {
    fs::read(dir.join(file)).map_err(|error| {
        let reason = match error.kind() {
            io::ErrorKind::NotFound => "missing",
            io::ErrorKind::PermissionDenied => "permission denied",
            io::ErrorKind::IsADirectory => "expected a file",
            _ => "read failed",
        };
        anyhow::anyhow!("{role}: {reason}")
    })
}

fn operations(dir: &Path, limits: &mut BTreeSet<String>) -> Result<Operations> {
    let bytes = read_artifact(dir, "noctium.json", "noctium.json")?;
    let metadata: Json = serde_json::from_slice(&bytes).context("noctium.json: invalid JSON")?;
    let mut inventory = BTreeSet::new();
    for row in metadata["artifacts"]
        .as_array()
        .context("noctium.json: expected a list of files")?
    {
        if row["role"] == "ledger" {
            ensure!(
                inventory.insert(
                    row["file"]
                        .as_str()
                        .context("noctium.json: ledger file has no name")?
                ),
                "noctium.json lists a ledger file twice"
            );
        }
    }
    let mut operations = Operations::new();
    for contract in metadata["contracts"]
        .as_array()
        .context("noctium.json: expected a list of contracts")?
    {
        let name = contract["name"]
            .as_str()
            .context("noctium.json: missing contract name")?;
        for entry in contract["entrypoints"]
            .as_array()
            .context("noctium.json: expected a list of entries")?
        {
            let op = entry["name"]
                .as_str()
                .context("noctium.json: missing entry name")?;
            let operation = (|| -> Result<Operation> {
                let mut read = |key: &str, role: &str| -> Result<Vec<u8>> {
                    let file = entry[key]
                        .as_str()
                        .with_context(|| format!("noctium.json: missing {role} filename"))?;
                    ensure!(
                        Path::new(file).file_name() == Some(file.as_ref()),
                        "noctium.json: use a filename without directories for the {role}"
                    );
                    ensure!(
                        inventory.remove(file),
                        "{role} file missing or reused in noctium.json"
                    );
                    read_artifact(dir, file, role)
                };
                let plan = read("nativePlanFile", "plan")?;
                let identity: Json = serde_json::from_slice(&plan).context("plan: invalid JSON")?;
                ensure!(
                    identity["contractName"] == name
                        && identity["entrypoint"] == op
                        && identity["nativeCircuitFile"] == entry["nativeCircuitFile"],
                    "plan names a different contract, entry or circuit"
                );
                let circuit = read("nativeCircuitFile", "circuit")?;
                let witness = hosted::Hosted::load(dir, &metadata, name, op, &circuit)?;
                let record = CompilerRecord::from_metadata(&bytes, name, op)
                    .context("noctium.json: invalid entry record")?;
                let (plan, circuit) = record.load(&plan, &circuit)?;
                let operation = Operation {
                    plan,
                    circuit,
                    circuit_sha256: record.native_circuit_sha256,
                    witness,
                };
                for limit in replay_limits(&identity) {
                    limits.insert(format!("{name}.{op}: {limit}"));
                }
                Ok(operation)
            })()
            .map_err(|error| anyhow::anyhow!("{name}.{op}: {error}"))?;
            ensure!(
                operations
                    .insert(format!("{name}.{op}"), operation)
                    .is_none(),
                "duplicate operation"
            );
        }
    }
    ensure!(
        inventory.is_empty(),
        "noctium.json lists an unused ledger file"
    );
    ensure!(!operations.is_empty(), "no operations");
    Ok(operations)
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Size {
    operation: String,
    rows: usize,
    k: u8,
}

fn circuit_size(circuit: &CheckedCircuit) -> Json {
    let model = circuit.model();
    serde_json::json!({"k": circuit.k(), "modelK": model.k(), "rows": model.rows()})
}

fn compare_sizes(ops: &Operations, compact: &Path) -> Result<()> {
    let mut sizes = BTreeMap::new();
    for (name, op) in ops {
        let (_, entry) = name.rsplit_once('.').context("missing entry name")?;
        let file = format!("{entry}.zkir");
        ensure!(
            Path::new(&file).file_name() == Some(file.as_ref()),
            "invalid entry name"
        );
        let bytes = read_artifact(compact, &file, "Compact circuit")?;
        let twin = noctium_runtime::load_circuit(bytes.as_slice()).with_context(|| file)?;
        sizes.insert(
            name,
            serde_json::json!({
                "compact": circuit_size(&twin),
                "noctium": circuit_size(&op.circuit),
            }),
        );
    }
    println!("{}", serde_json::to_string(&sizes)?);
    Ok(())
}

fn cost(ops: &Operations, args: &[String]) -> Result<()> {
    println!("Circuit size is not a ledger fee.");
    let mut sizes = Vec::new();
    for (name, Operation { circuit, .. }) in ops {
        let rows = circuit.model().rows();
        let k = circuit.k();
        println!("{name} rows={rows} k={k}");
        sizes.push(Size {
            operation: name.clone(),
            rows,
            k,
        });
    }
    match args {
        [] => (),
        [flag, file] if flag == "--save" => {
            serde_json::to_writer_pretty(fs::File::create_new(file)?, &sizes)?;
        }
        [flag, file] if flag == "--baseline" => {
            let previous: Vec<Size> = serde_json::from_slice(&fs::read(file)?)?;
            let mut limits = BTreeMap::new();
            for size in &previous {
                ensure!(
                    limits.insert(&size.operation, size).is_none(),
                    "duplicate baseline operation"
                );
            }
            for size in sizes {
                let name = size.operation;
                let old = limits
                    .remove(&name)
                    .with_context(|| format!("extra operation {name}"))?;
                ensure!(
                    size.rows <= old.rows,
                    "{name} rows exceed baseline {}",
                    old.rows
                );
                ensure!(size.k <= old.k, "{name} k exceeds baseline {}", old.k);
            }
            if let Some(name) = limits.keys().next() {
                bail!("missing operation {name}");
            }
        }
        _ => bail!("usage: noctium cost <artifacts> [--save <new-file> | --baseline <file>]"),
    }
    Ok(())
}

#[derive(Clone, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
struct RefusalSite {
    field: String,
    number: usize,
}

fn bare(step: &Instruction) -> &Instruction {
    match step {
        Instruction::Guarded { operation, .. } => operation,
        _ => step,
    }
}

fn refusal_slot(steps: &[Instruction], kind: PreparationRefusal) -> Option<u32> {
    use Instruction::*;
    let (last, prefix) = steps.split_last()?;
    let prior = |distance| prefix.get(prefix.len().checked_sub(distance)?).map(bare);
    match (kind, bare(last)) {
        (
            PreparationRefusal::DuplicateKey,
            Popeq {
                expression: noctium_runtime::Expr::Bool { value: false },
                ..
            },
        ) if matches!(prior(1), Some(Member)) => match prior(3)? {
            Index {
                slot, key: None, ..
            } => Some(*slot),
            _ => None,
        },
        (PreparationRefusal::MissingKey, Popeq { .. }) => match prior(1)? {
            Index {
                slot, key: Some(_), ..
            } => Some(*slot),
            _ => None,
        },
        (PreparationRefusal::EmptyList, ListHead { slot, .. }) => Some(*slot),
        (PreparationRefusal::CounterUnderflow, SubImmediate { .. }) => match prior(1)? {
            IndexPath { slot, .. } => Some(*slot),
            _ => None,
        },
        _ => None,
    }
}

fn refusal_site(
    plan: &Plan,
    step: &PreparationOperation,
    kind: PreparationRefusal,
) -> Option<RefusalSite> {
    let PreparationOperation::Step(index) = *step else {
        return None;
    };
    if kind == PreparationRefusal::WrongCaller {
        let steps = plan.operations[..=index].iter();
        let callers = steps.filter(|step| operation_name(step) == "requireContractCaller");
        return Some(RefusalSite {
            field: "caller".into(),
            number: callers.count(),
        });
    }
    let slot = refusal_slot(&plan.operations[..=index], kind)?;
    let number = (0..=index)
        .filter(|i| refusal_slot(&plan.operations[..=(*i)], kind).is_some())
        .count();
    Some(RefusalSite {
        field: plan.state.get(slot as usize)?.name.clone(),
        number,
    })
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
enum LedgerFailure {
    CounterOverflow,
    MissingSizeParent,
    MissingRemoveParent,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LedgerRefusal {
    kind: LedgerFailure,
    site: RefusalSite,
    #[serde(rename = "laterAssertions")]
    later_assertions: usize,
}

impl LedgerRefusal {
    fn slot(&self, steps: &[Instruction]) -> Option<u32> {
        use Instruction::*;
        let (last, prior) = steps.split_last()?;
        match (&self.kind, bare(last)) {
            (LedgerFailure::CounterOverflow, AddImmediate { .. }) => match bare(prior.last()?) {
                IndexPath { slot, .. } => Some(*slot),
                _ => None,
            },
            (LedgerFailure::MissingSizeParent, MapSize { slot, keys, .. }) if !keys.is_empty() => {
                Some(*slot)
            }
            (LedgerFailure::MissingRemoveParent, MapRemove { slot, keys }) if keys.len() > 1 => {
                Some(*slot)
            }
            _ => None,
        }
    }

    fn step(&self, plan: &Plan) -> Option<usize> {
        let mut sites = (0..plan.operations.len())
            .filter_map(|i| self.slot(&plan.operations[..=i]).map(|slot| (i, slot)));
        let (index, slot) = sites.nth(self.site.number.checked_sub(1)?)?;
        (plan.state.get(slot as usize)?.name == self.site.field).then_some(index)
    }
}

#[derive(Clone, Copy, Default)]
struct Scope {
    address: [u8; 32],
    caller: Option<ContractAddress>,
}

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct RecordedEvent {
    tag: u8,
    payload: Vec<u8>,
}

impl RecordedEvent {
    fn matches(&self, log: &onchain_runtime::ops::VersionedLogItem<noctium_runtime::Db>) -> bool {
        use base_crypto::fab::{Alignment, AlignmentAtom, ValueAtom};
        use onchain_runtime::state::StateValue;

        let StateValue::Cell(data) = &log.data else {
            return false;
        };
        log.version == 1
            && log.event_type as u8 == self.tag
            && data.alignment
                == Alignment::singleton(AlignmentAtom::Bytes {
                    length: self.payload.len() as u32,
                })
            && data.value.0 == [ValueAtom::from(self.payload.as_slice())]
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Call {
    #[serde(skip)]
    scope: Scope,
    #[serde(rename = "blockTimeSeconds")]
    block_time_seconds: Option<u64>,
    operation: String,
    contract: Option<String>,
    inputs: Fields,
    constructor: Option<Fields>,
    #[serde(default)]
    wallet: Fields,
    #[serde(default, rename = "walletCalls")]
    wallet_calls: Vec<Json>,
    #[serde(rename = "walletRule")]
    wallet_rule: Option<String>,
    #[serde(rename = "sourceReason")]
    source_reason: Option<String>,
    #[serde(rename = "laterRefusal")]
    later_refusal: Option<LaterRefusal>,
    #[serde(default, rename = "uncheckedWallet")]
    unchecked_wallet: bool,
    #[serde(default, rename = "walletAfter")]
    wallet_after: Fields,
    before: Fields,
    after: Fields,
    outputs: Fields,
    events: Option<Vec<RecordedEvent>>,
    #[serde(default, rename = "invalidPoint")]
    invalid_point: bool,
    refused: bool,
    #[serde(default, rename = "anyConstraint")]
    any_constraint: bool,
    #[serde(rename = "preparationRefusal")]
    preparation_refusal: Option<PreparationRefusal>,
    #[serde(rename = "ledgerRefusal")]
    ledger_refusal: Option<LedgerRefusal>,
    #[serde(rename = "refusalSite")]
    refusal_site: Option<RefusalSite>,
    changes: Option<Vec<dishonest::Change>>,
}

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Record {
    Call(Box<Call>),
    Deployment(deployment::Deployment),
}

impl Call {
    fn context(
        &self,
        state: onchain_runtime::state::ChargedState<noctium_runtime::Db>,
    ) -> onchain_runtime::context::QueryContext<noctium_runtime::Db> {
        let mut context = onchain_runtime::context::QueryContext::new(
            state,
            ContractAddress(HashOutput(self.scope.address)),
        );
        context.call_context.caller = self.scope.caller.map(PublicAddress::Contract);
        if let Some(seconds) = self.block_time_seconds {
            context.call_context.tblock = base_crypto::time::Timestamp::from_secs(seconds);
        }
        context
    }

    fn execution(
        &self,
        plan: &Plan,
        inputs: &Fields,
        state: &onchain_runtime::state::ChargedState<noctium_runtime::Db>,
    ) -> Result<noctium_runtime::Execution> {
        prepare_replay(
            plan,
            inputs,
            self.context(state.clone()),
            offline_parameters(),
            self.block_time_seconds.is_some(),
        )
    }

    /// Returns whether the source refused a call without a named preparation failure.
    fn refused_by_condition(&self) -> bool {
        self.refused && self.preparation_refusal.is_none() && !self.invalid_point
    }

    fn refused_call(
        &self,
        plan: &Plan,
        state: &onchain_runtime::state::ChargedState<noctium_runtime::Db>,
    ) -> Result<RefusedCall> {
        ensure!(self.refused_by_condition(), "the source decides first");
        prepare_refused(
            plan,
            &self.inputs,
            self.context(state.clone()),
            offline_parameters(),
            self.block_time_seconds.is_some(),
        )
    }

    fn wallet_call(&self) -> hosted::WalletCall<'_> {
        hosted::WalletCall {
            operation: &self.operation,
            inputs: &self.inputs,
            wallet: &self.wallet,
            wallet_after: &self.wallet_after,
            requests: &self.wallet_calls,
            rule: self.wallet_rule.as_deref(),
            reason: self.source_reason.as_deref(),
            refused: self.refused,
        }
    }

    fn check_refusal(&self) -> Result<()> {
        ensure!(self.refused, Failure::CircuitRefused);
        ensure!(self.outputs.is_empty(), Failure::RefusedOutputs);
        ensure!(self.before == self.after, "state after refusal");
        ensure!(
            self.wallet == self.wallet_after,
            "private state after refusal"
        );
        ensure!(self.changes.is_none(), "changes after refusal");
        Ok(())
    }
}

fn offline_parameters() -> &'static ledger::structure::LedgerParameters {
    &ledger::structure::INITIAL_PARAMETERS
}

fn prove_one(execution: &noctium_runtime::Execution, circuit: &CheckedCircuit) -> Result<()> {
    use futures::executor::block_on;
    use transient_crypto::{curve::Fr, proofs::PARAMS_VERIFIER};

    ensure!(
        execution.activity_schedule.iter().all(Option::is_none),
        "offline proof needs an unguarded call"
    );
    let preimage = &execution.preimage;
    let (commitment, _) = preimage
        .communications_commitment
        .context("missing commitment")?;
    let mut expected: Vec<_> = [preimage.binding_input, commitment]
        .into_iter()
        .chain(preimage.public_transcript_inputs.iter().copied())
        .collect();
    let parameters = noctium_runtime::circuit_keys::local_parameters()?;
    let (pk, vk) = block_on(circuit.keygen(&parameters))?;
    let (proof, statement, activity) =
        block_on(circuit.prove(rand::rngs::OsRng, &parameters, pk, preimage))?;
    ensure!(activity == execution.activity_schedule, "proof activity");
    ensure!(statement == expected, "proof statement");
    vk.verify(&PARAMS_VERIFIER, &proof, expected.iter().copied())?;
    expected[1] = expected[1] + Fr::from(1u64);
    match vk.verify(&PARAMS_VERIFIER, &proof, expected.into_iter()) {
        Ok(()) => bail!("accepted changed commitment"),
        Err(error) if error.to_string() == "Invalid outer proof" => (),
        Err(error) => return Err(error).context("unexpected changed commitment refusal"),
    }
    Ok(())
}

fn operation_name(step: &Instruction) -> &'static str {
    use Instruction::*;
    match step {
        Guarded { operation, .. } => operation_name(operation),
        Dup => "dup",
        Index { .. } => "index",
        Push { .. } => "push",
        Popeq { .. } => "popeq",
        Insert { .. } => "insert",
        New => "new",
        Member => "member",
        IndexPath { .. } => "indexPath",
        PushFields { .. } => "pushFields",
        PopeqFields { .. } => "popeqFields",
        MapSize { .. } => "mapSize",
        MapIsEmpty { .. } => "mapIsEmpty",
        MapRemove { .. } => "mapRemove",
        AddImmediate { .. } => "addImmediate",
        SubImmediate { .. } => "subImmediate",
        CounterLessThan { .. } => "counterLessThan",
        CounterRaiseTo { .. } => "counterRaiseTo",
        CounterLowerTo { .. } => "counterLowerTo",
        ListLength { .. } => "listLength",
        ListHead { .. } => "listHead",
        ListPushFront { .. } => "listPushFront",
        ListPopFront { .. } => "listPopFront",
        ListReset { .. } => "listReset",
        EmitEvent { .. } => "emitEvent",
        BlockTimeCompare { .. } => "blockTimeCompare",
        ReadContractAddress { .. } => "readContractAddress",
        RequireContractCaller { .. } => "requireContractCaller",
        ClaimContractCall { .. } => "claimContractCall",
        _ => "unsupported",
    }
}

fn input_failure(error: &anyhow::Error) -> anyhow::Error {
    let failure = if error.is::<noctium_runtime::OutputEvaluation>() {
        Failure::Returns
    } else {
        Failure::Inputs
    };
    anyhow::anyhow!(size_or(error, &failure.to_string()))
}

/// Returns the name of the preparation step that an error comes from.
fn stopped_at(plan: &Plan, error: &anyhow::Error) -> String {
    match error.downcast_ref::<PreparationOperation>() {
        Some(step @ PreparationOperation::Step(index)) => {
            format!("{step} {}", operation_name(&plan.operations[*index]))
        }
        Some(stage) => stage.to_string(),
        None => PreparationOperation::Finalization.to_string(),
    }
}

fn refused_early(
    call: &Call,
    plan: &Plan,
    error: &anyhow::Error,
    inputs: Option<&anyhow::Error>,
) -> Result<()> {
    if call.invalid_point || call.wallet_rule.is_some() {
        let expected = |e: &anyhow::Error| {
            if call.invalid_point {
                hash::point::invalid_coordinates(e)
            } else {
                e.root_cause().to_string() == "helper assertion failed"
            }
        };
        ensure!(
            expected(error) && inputs.is_none_or(expected),
            "unexpected preparation refusal"
        );
        call.check_refusal()?;
        return Ok(());
    }
    if let Some(error) = inputs {
        bail!(input_failure(error));
    }
    let reason = error.downcast_ref::<PreparationRefusal>().copied();
    let site = reason.and_then(|kind| refusal_site(plan, error.downcast_ref()?, kind));
    if call.refused
        && reason.is_some()
        && reason == call.preparation_refusal
        && site.is_some()
        && site == call.refusal_site
    {
        call.check_refusal()?;
        return Ok(());
    }
    let operation = stopped_at(plan, error);
    if let Some(reason) = reason {
        if call.refused && call.preparation_refusal.is_none() {
            let help = match reason {
                PreparationRefusal::MissingKey => "Check membership before the read.",
                PreparationRefusal::DuplicateKey => {
                    "Check membership and guard the insert with `when boolNot(known)`."
                }
                PreparationRefusal::EmptyList => "Guard the head read with a nonempty list check.",
                PreparationRefusal::CounterUnderflow => {
                    "Guard the decrement with a sufficient balance check."
                }
                PreparationRefusal::WrongCaller => "Check the caller before the other rules.",
            };
            bail!(
                "preparation failed: {operation}: {reason} (source mismatch). The source stopped at an earlier assertion. {help}"
            );
        }
        bail!("preparation failed: {operation}: {reason} (source mismatch)");
    }
    if let Some(range) = error.downcast_ref::<noctium_runtime::CastRange>() {
        bail!(
            "preparation failed: {operation}: {}",
            failure::cast_range(range)
        );
    }
    if error.is::<noctium_runtime::UnsignedUnderflow>() {
        bail!(
            "preparation failed: {operation}: {} (source mismatch)",
            noctium_runtime::UnsignedUnderflow
        );
    }
    if let Some(size) = error.downcast_ref::<noctium_runtime::OversizedCell>() {
        bail!("preparation failed: {operation}: {size}");
    }
    let reason = match error.downcast_ref::<&'static str>() {
        Some(fixed) => format!(": {fixed}"),
        None => String::new(),
    };
    bail!(
        "preparation failed: {operation}{reason}. Check the arguments and starting state for this step."
    );
}

enum Replayed {
    Accepted(Box<noctium_runtime::Execution>),
    RefusedByCircuit {
        message: Option<String>,
        alone: Option<Alone>,
    },
    RefusedEarly,
    RefusedByLedger,
}

impl Replayed {
    /// Notes the operation of a refused call, and its assertion if every other one was true.
    fn note_alone(&self, name: &str, entries: &mut RefusedAlone) {
        if let Self::RefusedByCircuit {
            message: Some(message),
            alone,
        } = self
        {
            let messages = entries.entry(name.into()).or_default();
            if let Some(alone) = alone {
                let known = messages.entry(message.clone()).or_insert(*alone);
                *known = (*known).min(*alone);
            }
        }
    }

    fn accepted(self) -> Option<noctium_runtime::Execution> {
        match self {
            Self::Accepted(execution) => Some(*execution),
            Self::RefusedByCircuit { .. } | Self::RefusedEarly | Self::RefusedByLedger => None,
        }
    }
}

fn at_site(error: anyhow::Error, site: Option<(&str, u64, u64)>) -> anyhow::Error {
    match site {
        Some((file, line, column)) => anyhow::anyhow!("{error} at {file}:{line}:{column}"),
        None => error,
    }
}

/// Refuses a call that the ledger does not stop at the recorded source operation.
fn judge_ledger_refusal(
    call: &Call,
    expected: &LedgerRefusal,
    (plan, circuit): (&Plan, &CheckedCircuit),
    before: &onchain_runtime::state::ChargedState<noctium_runtime::Db>,
) -> Result<Replayed> {
    ensure!(
        call.refused_by_condition() && call.refusal_site.is_none(),
        "conflicting ledger refusal"
    );
    let refused = match expected.step(plan) {
        Some(index) => ledger_refuses(
            plan,
            &call.inputs,
            call.context(before.clone()),
            offline_parameters(),
            call.block_time_seconds.is_some(),
            LedgerStep {
                index,
                later_assertions: expected.later_assertions,
            },
        )
        .map_err(|error| {
            let place = match error.downcast_ref::<FailedAssertion>() {
                Some(assertion) => assertion.to_string(),
                None => stopped_at(plan, &error),
            };
            let cause = failure::cause(&error).map_or(String::new(), |text| format!(": {text}"));
            anyhow::anyhow!("preparation failed before the recorded ledger refusal: {place}{cause}")
        })?,
        None => false,
    };
    ensure!(
        refused,
        "ledger did not refuse at the recorded source operation"
    );
    circuit::enough_values(circuit, call_values(plan, &call.inputs)?)?;
    call.check_refusal()?;
    Ok(Replayed::RefusedByLedger)
}

/// Checks the circuit against a call that the source refused.
fn judge_refused(
    call: &Call,
    plan: &Plan,
    circuit: &CheckedCircuit,
    before: &onchain_runtime::state::ChargedState<noctium_runtime::Db>,
) -> Result<Replayed> {
    let refused = match call.refused_call(plan, before) {
        Ok(refused) => refused,
        Err(error) => {
            let inputs = environment(plan, &call.inputs)
                .err()
                .filter(|error| !error.is::<noctium_runtime::OutputEvaluation>());
            if call.stops_at_the_recorded_cause(plan, before, &error) {
                call.check_refusal()?;
                return Ok(Replayed::RefusedEarly);
            }
            refused_early(call, plan, &error, inputs.as_ref())?;
            return Ok(Replayed::RefusedEarly);
        }
    };
    let judged = || refused.judge(circuit);
    let rejected = circuit::refuses(circuit, refused.values(), judged, call.any_constraint)?;
    ensure!(rejected, Failure::CircuitAccepted);
    ensure!(
        call.any_constraint || refused.fails_an_assertion(),
        "{} The circuit stopped at a check that the compiler adds, such as the range of a cast, not at an assertion.",
        Failure::DirectCheck
    );
    call.check_refusal()
        .map_err(|error| at_site(error, refused.assertion_site()))?;
    let message = refused.assertion_message().map(str::to_owned);
    Ok(Replayed::RefusedByCircuit {
        message,
        alone: refused.fails_one_assertion().then(|| {
            if refused.replaced_like_an_assertion() {
                Alone::CastFailed
            } else {
                Alone::Judged
            }
        }),
    })
}

fn replay(call: &Call, plan: &Plan, circuit: &CheckedCircuit) -> Result<Replayed> {
    let before = replay_state(plan, &call.before).context("starting state")?;
    if let Some(args) = &call.constructor {
        let deployed = construct_state(plan, args).context("constructor arguments")?;
        ensure!(before.get_ref() == deployed.get_ref(), "constructor state");
    }
    if let Some(expected) = &call.ledger_refusal {
        return judge_ledger_refusal(call, expected, (plan, circuit), &before);
    }
    if call.refused_by_condition() {
        return judge_refused(call, plan, circuit, &before);
    }
    let env = environment(plan, &call.inputs);
    let execution = match call.execution(plan, &call.inputs, &before) {
        Ok(execution) => {
            ensure!(!call.invalid_point, "expected invalid point");
            execution
        }
        Err(error) => {
            refused_early(call, plan, &error, env.as_ref().err())?;
            return Ok(Replayed::RefusedEarly);
        }
    };
    ensure!(
        call.preparation_refusal.is_none() && call.refusal_site.is_none(),
        "source preparation refusal mismatch. The source stops before the circuit, but the compiled plan continues. Rebuild and report a repeated mismatch."
    );
    let env = env.map_err(|error| input_failure(&error))?;
    let preimage = &execution.preimage;
    let values = (
        preimage.public_transcript_outputs.len(),
        preimage.private_transcript.len(),
    );
    let judged = || preimage.check(circuit.as_ir()).map(|_| ());
    if circuit::refuses(circuit, values, judged, call.any_constraint)? {
        bail!(at_site(
            Failure::CircuitRefused.into(),
            execution.assertion_site()
        ));
    }
    check(&execution, circuit).context(Failure::ExecutionCheck)?;
    let mut outputs = execution.returns_json();
    for output in &plan.circuit.outputs {
        outputs.insert(
            output.name.clone(),
            env.get(&output.name)
                .context(Failure::MissingOutput)?
                .public_json(),
        );
    }
    ensure!(outputs == call.outputs, Failure::WrongOutput);
    let after = replay_state(plan, &call.after).context(Failure::DecodeState)?;
    ensure!(
        execution.after.state.get_ref() == after.get_ref(),
        Failure::WrongState
    );
    if let Some(events) = &call.events {
        ensure!(
            events.len() == execution.logs.len()
                && events
                    .iter()
                    .zip(&execution.logs)
                    .all(|(event, log)| event.matches(log)),
            Failure::WrongEvents
        );
    }
    Ok(Replayed::Accepted(Box::new(execution)))
}

thread_local! {
    static PHASE: Cell<(&'static str, usize)> = const { Cell::new(("argument parsing", 0)) };
}

fn run() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args == ["test-hash"] || args == ["test-point"] {
        return hash::run(args == ["test-point"]);
    }
    let [command, dir, rest @ ..] = args.as_slice() else {
        bail!(Failure::Usage)
    };
    let prove = command == "prove-one";
    let summary = rest == ["--summary"];
    let transcripts = rest == ["--transcripts"];
    ensure!(
        match command.as_str() {
            "compare-sizes" => rest.len() == 1,
            "cost" =>
                rest.is_empty()
                    || matches!(rest, [flag, _] if flag == "--save" || flag == "--baseline"),
            "check-replay" | "check-tests" | "replay-pairs" | "prove-one" => rest.is_empty(),
            "replay" => rest.is_empty() || summary || transcripts,
            _ => false,
        },
        Failure::Usage
    );
    let mut limits = BTreeSet::new();
    PHASE.set(("loading build files", 0));
    let ops = operations(Path::new(dir), &mut limits).map_err(|error| {
        anyhow::anyhow!(
            "Build files: {error}. Recompile into a new directory and use files from one build."
        )
    })?;
    if command == "compare-sizes" {
        PHASE.set(("circuit sizes", 0));
        return compare_sizes(&ops, Path::new(&rest[0]));
    }
    if command == "cost" {
        PHASE.set(("cost comparison", 0));
        return cost(&ops, rest);
    }
    let pair_only: BTreeSet<_> = limits
        .iter()
        .filter(|limit| pair::only_in_pairs(limit))
        .filter_map(|limit| limit.split_once(": "))
        .map(|(name, _)| name.to_string())
        .collect();
    if ["replay", "check-tests", "replay-pairs"].contains(&command.as_str()) {
        limits.retain(|limit| !pair::only_in_pairs(limit));
    }
    ensure!(
        limits.is_empty(),
        "unsupported native replay: {}",
        limits.into_iter().collect::<Vec<_>>().join(", ")
    );
    dishonest::check_transcript_diagnostic()?;
    match command.as_str() {
        "check-replay" | "check-tests" => Ok(()),
        "replay-pairs" => pair::run(&ops),
        "replay" if transcripts => print_transcripts(&ops),
        _ => replay_calls(&ops, &pair_only, prove, summary),
    }
}

fn owner(name: &str) -> Option<&str> {
    name.rsplit_once('.').map(|(contract, _)| contract)
}

fn find_operation<'a>(ops: &'a Operations, call: &Call) -> Result<(&'a String, &'a Operation)> {
    let mut matches = ops.iter().filter(|(name, op)| {
        let contract = call.contract.as_deref();
        op.plan.entrypoint == call.operation && contract.is_none_or(|c| owner(name) == Some(c))
    });
    let found = matches.next().context("unknown operation")?;
    ensure!(matches.next().is_none(), "ambiguous operation");
    Ok(found)
}

fn check_wallet(call: &Call, operation: &Operation, address: &str, index: usize) -> Result<()> {
    let Some(host) = &operation.witness else {
        ensure!(
            call.wallet == call.wallet_after
                && call.wallet_calls.is_empty()
                && call.wallet_rule.is_none()
                && !call.unchecked_wallet,
            "unexpected private state change"
        );
        return Ok(());
    };
    let judged = || -> Result<(), hosted::Stopped> {
        let mismatch = hosted::WitnessFailure::WitnessCompletion;
        if call.wallet_rule.is_some() && (call.preparation_refusal.is_some() || call.invalid_point)
        {
            return Err(mismatch.into());
        }
        host.check(&call.wallet_call(), index, address)?;
        if call.wallet_rule.is_some() {
            call.check_refusal().map_err(|_| mismatch)?;
        }
        Ok(())
    };
    Ok(judged()?)
}

fn read_calls() -> Result<Vec<Record>> {
    serde_json::from_reader(io::stdin().lock()).map_err(|error| {
        use serde_json::error::Category::*;
        let issue = match error.classify() {
            Syntax => "invalid JSON",
            Data => "wrong call fields or types",
            Eof => "incomplete JSON",
            Io => "read failed",
        };
        anyhow::anyhow!(
            "Replay input at line {}, column {}: {issue}. Send a JSON array of calls.",
            error.line(),
            error.column()
        )
    })
}

/// Prints what the ledger gets from each row, null for a refusal, or why it was not judged.
fn print_transcripts(ops: &Operations) -> Result<()> {
    PHASE.set(("reading test calls", 0));
    let records = read_calls()?;
    ensure!(!records.is_empty(), "empty replay");
    let mut rows = Vec::new();
    for (index, record) in records.iter().enumerate() {
        PHASE.set(("replay", index + 1));
        rows.push(match judged_program(ops, record, index + 1) {
            Ok(execution) => match execution {
                Some(execution) => what_the_ledger_gets(&execution)?,
                None => Json::Null,
            },
            Err(error) => serde_json::json!({ "failed": refusal_reason(&error).to_string() }),
        });
    }
    println!("{}", serde_json::to_string(&rows)?);
    Ok(())
}

/// Returns the type of a result as Midnight aligns it, or refuses a type without a name here.
fn aligned_type(value: &noctium_runtime::Value) -> Result<String> {
    use noctium_runtime::Value;
    Ok(match value {
        Value::Native(_) => "field".to_owned(),
        Value::Bool(_) => "Bytes 1".to_owned(),
        Value::UInt { maximum, .. } => format!("Bytes {}", maximum.bits().div_ceil(8)),
        Value::Bytes(bytes) => format!("Bytes {}", bytes.len()),
        Value::OpaqueBytes(_)
        | Value::BinaryKey(_)
        | Value::OpaqueString(_)
        | Value::JubjubScalar(_)
        | Value::JubjubPoint(_)
        | Value::Foreign(_) => bail!("a result of this type has no name in the comparison"),
    })
}

/// Returns the public operations, the result with its types and the decoded events of a call.
fn what_the_ledger_gets(execution: &noctium_runtime::Execution) -> Result<Json> {
    let mut types = Vec::new();
    for (_, value) in execution.returns() {
        types.push(aligned_type(value)?);
    }
    Ok(serde_json::json!({
        "program": execution.program,
        "types": types,
        "output": execution.call_output()?,
        "events": execution.logs,
    }))
}

/// Judges one row and returns the execution of an accepted call.
fn judged_program(
    ops: &Operations,
    record: &Record,
    row: usize,
) -> Result<Option<noctium_runtime::Execution>> {
    let call = match record {
        Record::Call(call) => call,
        Record::Deployment(deployment) => {
            deployment.check(ops, row)?;
            return Ok(None);
        }
    };
    ensure!(
        call.changes.is_none(),
        "changed values have no transcript here"
    );
    let (_, operation) = find_operation(ops, call)?;
    check_wallet(call, operation, &"0".repeat(64), row)?;
    Ok(replay(call, &operation.plan, &operation.circuit)?.accepted())
}

fn print_counts(records: usize, deployed: usize, deployments: usize, before_circuit: usize) {
    if deployed > 0 {
        println!("PASS native constructor replay ({deployed} accepted)");
    }
    if deployments > 0 {
        println!("PASS native constructor replay ({deployments} refused)");
    }
    println!(
        "PASS compiled circuit replay ({} calls). No proof or ledger run.",
        records - deployed - deployments - before_circuit
    );
    if before_circuit > 0 {
        println!("{before_circuit} calls refused before the circuit by ledger rules.");
    }
}

fn replay_calls(
    ops: &Operations,
    pair_only: &BTreeSet<String>,
    prove: bool,
    summary: bool,
) -> Result<()> {
    PHASE.set(("reading test calls", 0));
    let calls = read_calls()?;
    ensure!(!calls.is_empty(), "empty replay");
    ensure!(!prove || calls.len() == 1, "expected one call");
    let mut tallies = BTreeMap::new();
    let mut refused_alone = RefusedAlone::new();
    let mut deployed = 0;
    let mut deployments = 0;
    let mut early = BTreeSet::new();
    let mut accepted = BTreeSet::new();
    let (mut before_circuit, mut refused_by_host, mut refused_by_ledger) = (0, 0, 0);
    for (index, record) in calls.iter().enumerate() {
        PHASE.set(("replay", index + 1));
        let call = match record {
            Record::Call(call) => call,
            Record::Deployment(row) => {
                ensure!(!prove, "cannot prove a deployment");
                let checked = row.check(ops, index + 1);
                if checked.map_err(|error| anyhow::anyhow!(refusal_reason(&error)))? {
                    deployed += 1;
                } else {
                    deployments += 1;
                }
                continue;
            }
        };
        let index = index - deployed;
        PHASE.set(("replay", index + 1));
        let (name, operation) = find_operation(ops, call)
            .map_err(|error| anyhow::anyhow!("call {} {error}", index + 1))?;
        ensure!(
            !pair_only.contains(name),
            "call {} {name} runs only in a pair, use callPair or refusePair",
            index + 1
        );
        let Operation {
            plan,
            circuit,
            circuit_sha256,
            ..
        } = operation;
        check_wallet(call, operation, &"0".repeat(64), index + 1)
            .map_err(|error| anyhow::anyhow!("call {} {name}: {error}", index + 1))?;
        let replayed = replay(call, plan, circuit).map_err(|error| {
            anyhow::anyhow!("call {} {name}: {}", index + 1, refusal_reason(&error))
        })?;
        if prove {
            ensure!(call.changes.is_none(), "prove-one takes no changes");
            PHASE.set(("proof", index + 1));
            let execution = replayed.accepted().context("cannot prove a refused call")?;
            prove_one(&execution, circuit)?;
            println!(
                "PASS offline proof {name} k={} verified, changed commitment rejected, circuit sha256={circuit_sha256}",
                circuit.k()
            );
            return Ok(());
        }
        replayed.note_alone(name, &mut refused_alone);
        refused_by_host += usize::from(matches!(replayed, Replayed::RefusedEarly));
        refused_by_ledger += usize::from(matches!(replayed, Replayed::RefusedByLedger));
        if call.ledger_refusal.is_some() || call.preparation_refusal.is_some() {
            early.insert(name);
            before_circuit += 1;
        } else if !call.refused {
            accepted.insert(name);
        }
        if let Some(changes) = &call.changes {
            let tally = tallies.entry(name.clone()).or_default();
            if let Err(error) = dishonest::check(call, changes, plan, circuit, tally) {
                bail!("call {} {name}: changed values: {error}", index + 1);
            }
        }
    }
    PHASE.set(("reporting results", 0));
    print_counts(calls.len(), deployed, deployments, before_circuit);
    for name in early.difference(&accepted) {
        println!("{name}: no accepted call, circuit not checked for these refusals.");
    }
    if !tallies.is_empty()
        || summary
        || calls
            .iter()
            .all(|row| !matches!(row, Record::Call(call) if !call.refused))
    {
        for name in pair_only {
            println!("{name}: runs only in a pair, not checked here");
        }
        let alone = ops.keys().filter(|name| !pair_only.contains(*name));
        dishonest::report(alone, &tallies)?;
        if summary {
            let summary = Summary {
                refused_by_host,
                refused_by_ledger,
                changed_values: &tallies,
                refused_alone: &refused_alone,
            };
            eprintln!("{}", serde_json::to_string(&summary)?);
        }
    }
    Ok(())
}

fn main() {
    std::panic::set_hook(Box::new(|_| {
        let (phase, index) = PHASE.get();
        let site = if index == 0 {
            String::new()
        } else {
            format!(" at call {index}")
        };
        println!(
            "Runner stopped during {phase}{site}. Save the test and report the phase and runner version."
        );
    }));
    if let Err(error) = run() {
        println!("{error}");
        std::process::exit(1);
    }
}
