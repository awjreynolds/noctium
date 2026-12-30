use anyhow::{Context, Result, bail, ensure};
use noctium_runtime::{
    CheckedCircuit, CompilerRecord, Instruction, Plan, PreparationOperation, PreparationRefusal,
    check, construct_state, environment, prepare_replay, refusal_reason, replay_state, size_or,
    zkir,
};
use serde::{Deserialize, Serialize};
use serde_json::Value as Json;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs, io,
    path::Path,
};
use transient_crypto::proofs::Zkir;

#[path = "noctium-replay/dishonest.rs"]
mod dishonest;
#[path = "noctium-replay/hosted.rs"]
mod hosted;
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
        let control: Json = serde_json::from_slice(&fs::read(dir.join(file))?)?;
        Ok(Some(Self::new(control, name, op, circuit)?))
    }
}

fn replay_limits(plan: &Json) -> BTreeSet<String> {
    let mut limits = BTreeSet::new();
    fn rows(value: &Json) -> impl Iterator<Item = &Json> {
        value.as_array().into_iter().flatten()
    }
    for state in rows(&plan["state"]) {
        let kind = &state["kind"];
        if kind["cell"].is_string() || kind["map"].is_array() {
            continue;
        }
        let schema = kind.get("tree").unwrap_or(kind);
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
                | "listLength"
                | "listHead"
                | "listPushFront"
                | "listPopFront"
                | "listReset"
                | "counterLessThan"
                | "counterRaiseTo"
                | "counterLowerTo"
                | "emitEvent"
                | "blockTimeCompare"
        ) {
            limits.insert(format!("operation {op}"));
        }
    }
    let constructor = &plan["constructor"];
    for action in rows(&constructor["actions"]) {
        let kind = action["kind"].as_str().unwrap_or("unknown");
        let name = action["effect"]["op"].as_str().unwrap_or(kind);
        if kind == "step" && matches!(name, "pushFront" | "insert" | "require") {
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
    limits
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
fn replay_accepts_ordered_scalar_pushes_and_inserts_but_reports_unknown_steps() {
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

#[cfg(test)]
fn small_circuit(rows: &[Json]) -> CheckedCircuit {
    let relation = serde_json::json!({
        "version": noctium_runtime::profile::zkir_version(),
        "inputs": [], "outputs": [], "do_communications_commitment": false,
        "instructions": rows
    });
    noctium_runtime::load_circuit(relation.to_string().as_bytes()).unwrap()
}

#[cfg(test)]
fn small_preimage(private: u64) -> transient_crypto::proofs::ProofPreimage {
    transient_crypto::proofs::ProofPreimage {
        inputs: vec![],
        private_transcript: vec![private.into()],
        public_transcript_inputs: vec![],
        public_transcript_outputs: vec![],
        binding_input: 0.into(),
        communications_commitment: None,
        key_location: transient_crypto::proofs::KeyLocation(std::borrow::Cow::Borrowed("small")),
        inner_proofs: vec![],
    }
}

#[test]
fn a_circuit_that_reads_more_values_than_the_call_has_is_refused() {
    let circuit = |guard: Json| {
        small_circuit(&[
            serde_json::json!({"op":"private_input","type":"Scalar<BLS12-381>","guard":null,"output":"%flag"}),
            serde_json::json!({"op":"public_input","type":"Scalar<BLS12-381>","guard":guard,"output":"%read"}),
            serde_json::json!({"op":"output","vals":[]}),
        ])
    };
    let preimage = small_preimage(0);
    assert!(enough_values(&circuit("%flag".into()), &preimage).is_ok());
    let refusal = enough_values(&circuit(Json::Null), &preimage).unwrap_err();
    assert_eq!(
        refusal.to_string(),
        "the circuit reads more ledger values than the call has"
    );
}

#[test]
fn only_a_failed_constraint_counts_as_the_refusal_of_a_refused_call() {
    let input = serde_json::json!({"op":"private_input","type":"Scalar<BLS12-381>","guard":null,"output":"%x"});
    let end = serde_json::json!({"op":"output","vals":[]});
    let failing = |row: Json, value: u64| {
        small_preimage(value)
            .check(small_circuit(&[input.clone(), row, end.clone()]).as_ir())
            .unwrap_err()
    };
    for (row, value) in [
        (
            serde_json::json!({"op":"constrain_bits","val":"%x","bits":8}),
            256,
        ),
        (
            serde_json::json!({"op":"constrain_eq","a":"%x","b":"0x01"}),
            2,
        ),
        (
            serde_json::json!({"op":"constrain_to_boolean","val":"%x"}),
            2,
        ),
        (serde_json::json!({"op":"inv","a":"%x","output":"%y"}), 0),
    ] {
        let error = failing(row, value);
        assert!(constraint_failed(&error, true), "{error}");
        assert!(!constraint_failed(&error, false), "{error}");
    }
    let assertion = failing(serde_json::json!({"op":"assert","cond":"%x"}), 0);
    assert!(constraint_failed(&assertion, true) && constraint_failed(&assertion, false));
    let statement = failing(
        serde_json::json!({"op":"impact","guard":"0x01","inputs":["%x"]}),
        3,
    );
    assert!(!constraint_failed(&statement, true), "{statement}");
}

fn operations(dir: &Path, limits: &mut BTreeSet<String>) -> Result<Operations> {
    let bytes = fs::read(dir.join("noctium.json"))?;
    let metadata: Json = serde_json::from_slice(&bytes)?;
    let mut inventory = BTreeSet::new();
    for row in metadata["artifacts"].as_array().context("inventory")? {
        if row["role"] == "ledger" {
            ensure!(
                inventory.insert(row["file"].as_str().context("file")?),
                "duplicate artifact"
            );
        }
    }
    let mut operations = Operations::new();
    for contract in metadata["contracts"].as_array().context("contracts")? {
        let name = contract["name"].as_str().context("contract name")?;
        for entry in contract["entrypoints"].as_array().context("entrypoints")? {
            let op = entry["name"].as_str().context("operation")?;
            let mut read = |key: &str| -> Result<Vec<u8>> {
                let file = entry[key].as_str().context("artifact name")?;
                ensure!(
                    Path::new(file).file_name() == Some(file.as_ref()),
                    "artifact path"
                );
                ensure!(inventory.remove(file), "missing artifact");
                Ok(fs::read(dir.join(file))?)
            };
            let plan = read("nativePlanFile")?;
            let identity: Json = serde_json::from_slice(&plan)?;
            ensure!(
                identity["contractName"] == name
                    && identity["entrypoint"] == op
                    && identity["nativeCircuitFile"] == entry["nativeCircuitFile"],
                "plan identity"
            );
            let circuit = read("nativeCircuitFile")?;
            let witness = hosted::Hosted::load(dir, &metadata, name, op, &circuit)?;
            let record = CompilerRecord::from_metadata(&bytes, name, op)?;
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
            ensure!(
                operations
                    .insert(format!("{name}.{op}"), operation)
                    .is_none(),
                "duplicate operation"
            );
        }
    }
    ensure!(inventory.is_empty(), "extra artifact");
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

#[derive(Deserialize, PartialEq)]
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
#[serde(deny_unknown_fields)]
struct Call {
    #[serde(rename = "blockTimeSeconds")]
    block_time_seconds: Option<u64>,
    operation: String,
    inputs: Fields,
    constructor: Option<Fields>,
    #[serde(default)]
    wallet: Fields,
    #[serde(default, rename = "walletAfter")]
    wallet_after: Fields,
    before: Fields,
    after: Fields,
    outputs: Fields,
    refused: bool,
    #[serde(rename = "preparationRefusal")]
    preparation_refusal: Option<PreparationRefusal>,
    #[serde(rename = "refusalSite")]
    refusal_site: Option<RefusalSite>,
    changes: Option<Vec<dishonest::Change>>,
}

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Record {
    Call(Box<Call>),
    Refusal {
        #[serde(rename = "refusedDeployment")]
        refused_deployment: String,
        constructor: Fields,
    },
}

impl Call {
    fn context(
        &self,
        state: onchain_runtime::state::ChargedState<noctium_runtime::Db>,
    ) -> onchain_runtime::context::QueryContext<noctium_runtime::Db> {
        let mut context = onchain_runtime::context::QueryContext::new(state, Default::default());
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

    fn check_refusal(&self) -> Result<()> {
        ensure!(self.refused, "refusal");
        ensure!(self.outputs.is_empty(), "outputs");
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

fn enough_values(
    circuit: &CheckedCircuit,
    preimage: &transient_crypto::proofs::ProofPreimage,
) -> Result<()> {
    let (mut public, mut private) = (0, 0);
    for instruction in circuit.instructions.iter() {
        match instruction {
            zkir::Instruction::PublicInput {
                guard: None, val_t, ..
            } => public += val_t.encoded_len(),
            zkir::Instruction::PrivateInput {
                guard: None, val_t, ..
            } => private += val_t.encoded_len(),
            _ => (),
        }
    }
    ensure!(
        public <= preimage.public_transcript_outputs.len(),
        "the circuit reads more ledger values than the call has"
    );
    ensure!(
        private <= preimage.private_transcript.len(),
        "the circuit reads more private values than the call has"
    );
    Ok(())
}

fn constraint_failed(error: &anyhow::Error, refused: bool) -> bool {
    error.chain().map(ToString::to_string).any(|text| {
        text == "Failed direct assertion"
            || refused
                && [
                    "Bit bound failed",
                    "Equality constraint failed",
                    "cannot invert zero",
                    "Expected boolean, found",
                ]
                .iter()
                .any(|constraint| text.starts_with(constraint))
    })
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
        CounterRaiseTo { .. } => "counterRaiseTo",
        CounterLowerTo { .. } => "counterLowerTo",
        CounterLessThan { .. } => "counterLessThan",
        ListLength { .. } => "listLength",
        ListHead { .. } => "listHead",
        ListPushFront { .. } => "listPushFront",
        ListPopFront { .. } => "listPopFront",
        ListReset { .. } => "listReset",
        EmitEvent { .. } => "emitEvent",
        BlockTimeCompare { .. } => "blockTimeCompare",
        _ => "unsupported",
    }
}

fn replay(
    call: &Call,
    plan: &Plan,
    circuit: &CheckedCircuit,
) -> Result<Option<noctium_runtime::Execution>> {
    let before = replay_state(plan, &call.before).context("starting state")?;
    if let Some(args) = &call.constructor {
        let deployed = construct_state(plan, args).context("constructor arguments")?;
        ensure!(before.get_ref() == deployed.get_ref(), "constructor state");
    }
    let env = environment(plan, &call.inputs).context("inputs")?;
    let execution = match call.execution(plan, &call.inputs, &before) {
        Ok(execution) => execution,
        Err(error) => {
            let reason = error.downcast_ref::<PreparationRefusal>().copied();
            let site = reason.and_then(|kind| refusal_site(plan, error.downcast_ref()?, kind));
            if call.refused
                && reason.is_some()
                && reason == call.preparation_refusal
                && site.is_some()
                && site == call.refusal_site
            {
                call.check_refusal()?;
                return Ok(None);
            }
            let operation = match error.downcast_ref::<PreparationOperation>() {
                Some(step @ PreparationOperation::Step(index)) => {
                    format!("{step} {}", operation_name(&plan.operations[*index]))
                }
                Some(stage) => stage.to_string(),
                None => PreparationOperation::Finalization.to_string(),
            };
            if let Some(reason) = reason {
                if call.refused && call.preparation_refusal.is_none() {
                    let help = match reason {
                        PreparationRefusal::MissingKey => {
                            "Guard the read with `when known` after checking membership."
                        }
                        PreparationRefusal::DuplicateKey => {
                            "Check membership and guard the insert with `when boolNot(known)`."
                        }
                        PreparationRefusal::EmptyList => {
                            "Guard the head read with a nonempty list check."
                        }
                        PreparationRefusal::CounterUnderflow => {
                            "Guard the decrement with a sufficient balance check."
                        }
                    };
                    bail!(
                        "preparation failed: {operation}: {reason} (source mismatch). The source stopped at an earlier assertion. {help}"
                    );
                }
                bail!("preparation failed: {operation}: {reason} (source mismatch)");
            }
            if let Some(guard) = error.downcast_ref::<noctium_runtime::SubtractionGuard>() {
                bail!(
                    "preparation failed: {operation}: unsigned subtraction underflow. Guard the write with `{}`.",
                    guard.0
                );
            }
            if error
                .chain()
                .any(|e| e.to_string() == "unsigned subtraction underflow")
            {
                bail!(
                    "preparation failed: {operation}: unsigned subtraction underflow. Guard sub(a, b) with `when b <= a`."
                );
            }
            bail!(
                "preparation failed: {operation}: {}",
                size_or(&error, "unknown preparation fault")
            );
        }
    };
    ensure!(
        call.preparation_refusal.is_none() && call.refusal_site.is_none(),
        "source preparation refusal mismatch"
    );
    enough_values(circuit, &execution.preimage)?;
    if let Err(error) = execution.preimage.check(circuit.as_ir()) {
        ensure!(constraint_failed(&error, call.refused), "preimage");
        call.check_refusal()?;
        return Ok(None);
    }
    check(&execution, circuit).context("preimage")?;
    ensure!(!call.refused, "refusal");
    let mut outputs = execution.returns_json();
    for output in &plan.circuit.outputs {
        outputs.insert(
            output.name.clone(),
            env.get(&output.name).context("outputs")?.public_json(),
        );
    }
    ensure!(outputs == call.outputs, "outputs");
    let after = replay_state(plan, &call.after).context("state after call")?;
    ensure!(
        execution.after.state.get_ref() == after.get_ref(),
        "state after call"
    );
    Ok(Some(execution))
}

fn refuse_deployment(
    ops: &Operations,
    contract: &str,
    constructor: &Fields,
    number: usize,
) -> Result<()> {
    let mut plans = ops
        .iter()
        .filter(|(name, _)| {
            name.rsplit_once('.')
                .is_some_and(|(owner, _)| owner == contract)
        })
        .peekable();
    ensure!(plans.peek().is_some(), "unknown deployment contract");
    for (_, operation) in plans {
        match construct_state(&operation.plan, constructor) {
            Ok(_) => bail!("deployment {number} unexpectedly accepted"),
            Err(error) if error.root_cause().to_string() == "constructor assertion failed" => {}
            Err(error) => return Err(error.context("constructor arguments")),
        }
    }
    Ok(())
}

fn replay_call<'a>(
    ops: &'a Operations,
    call: &Call,
    number: usize,
) -> Result<(
    &'a String,
    &'a Operation,
    Option<noctium_runtime::Execution>,
)> {
    let mut matches = ops
        .iter()
        .filter(|(_, op)| op.plan.entrypoint == call.operation);
    let Some((name, operation)) = matches.next() else {
        bail!("call {number} unknown operation")
    };
    ensure!(
        matches.next().is_none(),
        "call {number} ambiguous operation"
    );
    if let Some(host) = &operation.witness {
        host.check(call, number, &"0".repeat(64))
            .with_context(|| format!("call {number} {name}: private state"))?;
    } else {
        ensure!(
            call.wallet == call.wallet_after,
            "unexpected private state change"
        );
    }
    let execution = replay(call, &operation.plan, &operation.circuit)
        .map_err(|error| anyhow::anyhow!("call {number} {name}: {}", refusal_reason(&error)))?;
    Ok((name, operation, execution))
}

fn print_counts(records: usize, deployments: usize, before_circuit: usize) {
    if deployments > 0 {
        println!("PASS native constructor replay ({deployments} refused)");
    }
    println!(
        "PASS compiled circuit replay ({} calls). No proof or ledger run.",
        records - deployments - before_circuit
    );
    if before_circuit > 0 {
        println!("{before_circuit} calls refused before the circuit by ledger rules.");
    }
}

fn run() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [command, dir, rest @ ..] = args.as_slice() else {
        bail!("expected artifact directory")
    };
    let mut limits = BTreeSet::new();
    let ops = operations(Path::new(dir), &mut limits)
        .context("malformed artifact or plan/circuit mismatch")?;
    if command == "cost" {
        return cost(&ops, rest);
    }
    ensure!(
        limits.is_empty(),
        "unsupported native replay: {}",
        limits.into_iter().collect::<Vec<_>>().join(", ")
    );
    if command == "check-replay" && rest.is_empty() {
        return Ok(());
    }
    let prove = command == "prove-one" && rest.is_empty();
    let summary = rest == ["--summary"];
    ensure!(
        prove || (command == "replay" && (rest.is_empty() || summary)),
        "expected replay, prove-one or cost"
    );
    let calls: Vec<Record> =
        serde_json::from_reader(io::stdin().lock()).context("invalid replay input")?;
    ensure!(!calls.is_empty(), "empty replay");
    ensure!(!prove || calls.len() == 1, "expected one call");
    let mut tallies = BTreeMap::new();
    let mut deployments = 0;
    let mut early = BTreeSet::new();
    let mut accepted = BTreeSet::new();
    let mut before_circuit = 0;
    for (index, record) in calls.iter().enumerate() {
        let call = match record {
            Record::Call(call) => call,
            Record::Refusal {
                refused_deployment,
                constructor,
            } => {
                ensure!(!prove, "cannot prove a refused deployment");
                refuse_deployment(&ops, refused_deployment, constructor, index + 1)?;
                deployments += 1;
                continue;
            }
        };
        let (name, operation, execution) = replay_call(&ops, call, index + 1)?;
        let Operation {
            plan,
            circuit,
            circuit_sha256,
            ..
        } = operation;
        if prove {
            ensure!(call.changes.is_none(), "prove-one takes no changes");
            prove_one(&execution.context("cannot prove a refused call")?, circuit)?;
            println!(
                "PASS offline proof {name} k={} verified, changed commitment rejected, circuit sha256={circuit_sha256}",
                circuit.k()
            );
            return Ok(());
        }
        if call.preparation_refusal.is_some() {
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
    print_counts(calls.len(), deployments, before_circuit);
    for name in early.difference(&accepted) {
        println!("{name}: no accepted call, circuit not checked for these refusals.");
    }
    if !tallies.is_empty()
        || summary
        || calls
            .iter()
            .all(|row| !matches!(row, Record::Call(call) if !call.refused))
    {
        dishonest::report(ops.keys(), &tallies)?;
        if summary {
            eprintln!("{}", serde_json::to_string(&tallies)?);
        }
    }
    Ok(())
}

fn main() {
    std::panic::set_hook(Box::new(|_| println!("native project check failed")));
    if let Err(error) = run() {
        println!("{error}");
        std::process::exit(1);
    }
}
