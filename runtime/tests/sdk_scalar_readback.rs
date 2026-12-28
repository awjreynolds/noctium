#[path = "common/refusal.rs"]
mod refusal;
use refusal::{refused, refused_in};
#[path = "common/cell_snapshot.rs"]
mod cell_snapshot;

use anyhow::{Context as _, Result, ensure};
use cell_snapshot::Snapshot;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan,
    artifacts::digest,
    check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state,
    host::{self, Capability, Context, Limits, Operation, Provider},
    load_circuit, prepare,
};
use onchain_runtime::state::ChargedState;
use serde::Serialize;
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    env, fs,
    io::{BufRead, BufReader, BufWriter, Write},
    path::PathBuf,
};
use transient_crypto::curve::Fr;

type Record = BTreeMap<String, Value>;
const STEM: &str = "TypedWitness.ScalarWitness.claim";
const UINT8: &str = "UIntRange<256>";
const CACHE: &str = "cache/last";
const LOOKUP: &str = "noctium.lookup.v1";
const SITES: [(&str, &str); 5] = [
    ("cache", "read-after-stage"),
    ("cache", "read-cache"),
    ("lookup", "fetch-value"),
    ("cache", "read-cache"),
    ("lookup", "fetch-value"),
];
const INPUTS: [&str; 7] = [
    "expected",
    "seed",
    "$helper3",
    "$helper6",
    "$helper9",
    "$helper12",
    "$helper15",
];

struct Claim {
    control: Value,
    binding_digest: String,
    relation: Value,
    circuit: CheckedCircuit,
    plan: Plan,
    impact: Vec<u8>,
    initial: ChargedState<Db>,
}

impl Claim {
    fn load() -> Result<Self> {
        let dir = PathBuf::from(env::var("NOCTIUM_SCALAR_ARTIFACT_DIR")?);
        let read = |suffix| fs::read(dir.join(format!("{STEM}.{suffix}")));
        let control: Value = serde_json::from_slice(&read("witness.control.json")?)?;
        let binding_text = control["binding"]
            .as_str()
            .context("missing control binding")?;
        let binding: Value = serde_json::from_str(binding_text)?;
        assert_eq!(
            binding,
            serde_json::from_slice::<Value>(&read("witness.json")?)?
        );
        let binding_digest = digest(binding_text.as_bytes());
        let zkir = read("zkir")?;
        let relation: Value = serde_json::from_slice(&zkir)?;
        assert_eq!(relation, binding["nativeRelation"]);
        let circuit = load_circuit(zkir.as_slice())?;
        let impact = read("impact.json")?;
        let plan: Plan = serde_json::from_slice(&impact)?;
        assert_eq!(plan.entrypoint, "claim");
        assert_eq!(
            plan.circuit
                .inputs
                .iter()
                .map(|input| input.name.as_str())
                .collect::<Vec<_>>(),
            INPUTS
        );
        assert_eq!(
            plan.circuit
                .inputs
                .iter()
                .map(|input| input.visibility.as_str())
                .collect::<Vec<_>>(),
            [
                "public", "private", "private", "private", "private", "private", "private"
            ]
        );
        let calls = binding["calls"]
            .as_array()
            .context("missing control calls")?;
        assert_eq!(calls.len(), SITES.len());
        for (index, (call, (name, site))) in calls.iter().zip(SITES).enumerate() {
            assert_eq!(call["name"], name);
            assert_eq!(call["site"], site);
            assert_eq!(call["ordinal"], index.to_string());
            assert_eq!(call["inputs"], json!([INPUTS[index + 2]]));
        }
        let initial = create_state(&plan, &Record::from([("total".into(), json!("0"))]))?;
        Ok(Self {
            control,
            binding_digest,
            relation,
            circuit,
            plan,
            impact,
            initial,
        })
    }

    fn session(&self, expected: &Value, seed: &Value, attempt_id: &str) -> Result<Session> {
        Session::from_json_with_invocation_target(
            self.control.clone(),
            Record::from([
                ("expected".into(), expected.clone()),
                ("seed".into(), seed.clone()),
            ]),
            host_context(attempt_id),
            Some(&self.binding_digest),
            Some(InvocationTarget {
                contract_address: "b".repeat(64),
                entrypoint: "claim".into(),
            }),
        )
    }

    fn prepare(&self, inputs: &Record) -> Result<Execution> {
        prepare(
            &self.plan,
            inputs,
            &self.initial,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    }
}

fn host_context(attempt_id: &str) -> Context {
    let capability = |id: &str, prefix: &str, operations: &[&str]| Capability {
        id: id.into(),
        namespace: "noctium".into(),
        key_prefix: prefix.into(),
        operations: operations
            .iter()
            .map(|operation| (*operation).into())
            .collect(),
    };
    let operation = |operation: &str, name: &str, ty: &str| Operation {
        operation: operation.into(),
        argument_schema: BTreeMap::from([(name.into(), ty.into())]),
        result_schema: UINT8.into(),
    };
    Context {
        protocol_version: 1,
        namespace: "noctium".into(),
        base_revision: "r0".into(),
        attempt_id: attempt_id.into(),
        capabilities: vec![
            capability("lookup", "lookup/", &[LOOKUP]),
            capability("private", "cache/", &[host::READ, host::STAGE]),
            capability("commit", "cache/", &[host::CAS]),
        ],
        operations: vec![
            operation(LOOKUP, "seed", UINT8),
            operation(host::READ, "key", "Key"),
        ],
        providers: vec![
            Provider {
                input: "lookup".into(),
                operation: LOOKUP.into(),
                capability: "lookup".into(),
                arguments: Record::new(),
            },
            Provider {
                input: "cache".into(),
                operation: host::READ.into(),
                capability: "private".into(),
                arguments: Record::from([("key".into(), json!(CACHE))]),
            },
        ],
        commit_capability: "commit".into(),
        limits: Limits::default(),
    }
}

fn cache_write(value: &Value) -> Value {
    json!({(CACHE):{"type":UINT8,"value":value}})
}

fn request(session: &mut Session, index: usize, seed: &Value) -> Result<(Value, Value)> {
    let pending = session.advance()?;
    assert_eq!(pending["status"], "need_host");
    let request = &pending["request"];
    let private = session.private_request()?;
    assert_eq!(request["name"], SITES[index].0);
    assert_eq!(request["schema"], UINT8);
    assert_eq!(private["invocationWrites"], cache_write(&json!("1")));
    if SITES[index].0 == "cache" {
        assert_eq!(request["operation"], host::READ);
        assert_eq!(request["capability"], "private");
        assert_eq!(request["arguments"], json!([]));
        assert_eq!(private["arguments"], json!({"key":CACHE}));
    } else {
        assert_eq!(request["operation"], LOOKUP);
        assert_eq!(request["capability"], "lookup");
        assert_eq!(request["arguments"], json!([{"name":"seed","type":UINT8}]));
        assert_eq!(private["arguments"], json!({"seed":seed}));
    }
    Ok((pending, private))
}

fn reply(request: &Value, attempt_id: &str, value: &Value) -> Result<TypedResponse> {
    Ok(serde_json::from_value(json!({
        "protocolVersion": 2,
        "requestId": request["requestId"],
        "attemptId": attempt_id,
        "operation": request["operation"],
        "capability": request["capability"],
        "schema": request["schema"],
        "outcome": "value",
        "value": value,
    }))?)
}

fn native_inputs(expected: &Value, seed: &Value, replies: &[Value; 5]) -> Record {
    INPUTS
        .into_iter()
        .map(str::to_owned)
        .zip(
            [expected.clone(), seed.clone()]
                .into_iter()
                .chain(replies.iter().cloned()),
        )
        .collect()
}

fn fulfill(
    session: &mut Session,
    seed: &Value,
    replies: &[Value; 5],
    attempt: &str,
) -> Result<Value> {
    for (index, value) in replies.iter().enumerate() {
        let (pending, _) = request(session, index, seed)?;
        session.resume_typed(reply(&pending["request"], attempt, value)?)?;
    }
    session.advance()
}

#[derive(Serialize)]
struct Readback {
    expected: u8,
    seed: u8,
    result: Option<()>,
    state: Total,
}

#[derive(Serialize)]
struct Total {
    total: Value,
}

#[test]
#[ignore = "requires generated scalar witness artifacts, SDK frames and a new output path"]
fn generated_scalar_claim_abi_readback() -> Result<()> {
    let claim = Claim::load()?;
    let mut frames = BufReader::new(fs::File::open(env::var("NOCTIUM_SCALAR_SDK_FRAMES")?)?);
    let mut output = BufWriter::new(fs::File::create_new(env::var(
        "NOCTIUM_SCALAR_ABI_RESULTS",
    )?)?);
    let mut line = String::new();
    for expected in 0..=u8::MAX {
        for seed in 0..=u8::MAX {
            line.clear();
            frames.read_line(&mut line)?;
            let e = json!(expected.to_string());
            let s = json!(seed.to_string());
            let canonical = format!(
                r#"{{"public":{{"expected":{e}}},"private":{{"seed":{s}}},"replies":["1","1",{e},"1",{e}]}}"#
            );
            ensure!(
                line.strip_suffix('\n') == Some(canonical.as_str()),
                "unexpected scalar SDK frame for expected {expected}, seed {seed}"
            );
            let frame: Value = serde_json::from_str(&line)?;
            let replies: [Value; 5] = serde_json::from_value(frame["replies"].clone())?;
            let attempt = format!("{expected:02x}{seed:02x}{:060x}", 0);
            let mut session = claim.session(
                &frame["public"]["expected"],
                &frame["private"]["seed"],
                &attempt,
            )?;
            let terminal = fulfill(&mut session, &frame["private"]["seed"], &replies, &attempt)
                .with_context(|| format!("witness control for expected {expected}, seed {seed}"))?;
            assert_eq!(
                terminal["status"], "completed",
                "expected {expected}, seed {seed}"
            );
            assert_eq!(
                terminal["result"], e,
                "witness control result for expected {expected}, seed {seed}"
            );
            let completion = session.private_completion(&claim.relation)?;
            assert_eq!(
                completion["hostWrites"],
                cache_write(&e),
                "final cache write for expected {expected}, seed {seed}"
            );
            let inputs: Record = serde_json::from_value(completion["inputs"].clone())?;
            assert_eq!(
                inputs,
                native_inputs(&e, &s, &replies),
                "bound circuit inputs for expected {expected}, seed {seed}"
            );
            let execution = claim
                .prepare(&inputs)
                .with_context(|| format!("prepare expected {expected}, seed {seed}"))?;
            let one = Fr::from(1u64);
            let amount = Fr::from(u64::from(expected));
            assert_eq!(
                execution.preimage.private_transcript.as_slice(),
                [Fr::from(u64::from(seed)), one, one, amount, one, amount],
                "private transcript for expected {expected}, seed {seed}"
            );
            check(&execution, &claim.circuit)
                .with_context(|| format!("check expected {expected}, seed {seed}"))?;
            assert_eq!(
                execution.returns_json(),
                Record::new(),
                "native return for expected {expected}, seed {seed}"
            );
            let after = Snapshot::new(claim.impact.clone(), execution.after.state);
            let total = after.read("total").map_err(|status| {
                anyhow::anyhow!("total Cell status {status} for expected {expected}, seed {seed}")
            })?;
            assert_eq!(
                total,
                json!({"abiVersion":1,"kind":"cell","value":e}),
                "native total for expected {expected}, seed {seed}"
            );
            serde_json::to_writer(
                &mut output,
                &Readback {
                    expected,
                    seed,
                    result: None,
                    state: Total {
                        total: total["value"].clone(),
                    },
                },
            )?;
            output.write_all(b"\n")?;
        }
    }
    ensure!(frames.fill_buf()?.is_empty(), "extra scalar SDK frame");
    output.flush()?;
    Ok(())
}

#[test]
#[ignore = "requires generated scalar witness artifacts"]
fn generated_scalar_claim_rejects_each_wrong_witness() -> Result<()> {
    let claim = Claim::load()?;
    let e = json!("14");
    let s = json!("7");
    let good = [json!("1"), json!("1"), e.clone(), json!("1"), e.clone()];
    let good_inputs = native_inputs(&e, &s, &good);
    let mut execution = claim.prepare(&good_inputs)?;
    check(&execution, &claim.circuit)?;

    for (index, (name, site)) in SITES.into_iter().enumerate() {
        let attempt = format!("{index:064x}");
        let mut session = claim.session(&e, &s, &attempt)?;
        let mut bad = good.clone();
        bad[index] = json!("0");
        if name == "cache" {
            for (prior, value) in good[..index].iter().enumerate() {
                let (pending, _) = request(&mut session, prior, &s)?;
                session.resume_typed(reply(&pending["request"], &attempt, value)?)?;
            }
            let (pending, private) = request(&mut session, index, &s)?;
            assert!(
                session
                    .resume_typed(reply(&pending["request"], &attempt, &bad[index])?)
                    .is_err(),
                "accepted wrong cache reply at {site}, slot {index}"
            );
            assert_eq!(
                session.advance()?,
                pending,
                "advanced after refused cache reply at slot {index}"
            );
            assert_eq!(session.private_request()?, private);
        } else {
            let terminal = fulfill(&mut session, &s, &bad, &attempt)?;
            assert_eq!(terminal["status"], "failed", "wrong lookup at slot {index}");
            assert_eq!(session.advance()?, terminal);
            refused(session.private_request(), "invalid control lifecycle state");
        }
        refused_in(
            format_args!("refusal produced completion at slot {index}"),
            session.private_completion(&claim.relation),
            "native witness inputs require a completed bound execution",
        );
        assert_eq!(
            claim
                .prepare(&native_inputs(&e, &s, &bad))
                .err()
                .map(|error| error.to_string())
                .as_deref(),
            Some("helper assertion failed"),
            "native preparation accepted wrong witness at slot {index}"
        );

        // Check the same bad slot in ZKIR without the preparation rejection.
        let slot = &mut execution.preimage.private_transcript[index + 1];
        let good_value = std::mem::replace(slot, Fr::from(0u64));
        let result = check(&execution, &claim.circuit);
        execution.preimage.private_transcript[index + 1] = good_value;
        assert_eq!(
            result.err().map(|error| error.to_string()).as_deref(),
            Some("native circuit assertion or preimage check failed"),
            "native relation accepted wrong witness at slot {index}"
        );
    }
    Ok(())
}
