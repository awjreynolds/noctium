#[path = "common/cell_snapshot.rs"]
mod cell_snapshot;
#[path = "common/exact.rs"]
mod exact;

use anyhow::{Context as _, Result, ensure};
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan,
    artifacts::digest,
    check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state, field_decimal, host, load_circuit, prepare,
};
use onchain_runtime::state::{ChargedState, StateValue};
use serde::Serialize;
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    env, fs,
    io::{BufRead, BufReader, BufWriter, Write},
    path::Path,
};
use transient_crypto::curve::Fr;
use transient_crypto::fab::AlignedValueExt;

type Record = BTreeMap<String, Value>;
// Serialize the process-wide FFI reservations. Circuit checks stay parallel.
static CELL_READ: std::sync::Mutex<()> = std::sync::Mutex::new(());
const OPERATION: &str = "noctium.pair.v1";
const AGGREGATE: &str = "Aggregate:t0";
const UINT8: &str = "UIntRange<256>";
const INPUTS: [&str; 5] = [
    "expected",
    "request.amount",
    "request.okay",
    "$helper7",
    "$helper8",
];
const CONTRACTS: [(&str, &str, bool); 2] = [
    ("PairWitness", "NOCTIUM_PAIR_WITNESS_ABI_RESULTS", false),
    (
        "PairCallArguments",
        "NOCTIUM_PAIR_ARGUMENTS_ABI_RESULTS",
        true,
    ),
];

struct Claim {
    control: Value,
    binding_digest: String,
    relation: Value,
    circuit: CheckedCircuit,
    plan: Plan,
    impact: Vec<u8>,
    initial: ChargedState<Db>,
    has_call_arguments: bool,
}

impl Claim {
    fn load(dir: &Path, contract: &str, has_call_arguments: bool) -> Result<Self> {
        let stem = format!("TypedWitness.{contract}.claim");
        let read = |suffix| fs::read(dir.join(format!("{stem}.{suffix}")));
        let control: Value = serde_json::from_slice(&read("witness.control.json")?)?;
        let binding_text = control["binding"].as_str().context("missing binding")?;
        let binding: Value = serde_json::from_str(binding_text)?;
        assert_eq!(binding_text.as_bytes(), read("witness.json")?);
        let binding_digest = digest(binding_text.as_bytes());
        let zkir = read("zkir")?;
        let relation: Value = serde_json::from_slice(&zkir)?;
        assert_eq!(relation, binding["nativeRelation"]);
        assert_eq!(
            binding["target"]["contractName"],
            format!("TypedWitness.{contract}")
        );
        assert_eq!(binding["target"]["entrypoint"], "claim");
        let calls = binding["calls"]
            .as_array()
            .context("missing binding calls")?;
        assert_eq!(calls.len(), 1);
        assert_eq!(calls[0]["name"], "pair");
        assert_eq!(calls[0]["site"], "fetch-pair");
        assert_eq!(calls[0]["ordinal"], "0");
        assert_eq!(calls[0]["inputs"], json!(&INPUTS[3..]));
        let circuit = load_circuit(zkir.as_slice())?;
        let impact = read("impact.json")?;
        let plan_json: Value = serde_json::from_slice(&impact)?;
        assert_eq!(
            plan_json["state"],
            json!([{"kind":{"cell":UINT8},"name":"total"}])
        );
        let plan: Plan = serde_json::from_value(plan_json)?;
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
            ["public", "private", "private", "private", "private"]
        );
        let call_inputs = if has_call_arguments {
            &INPUTS[1..3]
        } else {
            &[]
        };
        assert_eq!(plan.call_inputs, call_inputs);
        let initial = create_state(&plan, &Record::from([("total".into(), json!("0"))]))?;
        Ok(Self {
            control,
            binding_digest,
            relation,
            circuit,
            plan,
            impact,
            initial,
            has_call_arguments,
        })
    }

    fn session(&self, expected: &Value, request: &Value, attempt: &str) -> Result<Session> {
        let context = serde_json::from_value(json!({
            "protocolVersion":1, "namespace":"noctium", "baseRevision":"r0",
            "attemptId":attempt, "commitCapability":"commit",
            "capabilities":[
                {"id":"pair","namespace":"noctium","keyPrefix":"lookup/","operations":[OPERATION]},
                {"id":"private","namespace":"noctium","keyPrefix":"cache/","operations":[host::STAGE]},
                {"id":"commit","namespace":"noctium","keyPrefix":"cache/","operations":[host::CAS]}
            ],
            "operations":[{"operation":OPERATION,"argumentSchema":{"request":AGGREGATE},
                "resultSchema":AGGREGATE}],
            "providers":[{"input":"pair","operation":OPERATION,"capability":"pair","arguments":{}}]
        }))?;
        Session::from_json_with_invocation_target(
            self.control.clone(),
            Record::from([
                ("expected".into(), expected.clone()),
                ("request".into(), request.clone()),
            ]),
            context,
            Some(&self.binding_digest),
            Some(InvocationTarget {
                contract_address: "a".repeat(64),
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

    fn observe(&self, row: Row, frame: &Value) -> Result<Readback> {
        assert_eq!(frame, &row.frame(), "unexpected SDK frame for {row:?}");
        let expected = &frame["public"]["expected"];
        let provider = &frame["provider"];
        let mut session = self.session(expected, &frame["private"]["request"], &row.attempt())?;
        let pending = request(&mut session, provider)?;
        assert_eq!(
            session.resume_typed(reply(&pending, &provider["reply"])?)?["status"],
            "ready"
        );
        let terminal = session.advance()?;
        assert_eq!(terminal["status"], "completed", "{row:?}");
        assert_eq!(terminal["result"], provider["reply"]);
        let completion = session.private_completion(&self.relation)?;
        assert_eq!(
            completion["hostWrites"],
            json!({"cache/last":{"type":UINT8,"value":expected}})
        );
        let inputs: Record = serde_json::from_value(completion["inputs"].clone())?;
        assert_eq!(
            inputs,
            row.native_inputs(row.expected, true),
            "native inputs for {row:?}"
        );
        let execution = self.prepare(&inputs)?;
        let request_fields = [u64::from(row.amount), u64::from(row.okay)].map(Fr::from);
        let expected_field = Fr::from(u64::from(row.expected));
        let reply_fields = [expected_field, Fr::from(1u64)];
        let (call_fields, private_transcript) = if self.has_call_arguments {
            (request_fields.as_slice(), reply_fields.to_vec())
        } else {
            (&[][..], [request_fields, reply_fields].concat())
        };
        assert_eq!(
            execution.preimage.inputs, call_fields,
            "ordered call arguments for {row:?}"
        );
        assert_eq!(
            execution.preimage.private_transcript, private_transcript,
            "native private transcript for {row:?}"
        );
        assert_eq!(
            execution.preimage.public_transcript_inputs[4], expected_field,
            "native expected amount for {row:?}"
        );
        check(&execution, &self.circuit)?;

        let returns = execution.returns_json();
        let result = if self.has_call_arguments {
            assert_eq!(returns, Record::from([("amount".into(), expected.clone())]));
            Some(returns)
        } else {
            assert!(returns.is_empty(), "unexpected native result");
            None
        };
        let StateValue::Array(slots) = execution.after.state.get_ref() else {
            anyhow::bail!("missing native ledger for {row:?}");
        };
        ensure!(slots.len() == 1, "unexpected ledger slot count for {row:?}");
        let Some(StateValue::Cell(total)) = slots.get(0) else {
            anyhow::bail!("missing native total Cell for {row:?}");
        };
        assert_eq!(
            &**total,
            &AlignedValue::from(row.expected),
            "native total encoding for {row:?}"
        );
        let mut fields = Vec::new();
        total.value_only_field_repr(&mut fields);
        assert_eq!(fields, [expected_field], "native total for {row:?}");
        let snapshot = cell_snapshot::Snapshot::new(self.impact.clone(), execution.after.state);
        let guard = CELL_READ.lock().unwrap();
        let cell = snapshot
            .read("total")
            .map_err(|code| anyhow::anyhow!("cell status {code} for {row:?}"))?;
        drop(guard);
        assert_eq!(cell, json!({"abiVersion":1,"kind":"cell","value":expected}));
        Ok(Readback {
            row,
            result,
            state: Total {
                total: cell["value"].clone(),
            },
            call_arguments: execution
                .preimage
                .inputs
                .iter()
                .copied()
                .map(field_decimal)
                .collect(),
        })
    }
}

fn pair(amount: u8, okay: bool) -> Value {
    json!({
        "kind":"struct", "id":"TypedWitness.Pair",
        "fields":[
            {"name":"amount", "value":{"kind":"uint", "maximum":"255", "value":amount.to_string()}},
            {"name":"okay", "value":{"kind":"bool", "value":okay}}
        ]
    })
}

fn request(session: &mut Session, provider: &Value) -> Result<Value> {
    let pending = session.advance()?;
    assert_eq!(pending["status"], "need_host");
    let request = &pending["request"];
    for field in ["name", "operation", "capability"] {
        assert_eq!(request[field], provider[field]);
    }
    assert_eq!(request["schema"], AGGREGATE);
    assert_eq!(
        request["arguments"],
        json!([{"name":"request","type":AGGREGATE}])
    );
    let private = session.private_request()?;
    assert_eq!(private["arguments"], provider["args"]);
    assert_eq!(private["invocationWrites"], json!({}));
    Ok(request.clone())
}

fn reply(request: &Value, value: &Value) -> Result<TypedResponse> {
    Ok(serde_json::from_value(json!({
        "protocolVersion":2, "requestId":request["requestId"], "attemptId":request["attemptId"],
        "operation":request["operation"], "capability":request["capability"],
        "schema":request["schema"], "outcome":"value", "value":value
    }))?)
}

#[derive(Clone, Copy, Debug, Serialize)]
struct Row {
    expected: u8,
    amount: u8,
    okay: bool,
}

impl Row {
    fn frame(self) -> Value {
        let request = pair(self.amount, self.okay);
        json!({
            "public":{"expected":self.expected.to_string()},
            "private":{"request":request},
            "provider":{
                "name":"pair", "operation":OPERATION, "capability":"pair",
                "args":{"request":request}, "reply":pair(self.expected, true)
            }
        })
    }

    fn attempt(self) -> String {
        format!(
            "{:02x}{:02x}{:02x}{:058x}",
            self.expected,
            self.amount,
            u8::from(self.okay),
            0
        )
    }

    fn native_inputs(self, reply_amount: u8, reply_okay: bool) -> Record {
        INPUTS
            .into_iter()
            .map(str::to_owned)
            .zip(
                [
                    self.expected,
                    self.amount,
                    u8::from(self.okay),
                    reply_amount,
                    u8::from(reply_okay),
                ]
                .map(|value| json!(value.to_string())),
            )
            .collect()
    }
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Readback {
    #[serde(flatten)]
    row: Row,
    result: Option<Record>,
    state: Total,
    call_arguments: Vec<String>,
}

#[derive(Serialize)]
struct Total {
    total: Value,
}

#[test]
#[ignore = "requires generated pair witness artifacts, SDK frames and new output paths"]
fn generated_pair_claims_abi_readback() -> Result<()> {
    let artifacts = env::var("NOCTIUM_PAIR_ARTIFACT_DIR")?;
    let frames_path = env::var("NOCTIUM_PAIR_SDK_FRAMES")?;
    for (contract, output_env, has_call_arguments) in CONTRACTS {
        // Partition by contiguous expected amounts and join in wire order.
        // Each worker owns one native session at a time and a bounded output slice.
        let workers = std::thread::available_parallelism()?.get().min(4);
        let mut output = BufWriter::new(fs::File::create_new(env::var(output_env)?)?);
        std::thread::scope(|scope| -> Result<()> {
            let mut jobs = Vec::new();
            for worker in 0..workers {
                let start = 256 * worker / workers;
                let end = 256 * (worker + 1) / workers;
                let artifacts = Path::new(&artifacts);
                let frames_path = &frames_path;
                jobs.push(scope.spawn(move || -> Result<Vec<u8>> {
                    let claim = Claim::load(artifacts, contract, has_call_arguments)?;
                    let mut frames = BufReader::new(fs::File::open(frames_path)?);
                    for _ in 0..start * 512 {
                        ensure!(frames.skip_until(b'\n')? > 0, "short pair frame prefix");
                    }
                    let mut line = String::new();
                    let mut rows = Vec::new();
                    for index in start * 512..end * 512 {
                        let row = Row {
                            expected: (index / 512) as u8,
                            amount: ((index / 2) % 256) as u8,
                            okay: index % 2 == 1,
                        };
                        line.clear();
                        frames.read_line(&mut line)?;
                        ensure!(
                            line.ends_with('\n'),
                            "missing or incomplete SDK frame for {row:?}"
                        );
                        let frame = serde_json::from_str(&line)
                            .with_context(|| format!("parse SDK frame for {row:?}"))?;
                        let readback = claim
                            .observe(row, &frame)
                            .with_context(|| format!("{contract} readback for {row:?}"))?;
                        serde_json::to_writer(&mut rows, &readback)?;
                        rows.push(b'\n');
                    }
                    if end == 256 {
                        ensure!(frames.fill_buf()?.is_empty(), "extra pair SDK frame");
                    }
                    Ok(rows)
                }));
            }
            for job in jobs {
                let rows = job.join().expect("pair readback worker panicked")?;
                output.write_all(&rows)?;
            }
            Ok(())
        })?;
        output.flush()?;
    }
    Ok(())
}

#[test]
#[ignore = "requires generated pair witness artifacts"]
fn generated_pair_claims_reject_each_wrong_reply() -> Result<()> {
    let artifacts = env::var("NOCTIUM_PAIR_ARTIFACT_DIR")?;
    let row = Row {
        expected: 14,
        amount: 7,
        okay: false,
    };
    let frame = row.frame();
    let expected = &frame["public"]["expected"];
    let provider = &frame["provider"];
    let input = &frame["private"]["request"];
    for (contract, _, has_call_arguments) in CONTRACTS {
        let claim = Claim::load(Path::new(&artifacts), contract, has_call_arguments)?;
        claim.observe(row, &frame)?;
        let mut honest = claim.prepare(&row.native_inputs(row.expected, true))?;
        check(&honest, &claim.circuit)?;

        let mut alternate = claim.session(expected, input, &"c".repeat(64))?;
        let alternate_request = request(&mut alternate, provider)?;
        for (reply_amount, reply_okay, changed_leaf) in [(13, true, 0), (14, false, 1)] {
            let bad = pair(reply_amount, reply_okay);
            let mut session = claim.session(expected, input, &row.attempt())?;
            let pending = request(&mut session, provider)?;
            exact::refused(
                session.resume_typed(reply(&alternate_request, &provider["reply"])?),
                "invalid typed control host response",
            );
            assert_eq!(request(&mut session, provider)?, pending);

            assert_eq!(
                session.resume_typed(reply(&pending, &bad)?)?["status"],
                "ready"
            );
            let terminal = session.advance()?;
            assert_eq!(
                terminal["status"], "failed",
                "{contract} accepted reply {bad}"
            );
            assert_eq!(terminal["error"]["code"], "execution_rejected");
            assert!(terminal["hostWrites"].is_null());
            assert_eq!(session.private_trace()["events"], json!(["witness:pair"]));
            assert_eq!(session.advance()?, terminal);
            exact::refused(session.private_request(), "invalid control lifecycle state");
            exact::refused(
                session.private_completion(&claim.relation),
                "native witness inputs require a completed bound execution",
            );
            let bad_execution = claim.prepare(&row.native_inputs(reply_amount, reply_okay))?;
            assert_eq!(
                check(&bad_execution, &claim.circuit)
                    .err()
                    .map(|error| error.to_string())
                    .as_deref(),
                Some("native circuit assertion or preimage check failed"),
                "{contract} accepted native preparation with wrong reply leaf {changed_leaf}"
            );

            let slot = honest.preimage.private_transcript.len() - 2 + changed_leaf;
            let wrong = [u64::from(reply_amount), u64::from(reply_okay)][changed_leaf];
            let original = std::mem::replace(
                &mut honest.preimage.private_transcript[slot],
                Fr::from(wrong),
            );
            let result = check(&honest, &claim.circuit);
            honest.preimage.private_transcript[slot] = original;
            assert_eq!(
                result.err().map(|error| error.to_string()).as_deref(),
                Some("native circuit assertion or preimage check failed"),
                "{contract} accepted wrong reply leaf {changed_leaf}"
            );
        }
    }
    Ok(())
}
