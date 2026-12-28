#[path = "common/cell_snapshot.rs"]
mod cell_snapshot;
#[path = "common/input.rs"]
mod input;
#[path = "common/scalar_matrix_prover.rs"]
mod scalar_matrix_prover;

#[path = "common/exact.rs"]
mod exact;
use anyhow::{Context as _, Result, ensure};
use cell_snapshot::Snapshot;
use coin_structure::contract::ContractAddress;
use input::input_path;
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
use scalar_matrix_prover::MatrixProver;
use serde_json::{Value, json};
use std::{collections::BTreeMap, env, fs};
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
}

impl Claim {
    fn load() -> Result<Self> {
        let dir = input_path(
            "NOCTIUM_SCALAR_ARTIFACT_DIR",
            "the ledger and witness output of contracts/WitnessSource.lean",
        );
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
        Ok(Self {
            control,
            binding_digest,
            relation,
            circuit,
            plan,
            impact,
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

    fn prepare(&self, inputs: &Record, initial: &ChargedState<Db>) -> Result<Execution> {
        prepare(
            &self.plan,
            inputs,
            initial,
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

const BOUNDARIES: [u8; 4] = [0, 1, 14, 255];

struct Row<'a> {
    expected: u8,
    seed: u8,
    mask: u8,
    replies: [u8; 5],
    status: &'a str,
    count: usize,
}

impl<'a> Row<'a> {
    fn parse(line: &'a str, expected: u8, seed: u8, mask: u8) -> Result<Self> {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [
            x,
            s,
            bits,
            staged,
            first_read,
            first_lookup,
            second_read,
            second_lookup,
            status,
            count,
        ] = fields.as_slice()
        else {
            anyhow::bail!("expected ten tab-delimited fields");
        };
        ensure!(
            (x.parse::<u8>()?, s.parse::<u8>()?, bits.parse::<u8>()?) == (expected, seed, mask),
            "unexpected or repeated matrix row"
        );
        let replies = [
            staged.parse()?,
            first_read.parse()?,
            first_lookup.parse()?,
            second_read.parse()?,
            second_lookup.parse()?,
        ];
        let correct = [1u8, 1, expected, 1, expected];
        for (index, (reply, good)) in replies.into_iter().zip(correct).enumerate() {
            let wrong = (mask >> index) & 1;
            ensure!(
                reply == good.wrapping_add(wrong),
                "wrong matrix value at slot {index}"
            );
        }
        let expected_outcome = if mask & 1 != 0 {
            ("waiting", 1)
        } else if mask & 2 != 0 {
            ("waiting", 2)
        } else if mask & 8 != 0 {
            ("waiting", 4)
        } else if mask != 0 {
            ("failed", 5)
        } else {
            ("completed", 5)
        };
        let count = count.parse()?;
        ensure!(
            (*status, count) == expected_outcome,
            "unexpected matrix outcome"
        );
        Ok(Self {
            expected,
            seed,
            mask,
            replies,
            status,
            count,
        })
    }

    fn values(&self) -> (Value, Value, [Value; 5]) {
        (
            scalar(self.expected),
            scalar(self.seed),
            self.replies.map(scalar),
        )
    }

    fn check_host(&self, claim: &Claim) -> Result<()> {
        let (expected, seed, replies) = self.values();
        let attempt = format!(
            "{:02x}{:02x}{:02x}{:058x}",
            self.expected, self.seed, self.mask, 0
        );
        let mut session = claim.session(&expected, &seed, &attempt)?;
        let mut trace = vec!["stage".to_owned()];
        for (index, value) in replies.iter().take(self.count).enumerate() {
            let (pending, private) = request(&mut session, index, &seed)?;
            ensure!(
                pending["request"]["attemptId"] == attempt,
                "wrong invocation attempt"
            );
            for key in [
                "requestId",
                "attemptId",
                "protocolVersion",
                "name",
                "operation",
                "capability",
            ] {
                ensure!(
                    pending["request"][key] == private[key],
                    "wrong private request {key}"
                );
            }
            trace.push(format!("witness:{}", SITES[index].0));
            ensure!(
                session.private_trace()["events"] == json!(trace),
                "wrong call trace at slot {index}"
            );
            let response = reply(&pending["request"], &attempt, value)?;
            let resumed = session.resume_typed(response);
            if self.status == "waiting" && index + 1 == self.count {
                let error = resumed.err().context("accepted altered cache reply")?;
                ensure!(
                    matches!(
                        error.downcast_ref::<host::Error>(),
                        Some(host::Error::Response)
                    ),
                    "wrong cache refusal at slot {index}: {error}"
                );
                ensure!(
                    session.advance()? == pending,
                    "cache refusal changed pending request"
                );
                ensure!(
                    session.private_request()? == private,
                    "cache refusal changed arguments or writes"
                );
                ensure!(
                    session.private_trace()["events"] == json!(trace),
                    "cache refusal changed trace"
                );
                exact::refused(
                    session.private_completion(&claim.relation),
                    "native witness inputs require a completed bound execution",
                );
                return Ok(());
            }
            ensure!(
                resumed? == json!({"abiVersion": 2, "status": "ready"}),
                "reply did not resume slot {index}"
            );
        }

        let terminal = session.advance()?;
        ensure!(
            terminal["status"] == self.status,
            "unexpected host terminal result: {terminal}"
        );
        ensure!(
            session.advance()? == terminal,
            "host terminal result changed"
        );
        exact::refused(session.private_request(), "invalid control lifecycle state");
        let completion = session.private_completion(&claim.relation);
        if self.status == "completed" {
            trace.push("stage".into());
            ensure!(terminal["result"] == expected, "wrong host result");
            let completion = completion?;
            ensure!(
                completion["inputs"] == json!(native_inputs(&expected, &seed, &replies)),
                "wrong bound native inputs"
            );
            ensure!(
                completion["hostWrites"] == cache_write(&expected),
                "wrong final cache write"
            );
        } else {
            ensure!(
                terminal["error"]["code"] == "execution_rejected",
                "wrong lookup failure: {terminal}"
            );
            exact::refused(
                completion,
                "native witness inputs require a completed bound execution",
            );
        }
        ensure!(
            session.private_trace()["events"] == json!(trace),
            "wrong final host trace"
        );
        Ok(())
    }

    fn check_native(
        &self,
        claim: &Claim,
        initial: &ChargedState<Db>,
        baseline: &mut Execution,
        prover: &mut MatrixProver,
    ) -> Result<()> {
        let (expected, seed, replies) = self.values();
        let inputs = native_inputs(&expected, &seed, &replies);
        let prepared = claim.prepare(&inputs, initial);
        if self.mask == 0 {
            let execution = prepared?;
            ensure!(
                execution.returns_json().is_empty(),
                "unexpected native return value"
            );
            let after = Snapshot::new(claim.impact.clone(), execution.after.state);
            let total = after
                .read("total")
                .map_err(|status| anyhow::anyhow!("total Cell status {status}"))?;
            ensure!(
                total == json!({"abiVersion": 1, "kind": "cell", "value": expected}),
                "wrong native total"
            );
        } else {
            ensure!(
                prepared.err().map(|error| error.to_string()).as_deref()
                    == Some("helper assertion failed"),
                "native preparation did not reject the altered replies"
            );
        }

        let transcript = [self.seed, 1, 1, self.expected, 1, self.expected].map(field);
        ensure!(
            baseline.preimage.private_transcript.as_slice() == transcript,
            "wrong baseline private transcript"
        );
        // Keep the valid ledger inputs and outputs so preparation cannot mask a missing circuit assertion.
        for (slot, reply) in baseline.preimage.private_transcript[1..]
            .iter_mut()
            .zip(self.replies)
        {
            *slot = field(reply);
        }
        let checked = check(baseline, &claim.circuit);
        prover.verify(&claim.circuit, baseline, self.mask == 0)?;
        baseline
            .preimage
            .private_transcript
            .copy_from_slice(&transcript);
        if self.mask == 0 {
            checked?;
        } else {
            ensure!(
                checked.err().map(|error| error.to_string()).as_deref()
                    == Some("native circuit assertion or preimage check failed"),
                "ZKIR did not reject the altered transcript"
            );
        }
        Ok(())
    }
}

fn scalar(value: u8) -> Value {
    json!(value.to_string())
}

fn field(value: u8) -> Fr {
    Fr::from(u64::from(value))
}

#[test]
#[ignore = "needs WitnessSource output, a Lean scalar matrix and the K9 parameters"]
fn scalar_processor_matrix() -> Result<()> {
    let claim = Claim::load()?;
    let mut prover = MatrixProver::new(
        &claim.circuit,
        &input_path(
            "NOCTIUM_PAIR_WITNESS_PROOF_SRS",
            "the K9 parameter file bls_midnight_2p9",
        ),
    )?;
    let matrix = fs::read_to_string(
        env::var_os("NOCTIUM_SCALAR_MATRIX")
            .context("NOCTIUM_SCALAR_MATRIX must point to the generated scalar matrix TSV")?,
    )?;
    let mut lines = matrix.lines();
    for expected in BOUNDARIES {
        for seed in BOUNDARIES {
            let initial =
                create_state(&claim.plan, &Record::from([("total".into(), scalar(seed))]))?;
            let good = [1, 1, expected, 1, expected].map(scalar);
            let inputs = native_inputs(&scalar(expected), &scalar(seed), &good);
            let mut baseline = claim
                .prepare(&inputs, &initial)
                .with_context(|| format!("baseline for expected {expected}, seed {seed}"))?;
            for mask in 0..32 {
                let label = || format!("expected {expected}, seed {seed}, mask {mask:05b}");
                let line = lines.next().with_context(label)?;
                let row = Row::parse(line, expected, seed, mask).with_context(label)?;
                row.check_host(&claim).with_context(label)?;
                row.check_native(&claim, &initial, &mut baseline, &mut prover)
                    .with_context(label)?;
            }
        }
    }
    ensure!(lines.next().is_none(), "extra scalar matrix row");
    prover.finish()
}
