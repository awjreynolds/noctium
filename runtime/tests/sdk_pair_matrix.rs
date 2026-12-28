#[path = "common/refusal.rs"]
mod refusal;
use refusal::{refused, refused_in};
#[path = "common/input.rs"]
mod input;
#[path = "common/pair_matrix_prover.rs"]
mod pair_matrix_prover;

use anyhow::{Context as _, Result, ensure};
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use input::input_path;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan,
    artifacts::digest,
    check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state, host, load_circuit, prepare,
};
use onchain_runtime::state::{ChargedState, StateValue};
use pair_matrix_prover::MatrixProver;
use serde_json::{Value, json};
use std::{collections::BTreeMap, env, fs, path::Path};
use transient_crypto::curve::Fr;

type Record = BTreeMap<String, Value>;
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
const BOUNDARIES: [u8; 4] = [0, 1, 14, 255];

struct Claim {
    control: Value,
    binding_digest: String,
    relation: Value,
    circuit: CheckedCircuit,
    plan: Plan,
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
        Ok(Self {
            control,
            binding_digest,
            relation,
            circuit,
            plan,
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

#[derive(Clone, Copy, Debug)]
struct Row {
    expected: u8,
    amount: u8,
    flag: u8,
    reply_amount: u8,
    reply_flag: u8,
}

impl Row {
    fn values(self) -> [u8; 5] {
        [
            self.expected,
            self.amount,
            self.flag,
            self.reply_amount,
            self.reply_flag,
        ]
    }

    fn parse_status(self, line: &str) -> Result<bool> {
        let columns = line.split('\t').collect::<Vec<_>>();
        let [expected, amount, flag, reply_amount, reply_flag, status] = columns.as_slice() else {
            anyhow::bail!("expected six tab-delimited fields");
        };
        let columns = [expected, amount, flag, reply_amount, reply_flag];
        for (actual, expected) in columns.into_iter().zip(self.values()) {
            ensure!(
                actual.parse::<u8>()? == expected,
                "unexpected matrix inputs: {line}"
            );
        }
        match *status {
            "completed" => Ok(true),
            "failed" => Ok(false),
            _ => anyhow::bail!("unexpected matrix status: {status}"),
        }
    }

    fn native_inputs(self) -> Record {
        INPUTS
            .into_iter()
            .map(str::to_owned)
            .zip(self.values().map(scalar))
            .collect()
    }

    fn check_host(self, claim: &Claim, expected_success: bool) -> Result<()> {
        let [expected, amount, flag, reply_amount, reply_flag] = self.values();
        let attempt = format!(
            "{expected:02x}{amount:02x}{flag:02x}{reply_amount:02x}{reply_flag:02x}{:054x}",
            0
        );
        let expected = scalar(expected);
        let input = pair(amount, flag == 1);
        let mut session = claim.session(&expected, &input, &attempt)?;
        let provider = json!({
            "name":"pair", "operation":OPERATION, "capability":"pair",
            "args":{"request":input}
        });
        let pending = request(&mut session, &provider)?;
        assert_eq!(pending["attemptId"], attempt);
        let output = pair(reply_amount, reply_flag == 1);
        assert_eq!(
            session.resume_typed(reply(&pending, &output)?)?["status"],
            "ready"
        );

        let terminal = session.advance()?;
        assert_eq!(session.advance()?, terminal);
        refused(session.private_request(), "invalid control lifecycle state");
        let completion = session.private_completion(&claim.relation);
        if expected_success {
            assert_eq!(terminal["status"], "completed", "{self:?}");
            assert_eq!(terminal["result"], output);
            let completion = completion?;
            assert_eq!(completion["inputs"], json!(self.native_inputs()));
            assert_eq!(
                completion["hostWrites"],
                json!({"cache/last":{"type":UINT8,"value":expected}})
            );
        } else {
            assert_eq!(terminal["status"], "failed", "{self:?}");
            assert_eq!(terminal["error"]["code"], "execution_rejected");
            assert!(terminal["result"].is_null());
            assert!(terminal["hostWrites"].is_null());
            refused_in(
                "failed reply exposed private completion",
                completion,
                "native witness inputs require a completed bound execution",
            );
        }
        Ok(())
    }

    fn check_native(
        self,
        claim: &Claim,
        expected_success: bool,
        initial: &ChargedState<Db>,
        prover: &mut MatrixProver,
    ) -> Result<()> {
        let prepared = claim.prepare(&self.native_inputs(), initial)?;
        check_outcome(&prepared, &claim.circuit, expected_success)?;
        if expected_success {
            let expected_returns = if claim.has_call_arguments {
                Record::from([("amount".into(), scalar(self.expected))])
            } else {
                Record::new()
            };
            assert_eq!(
                prepared.returns_json(),
                expected_returns,
                "native result for {self:?}"
            );
            let StateValue::Array(slots) = prepared.after.state.get_ref() else {
                anyhow::bail!("missing native ledger");
            };
            assert_eq!(slots.len(), 1);
            let Some(StateValue::Cell(total)) = slots.get(0) else {
                anyhow::bail!("missing native total Cell");
            };
            assert_eq!(
                &**total,
                &AlignedValue::from(self.expected),
                "native total for {self:?}"
            );
        }

        // Keep the honest public statement and change only the private reply.
        let honest = Self {
            reply_amount: self.expected,
            reply_flag: 1,
            ..self
        };
        let mut execution = claim.prepare(&honest.native_inputs(), initial)?;
        let request_fields = [self.amount, self.flag].map(field);
        let reply_fields = [self.expected, 1].map(field);
        let (call_fields, transcript) = if claim.has_call_arguments {
            (request_fields.as_slice(), reply_fields.to_vec())
        } else {
            (&[][..], [request_fields, reply_fields].concat())
        };
        assert_eq!(
            prepared.preimage.inputs, call_fields,
            "native call arguments for {self:?}"
        );
        assert_eq!(
            execution.preimage.inputs, call_fields,
            "honest call arguments for {self:?}"
        );
        assert_eq!(
            execution.preimage.public_transcript_inputs.get(4),
            Some(&field(self.expected)),
            "native expected amount for {self:?}"
        );
        assert_eq!(
            execution.preimage.private_transcript, transcript,
            "honest private transcript for {self:?}"
        );
        let reply_start = transcript.len() - reply_fields.len();
        execution.preimage.private_transcript[reply_start..]
            .copy_from_slice(&[self.reply_amount, self.reply_flag].map(field));
        assert_eq!(
            prepared.preimage.private_transcript, execution.preimage.private_transcript,
            "native private transcript for {self:?}"
        );
        let checked = check_outcome(&execution, &claim.circuit, expected_success);
        let proof = prover.verify(&claim.circuit, &execution, expected_success);
        execution.preimage.private_transcript[reply_start..].copy_from_slice(&reply_fields);
        checked?;
        proof
    }
}

fn check_outcome(
    execution: &Execution,
    circuit: &CheckedCircuit,
    expected_success: bool,
) -> Result<()> {
    let checked = check(execution, circuit);
    if expected_success {
        checked?;
    } else {
        let error = checked
            .err()
            .context("native checker accepted a failed matrix row")?;
        ensure!(
            error.to_string() == "native circuit assertion or preimage check failed",
            "unexpected native rejection: {error}"
        );
    }
    Ok(())
}

fn scalar(value: u8) -> Value {
    json!(value.to_string())
}

fn field(value: u8) -> Fr {
    Fr::from(u64::from(value))
}

#[test]
#[ignore = "needs WitnessSource output, a Lean pair matrix and the K9 parameters"]
fn pair_processor_matrix() -> Result<()> {
    let artifacts = env::var_os("NOCTIUM_PAIR_ARTIFACT_DIR")
        .context("NOCTIUM_PAIR_ARTIFACT_DIR must point to the generated pair artifacts")?;
    let matrix = fs::read_to_string(
        env::var_os("NOCTIUM_PAIR_MATRIX")
            .context("NOCTIUM_PAIR_MATRIX must point to the generated pair matrix TSV")?,
    )?;
    let parameters = input_path(
        "NOCTIUM_PAIR_WITNESS_PROOF_SRS",
        "the K9 parameter file bls_midnight_2p9",
    );
    for (contract, has_call_arguments) in [("PairWitness", false), ("PairCallArguments", true)] {
        let claim = Claim::load(Path::new(&artifacts), contract, has_call_arguments)?;
        let mut prover = MatrixProver::new(&claim.circuit, &parameters, has_call_arguments)?;
        let mut lines = matrix.lines();
        for expected in BOUNDARIES {
            for amount in BOUNDARIES {
                let initial = create_state(
                    &claim.plan,
                    &Record::from([("total".into(), scalar(amount))]),
                )?;
                for flag in 0..=1 {
                    for reply_amount in [expected, expected.wrapping_add(1)] {
                        for reply_flag in 0..=1 {
                            let row = Row {
                                expected,
                                amount,
                                flag,
                                reply_amount,
                                reply_flag,
                            };
                            let label = || format!("{contract} {row:?}");
                            let status = row
                                .parse_status(lines.next().with_context(label)?)
                                .with_context(label)?;
                            row.check_host(&claim, status).with_context(label)?;
                            row.check_native(&claim, status, &initial, &mut prover)
                                .with_context(label)?;
                        }
                    }
                }
            }
        }
        ensure!(lines.next().is_none(), "extra pair matrix row");
        prover.finish()?;
    }
    Ok(())
}
