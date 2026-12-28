#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use noctium_runtime::{
    CheckedCircuit, Expr, Plan, check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state,
    host::{self, Capability, Context, Limits, Operation, Provider},
    load_circuit, prepare,
};
use refusal::refused_in;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::Path, path::PathBuf};
use transient_crypto::curve::Fr;

fn foreign(ty: &str, hex_be: &str) -> Json {
    let mut bytes = hex::decode(hex_be).unwrap();
    bytes.reverse();
    json!({"kind":"foreign", "type":ty, "bytes":bytes})
}

fn signature_with_r(case: &Json, r: &str, s: &str) -> Json {
    let ty = case["scalar"].as_str().unwrap();
    json!({"kind":"struct", "id":format!("Noctium.Crypto.{}", case["record"].as_str().unwrap()),
        "fields":[
            {"name":"r", "value":foreign(ty, r)},
            {"name":"s", "value":foreign(ty, s)},
        ]
    })
}

fn signature(case: &Json, s: &str, zero_r: bool) -> Json {
    let r = if zero_r {
        "0".repeat(64)
    } else {
        case["r"].as_str().unwrap().into()
    };
    signature_with_r(case, &r, s)
}

fn response(request: &Json, attempt: &str, value: Json) -> TypedResponse {
    serde_json::from_value(json!({
        "protocolVersion":2, "requestId":request["requestId"], "attemptId":attempt,
        "outcome":"value", "operation":request["operation"],
        "capability":request["capability"], "schema":request["schema"], "value":value,
    }))
    .unwrap()
}

fn base_context(
    attempt: &str,
    operations: Vec<Operation>,
    providers: Vec<Provider>,
    capabilities: Vec<Capability>,
) -> Context {
    Context {
        protocol_version: 1,
        namespace: "noctium".into(),
        base_revision: "r0".into(),
        attempt_id: attempt.into(),
        operations,
        providers,
        commit_capability: "commit".into(),
        limits: Limits::default(),
        capabilities: capabilities
            .into_iter()
            .chain([Capability {
                id: "commit".into(),
                namespace: "noctium".into(),
                key_prefix: "noctium/".into(),
                operations: vec![host::CAS.into()],
            }])
            .collect(),
    }
}

fn start_readable(
    control: &Json,
    inputs: BTreeMap<String, Json>,
    attempt: &str,
    entrypoint: &str,
) -> Result<(Session, Json, Json)> {
    let binding_text = control["binding"].as_str().unwrap();
    let pin = hex::encode(Sha256::digest(binding_text.as_bytes()));
    let binding: Json = serde_json::from_str(binding_text)?;
    let witness = &control["witnesses"][0];
    let operation = witness["operation"].as_str().unwrap().to_owned();
    let capability = witness["capability"].as_str().unwrap().to_owned();
    let name = witness["name"].as_str().unwrap().to_owned();
    let mut session = Session::from_json_with_invocation_target(
        control.clone(),
        inputs,
        base_context(
            attempt,
            vec![Operation {
                operation: operation.clone(),
                argument_schema: BTreeMap::new(),
                result_schema: witness["resultType"].as_str().unwrap().into(),
            }],
            vec![Provider {
                input: name,
                operation: operation.clone(),
                capability: capability.clone(),
                arguments: BTreeMap::new(),
            }],
            vec![Capability {
                id: capability,
                namespace: "noctium".into(),
                key_prefix: "lookup/".into(),
                operations: vec![operation],
            }],
        ),
        Some(&pin),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: entrypoint.into(),
        }),
    )?;
    let pending = session.advance()?;
    anyhow::ensure!(
        pending["status"] == "need_host",
        "expected named ECDSA provider"
    );
    Ok((session, pending, binding))
}

fn load(root: &Path, stem: &str) -> Result<(Json, Plan, CheckedCircuit)> {
    let control = serde_json::from_reader(fs::File::open(
        root.join(format!("{stem}.witness.control.json")),
    )?)?;
    let plan = serde_json::from_reader(fs::File::open(root.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(root.join(format!("{stem}.zkir")))?)?;
    Ok((control, plan, circuit))
}

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_NAMED_ECDSA_CORPUS_DIR"]
fn named_ecdsa_echo_and_readable_checks_match_compact() -> Result<()> {
    let root = PathBuf::from(std::env::var_os("NOCTIUM_NAMED_ECDSA_CORPUS_DIR").unwrap());
    let oracle: Json = serde_json::from_reader(fs::File::open(root.join("compact.json"))?)?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    let cases = oracle["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 2);
    assert_eq!(cases[0]["id"], "k1");
    assert_eq!(cases[1]["id"], "r1");

    let (echo_control, echo_plan, echo_circuit) =
        load(&root.join("echo-paired"), "NamedECDSACorpus.echo")?;
    let echo_binding_text = echo_control["binding"].as_str().unwrap();
    let echo_pin = hex::encode(Sha256::digest(echo_binding_text.as_bytes()));
    let echo_binding: Json = serde_json::from_str(echo_binding_text)?;
    let echo_initial = create_state(&echo_plan, &BTreeMap::new())?;
    for alternate in [false, true] {
        let signatures: BTreeMap<String, Json> = cases
            .iter()
            .map(|case| {
                let s = case[if alternate { "alternateS" } else { "s" }]
                    .as_str()
                    .unwrap();
                (
                    case["id"].as_str().unwrap().to_owned(),
                    signature(case, s, false),
                )
            })
            .collect();
        let echo_start = |values: BTreeMap<String, Json>| {
            Session::from_json_with_invocation_target(
                echo_control.clone(),
                values,
                base_context(&"a".repeat(64), vec![], vec![], vec![]),
                Some(&echo_pin),
                Some(InvocationTarget {
                    contract_address: "a".repeat(64),
                    entrypoint: "echo".into(),
                }),
            )
        };
        let mut swapped = signatures.clone();
        swapped.get_mut("k1").unwrap()["id"] = signatures["r1"]["id"].clone();
        exact::refused(echo_start(swapped), "aggregate nominal type mismatch");
        let mut echo_session = echo_start(signatures.clone())?;
        assert_eq!(echo_session.advance()?["status"], "completed");
        let completion = echo_session.private_completion(&echo_binding["nativeRelation"])?;
        let native_inputs: BTreeMap<String, Json> =
            serde_json::from_value(completion["inputs"].clone())?;
        let mut execution = prepare(
            &echo_plan,
            &native_inputs,
            &echo_initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        assert_eq!(
            check(&execution, &echo_circuit)?,
            execution.activity_schedule
        );
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([
                ("k1Result".into(), signatures["k1"].clone()),
                ("r1Result".into(), signatures["r1"].clone()),
            ])
        );
        let (commitment, randomness) = execution.preimage.communications_commitment.unwrap();
        execution.preimage.communications_commitment =
            Some((commitment + Fr::from(1u64), randomness));
        refused_in(
            "altered echo commitment accepted",
            check(&execution, &echo_circuit),
            "call arguments or returns differ from the committed communication",
        );
    }

    for (index, case) in cases.iter().enumerate() {
        let stem = case["stem"].as_str().unwrap();
        let (control, plan, circuit) = load(&root.join("readable"), stem)?;
        assert_eq!(
            plan.target.as_deref(),
            Some("midnight-ledger-10-zkir-4.0.0-rc.2")
        );
        let initial = create_state(&plan, &BTreeMap::new())?;
        let key = json!({"kind":"foreign", "type":format!("{}Point", if index == 0 { "Secp256k1" } else { "Secp256r1" }),
            "bytes":hex::decode(case["key"].as_str().unwrap())?});
        let digest = |name: &str| {
            json!({"kind":"bytes", "values":
            hex::decode(case[name].as_str().unwrap()).unwrap()})
        };
        let run = |message: Json,
                   sig: Json,
                   supplied_key: Json,
                   counter: u8,
                   expected: bool,
                   reject_wrong: bool|
         -> Result<()> {
            let attempt = format!("{:x}", counter).repeat(64);
            let (mut session, pending, binding) = start_readable(
                &control,
                BTreeMap::from([("digest".into(), message), ("key".into(), supplied_key)]),
                &attempt,
                if index == 0 { "k1" } else { "r1" },
            )?;
            assert_eq!(pending["request"]["name"], case["provider"]);
            assert_eq!(pending["request"]["arguments"], json!([]));
            if reject_wrong {
                let other = &cases[1 - index];
                let mut wrong_nominal = sig.clone();
                wrong_nominal["id"] = json!(format!(
                    "Noctium.Crypto.{}",
                    other["record"].as_str().unwrap()
                ));
                exact::refused(
                    session.resume_typed(response(&pending["request"], &attempt, wrong_nominal)),
                    "aggregate nominal type mismatch",
                );
                assert_eq!(session.advance()?, pending);
                let mut wrong_curve = sig.clone();
                wrong_curve["fields"][0]["value"] = foreign(
                    other["scalar"].as_str().unwrap(),
                    other["r"].as_str().unwrap(),
                );
                exact::refused(
                    session.resume_typed(response(&pending["request"], &attempt, wrong_curve)),
                    "aggregate curve value type mismatch",
                );
                assert_eq!(session.advance()?, pending);
            }
            session.resume_typed(response(&pending["request"], &attempt, sig))?;
            let terminal = session.advance()?;
            assert_eq!(terminal["status"], "completed", "{}", case["id"]);
            let completion = session.private_completion(&binding["nativeRelation"])?;
            let native_inputs: BTreeMap<String, Json> =
                serde_json::from_value(completion["inputs"].clone())?;
            let mut execution = prepare(
                &plan,
                &native_inputs,
                &initial,
                &ledger::structure::INITIAL_PARAMETERS,
                coin_structure::contract::ContractAddress::default(),
            )?;
            assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
            assert_eq!(execution.returns_json()["signatureValid"], expected);
            if expected {
                let mut changed = plan.clone();
                changed.returns[0].expression = Expr::Bool { value: false };
                refused_in(
                    "altered accepted Bool passed the original relation",
                    prepare(
                        &changed,
                        &native_inputs,
                        &initial,
                        &ledger::structure::INITIAL_PARAMETERS,
                        coin_structure::contract::ContractAddress::default(),
                    )?
                    .preimage
                    .check(circuit.as_ir()),
                    "Communications commitment mismatch",
                );
            }
            let (commitment, randomness) = execution.preimage.communications_commitment.unwrap();
            execution.preimage.communications_commitment =
                Some((commitment + Fr::from(1u64), randomness));
            refused_in(
                "committed Bool was unbound",
                check(&execution, &circuit),
                "call arguments or returns differ from the committed communication",
            );
            Ok(())
        };
        let mut counter = 1u8;
        for s in [
            case["s"].as_str().unwrap(),
            case["alternateS"].as_str().unwrap(),
        ] {
            run(
                digest("digest"),
                signature(case, s, false),
                key.clone(),
                counter,
                true,
                counter == 1,
            )?;
            counter += 1;
            run(
                digest("changedDigest"),
                signature(case, s, false),
                key.clone(),
                counter,
                false,
                false,
            )?;
            counter += 1;
        }
        run(
            digest("digest"),
            signature(case, case["s"].as_str().unwrap(), true),
            key.clone(),
            counter,
            false,
            false,
        )?;
        counter += 1;
        // Compact 0.38.0 aborts here. Its main branch returns false since commit 684e9b0.
        run(
            digest("digest"),
            signature(case, &"0".repeat(64), false),
            key.clone(),
            counter,
            false,
            false,
        )?;
        counter += 1;

        let reduction = &case["digestReduction"];
        let reduction_key = json!({"kind":"foreign", "type":format!("{}Point", if index == 0 { "Secp256k1" } else { "Secp256r1" }),
            "bytes":hex::decode(reduction["key"].as_str().unwrap())?});
        let reduction_signature = signature_with_r(
            case,
            reduction["r"].as_str().unwrap(),
            reduction["s"].as_str().unwrap(),
        );
        for (name, expected) in [
            ("zero", true),
            ("order", true),
            ("orderPlusOne", false),
            ("reversedOrder", false),
        ] {
            assert_eq!(reduction["results"][name], expected);
            let digest_bytes = hex::decode(reduction["digests"][name].as_str().unwrap())?;
            assert_eq!(digest_bytes.len(), 32);
            run(
                json!({"kind":"bytes", "values":digest_bytes}),
                reduction_signature.clone(),
                reduction_key.clone(),
                counter,
                expected,
                false,
            )?;
            counter += 1;
        }
    }
    Ok(())
}
