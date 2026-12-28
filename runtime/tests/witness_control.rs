#[path = "common/refusal.rs"]
mod refusal;
use noctium_runtime::{
    control::{InvocationTarget, Session, TypedResponse},
    host::{self, Capability, Context, Limits, Operation, Provider},
    witness::{Parameter, WitnessSignature},
};
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

#[test]
#[ignore = "requires fresh MixedFabHashToCurve artifacts in NOCTIUM_HASH_TO_CURVE_FAB_DIR"]
fn typed_witness_hash_to_curve_matches_compact() -> anyhow::Result<()> {
    use coin_structure::contract::ContractAddress;
    use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
    use std::{fs, path::PathBuf};
    use transient_crypto::curve::Fr;

    let root = PathBuf::from(std::env::var("NOCTIUM_HASH_TO_CURVE_FAB_DIR")?);
    let stem = "MixedFabHashToCurve.hashFromWitness";
    let control = fs::read_to_string(root.join(format!("{stem}.witness.control.json")))?;
    let plan: Plan =
        serde_json::from_reader(fs::File::open(root.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(root.join(format!("{stem}.zkir")))?)?;
    let initial = create_state(&plan, &BTreeMap::new())?;

    for (counter, x, y) in [
        (
            257u64,
            "28795585433567012869963935944812663991492396026676757706215428925031281335525",
            "22332899933082389804809036260506171817896244000051913394706757537977492146276",
        ),
        (
            258,
            "29703381369117037955354524975024459739721474734473359661960630795432392269544",
            "27301738739419332019240484823733146733474981258073086105370655572681570990521",
        ),
    ] {
        let attempt = if counter == 257 { "a" } else { "b" }.repeat(64);
        let (mut session, control) = bound_session(
            &control,
            BTreeMap::from([("counterArg".into(), json!(counter.to_string()))]),
            &attempt,
        );
        let pending = session.advance()?;
        let request = &pending["request"];
        assert_eq!(pending["status"], "need_host");
        assert_eq!(request["name"], "loadMixedFabPayload");
        assert_eq!(
            session.private_request()?["arguments"]["counterArg"],
            counter.to_string()
        );
        let payload = json!({"kind":"struct", "id":"MixedFabHashToCurve.FabPayload", "fields":[
            {"name":"octets", "value":{"kind":"bytes", "values": (1u8..=32).collect::<Vec<_>>()}},
            {"name":"flag", "value":{"kind":"bool", "value":true}},
            {"name":"counter", "value":{"kind":"uint", "maximum":"65535", "value":counter.to_string()}},
            {"name":"marker", "value":{"kind":"enum", "id":"MixedFabHashToCurve.LeafMarker",
                "variant":"Only", "fields":[]}},
            {"name":"anchor", "value":{"kind":"native", "value":"42"}}
        ]});
        let mut malformed = payload.clone();
        malformed["fields"][2]["value"]["value"] = json!("65536");
        refused(
            session.resume_typed(reply(request, &attempt, "value", Some(malformed))),
            "aggregate scalar outside declared range",
        );
        assert_eq!(session.advance()?, pending);
        session.resume_typed(reply(request, &attempt, "value", Some(payload)))?;
        let point = json!({"kind":"jubjubPoint", "x":x, "y":y});
        let completed = session.advance()?;
        assert_eq!(completed["status"], "completed");
        assert_eq!(completed["result"], point);

        let completion = session.private_completion(&binding(&control)["nativeRelation"])?;
        let inputs = serde_json::from_value(completion["inputs"].clone())?;
        let mut execution = prepare(
            &plan,
            &inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.returns_json()["pointResult"], point);
        let field = execution
            .preimage
            .private_transcript
            .iter_mut()
            .find(|field| **field == Fr::from(counter))
            .expect("bound private provider counter");
        *field = Fr::from(if counter == 257 { 258u64 } else { 257u64 });
        refused(
            execution.preimage.check(circuit.as_ir()),
            "Communications commitment mismatch",
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh Sha512Fab Lean artifacts"]
fn typed_fab_digests_use_the_provider_record_in_host_and_native_execution() -> anyhow::Result<()> {
    use coin_structure::contract::ContractAddress;
    use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
    use std::{fs, path::PathBuf};

    let root = PathBuf::from(std::env::var_os("NOCTIUM_SHA512_FAB_DIR").unwrap());
    let stem = "Sha512Fab.hashHosted";
    let control = fs::read_to_string(root.join(format!("{stem}.witness.control.json")))?;
    let sha = json!({"kind":"bytes", "values": hex::decode(
        "6f2b8bc408127949730a24dd6a4b5562a8ec69a7d895a79329c13976447a1c948c4a84e6d070af7e02ea37d89408d1a0679dee79fd6c3cb40e548e4438b7bfae"
    )?});
    let keccak = json!({"kind":"bytes", "values": hex::decode(
        "0a3cf3d2108f7463f9ef5896ebfd31c7fcdde34ac2171cc6b3c48f28d03e8683"
    )?});
    let payload = json!({"kind":"struct", "id":"Sha512Fab.Payload", "fields":[
        {"name":"octets", "value":{"kind":"bytes", "values": (1u8..=32).collect::<Vec<_>>()}},
        {"name":"flag", "value":{"kind":"bool", "value":true}},
        {"name":"counter", "value":{"kind":"uint", "maximum":"65535", "value":"257"}},
        {"name":"anchor", "value":{"kind":"native", "value":"42"}}
    ]});
    let attempt = "a".repeat(64);
    let (mut session, _) = bound_session(
        &control,
        BTreeMap::from([
            ("expectedSha".into(), sha.clone()),
            ("expectedKeccak".into(), keccak.clone()),
        ]),
        &attempt,
    );
    let pending = session.advance()?;
    assert_eq!(pending["status"], "need_host");
    let request = &pending["request"];
    let mut wrong_schema = payload.clone();
    wrong_schema["id"] = json!("Sha512Fab.Other");
    refused(
        session.resume_typed(reply(request, &attempt, "value", Some(wrong_schema))),
        "aggregate nominal type mismatch",
    );
    assert_eq!(session.advance()?, pending);
    session.resume_typed(reply(request, &attempt, "value", Some(payload)))?;
    assert_eq!(session.advance()?["status"], "completed");
    let relation_bytes = fs::read(root.join(format!("{stem}.zkir")))?;
    let relation = serde_json::from_slice(&relation_bytes)?;
    let completion = session.private_completion(&relation)?;
    let inputs = serde_json::from_value(completion["inputs"].clone())?;
    let circuit = load_circuit(relation_bytes.as_slice())?;
    let plan: Plan = serde_json::from_slice(&fs::read(root.join(format!("{stem}.impact.json")))?)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let execution = prepare(
        &plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    let result = execution.returns_json();
    assert_eq!(result["shaDigest"], sha);
    assert_eq!(result["keccakDigest"], keccak);
    Ok(())
}

#[test]
#[ignore = "requires fresh HelperPersistentFab artifacts"]
fn named_persistent_fab_hash_matches_direct_hash_with_a_private_provider() -> anyhow::Result<()> {
    use coin_structure::contract::ContractAddress;
    use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
    use std::{fs, path::PathBuf};

    let root = PathBuf::from(std::env::var("NOCTIUM_HELPER_PERSISTENT_FAB_DIR")?);
    let stem = "HelperPersistentFab.PersistentFabHelper.hash";
    let control = fs::read_to_string(root.join(format!("{stem}.witness.control.json")))?;
    let payload = json!({"kind":"struct", "id":"HelperPersistentFab.Payload", "fields":[
        {"name":"inner", "value":{"kind":"struct", "id":"HelperPersistentFab.Inner", "fields":[
            {"name":"label", "value":{"kind":"bytes", "values":[10,11]}},
            {"name":"active", "value":{"kind":"bool", "value":true}},
            {"name":"amount", "value":{"kind":"uint", "maximum":"65535", "value":"258"}}
        ]}},
        {"name":"anchor", "value":{"kind":"native", "value":"77"}}
    ]});
    let attempt = "b".repeat(64);
    let (mut session, control) = bound_session(&control, BTreeMap::new(), &attempt);
    let pending = session.advance()?;
    assert_eq!(pending["status"], "need_host");
    assert_eq!(
        pending["request"]["name"],
        "HelperPersistentFab.nestedPayload"
    );
    session.resume_typed(reply(&pending["request"], &attempt, "value", Some(payload)))?;
    assert_eq!(session.advance()?["status"], "completed");

    let completion = session.private_completion(&binding(&control)["nativeRelation"])?;
    let inputs = serde_json::from_value(completion["inputs"].clone())?;
    let plan: Plan =
        serde_json::from_reader(fs::File::open(root.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(root.join(format!("{stem}.zkir")))?)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let execution = prepare(
        &plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    let mut preimage = [0; 37];
    preimage[..6].copy_from_slice(&[10, 11, 1, 2, 1, 77]);
    let expected = json!({"kind":"bytes", "values": Sha256::digest(preimage).to_vec()});
    assert_eq!(execution.returns_json()["result"], expected);
    Ok(())
}

#[test]
#[ignore = "requires fresh TypedCallArguments Lean artifacts"]
fn hosted_arguments_move_to_the_native_header_without_changing_provider_inputs() {
    use coin_structure::contract::ContractAddress;
    use ledger::structure::INITIAL_PARAMETERS;
    use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
    use std::{fs, path::PathBuf};
    use transient_crypto::curve::Fr;

    let root = PathBuf::from(std::env::var_os("NOCTIUM_HOSTED_CALL_ARTIFACTS").unwrap());
    let stem = "HostedCallArguments.review";
    let control = fs::read_to_string(root.join(format!("{stem}.witness.control.json"))).unwrap();
    let plan: Plan =
        serde_json::from_slice(&fs::read(root.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap();
    let relation_bytes = fs::read(root.join(format!("{stem}.zkir"))).unwrap();
    let circuit = load_circuit(relation_bytes.as_slice()).unwrap();
    let relation = serde_json::from_slice(&relation_bytes).unwrap();
    let payload: Vec<u8> = (0..33).collect();
    let byte_input = json!({"kind":"bytes","values":payload});
    let inputs = BTreeMap::from([
        ("amount".into(), json!("32")),
        ("payload".into(), byte_input.clone()),
        ("zeroBound".into(), json!("0")),
        ("emptyPayload".into(), json!({"kind":"bytes","values":[]})),
        ("salt".into(), json!("7")),
    ]);
    let attempt = "e".repeat(64);
    let (mut session, plan_json) = bound_session(&control, inputs.clone(), &attempt);
    let pending = session.advance().unwrap();
    assert_eq!(pending["status"], "need_host");
    let private = session.private_request().unwrap();
    assert_eq!(private["arguments"]["payload"], byte_input);
    assert_eq!(private["arguments"]["amount"], "32");
    session
        .resume_typed(reply(
            &pending["request"],
            &attempt,
            "value",
            Some(json!(true)),
        ))
        .unwrap();
    let done = session.advance().unwrap();
    assert_eq!(done["status"], "completed");
    let completion = session.private_completion(&relation).unwrap();
    let native_inputs = serde_json::from_value(completion["inputs"].clone()).unwrap();
    let state = create_state(&plan, &BTreeMap::new()).unwrap();
    let mut execution = prepare(
        &plan,
        &native_inputs,
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .unwrap();
    check(&execution, &circuit).unwrap();
    let mut low = [0; 32];
    low[..31].copy_from_slice(&payload[..31]);
    assert_eq!(
        execution.preimage.inputs,
        [
            Fr::from(31 + 32 * 256u64),
            Fr::from_le_bytes(&low).unwrap(),
            Fr::from(32u64),
            Fr::from(0u64),
        ],
    );
    assert_eq!(
        execution.preimage.private_transcript,
        [Fr::from(7u64), Fr::from(1u64)]
    );
    assert_eq!(execution.returns_json()["approval"], true);
    execution.preimage.inputs[2] = Fr::from(31u64);
    refused(
        execution.preimage.check(circuit.as_ir()),
        "Failed direct assertion",
    );

    let mut reordered = binding(&plan_json);
    reordered["callInputs"].as_array_mut().unwrap().swap(0, 1);
    let mut altered = plan_json;
    let binding_text = reordered.to_string();
    let digest = hex::encode(Sha256::digest(binding_text.as_bytes()));
    altered["binding"] = json!(binding_text);
    let context = source_context(&signatures(&altered), &attempt);
    let result = Session::from_json_with_invocation_target(
        altered,
        inputs,
        context,
        Some(&digest),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "review".into(),
        }),
    );
    let Err(error) = result else {
        panic!("reordered call header accepted")
    };
    assert!(
        error.to_string().contains("native circuit inputs"),
        "{error:#}"
    );
}

#[test]
fn byte_witness_state_and_hash_helpers_bind_account_ciphertext_and_memo() {
    use noctium_runtime::{
        Plan, canonical_field, check, create_state, field_decimal, field_value, load_circuit,
        prepare,
    };
    use num_bigint::BigUint;
    use onchain_runtime::state::StateValue;
    use transient_crypto::curve::{EmbeddedFr, EmbeddedGroupAffine, Fr};

    let source =
        include_str!("fixtures/hash-witness/321/HashWitness.register.witness.control.json");
    let plan: Json = serde_json::from_str(source).unwrap();
    let native_plan: Plan = serde_json::from_str(include_str!(
        "fixtures/hash-witness/321/HashWitness.register.impact.json"
    ))
    .unwrap();
    let circuit: &[u8] = include_bytes!("fixtures/hash-witness/321/HashWitness.register.zkir");
    let circuit = load_circuit(circuit).unwrap();
    let account_secret = [0x11u8; 32];
    let encryption_secret = [0x22u8; 32];
    let seed = [0x33u8; 32];
    let bytes = |value: &[u8]| json!({"kind":"bytes", "values":value});
    let tag = |text: &str| {
        let mut value = [0u8; 32];
        value[..text.len()].copy_from_slice(text.as_bytes());
        value
    };
    let pair_hash = |left: &[u8], right: &[u8]| -> Vec<u8> {
        let mut hash = Sha256::new();
        hash.update(left);
        hash.update(right);
        hash.finalize().to_vec()
    };
    let field = |digest: &[u8]| {
        canonical_field(&BigUint::from_bytes_le(&digest[..31]).to_string()).unwrap()
    };
    let scalar = |digest: &[u8]| EmbeddedFr::try_from(field(digest)).unwrap();
    let account: [u8; 32] = Sha256::digest(account_secret).into();
    let secret = scalar(&pair_hash(
        &tag("ElGamal:secretToScalar"),
        &encryption_secret,
    ));
    let balance_r = scalar(&pair_hash(&seed, &tag("Noctium:balance")));
    let memo_r = scalar(&pair_hash(&seed, &tag("Noctium:memo")));
    let generator = EmbeddedGroupAffine::generator();
    let recipient = generator * secret;
    let c1 = generator * balance_r;
    let c2 = generator * EmbeddedFr::from(3u64) + recipient * balance_r;
    let ephemeral = generator * memo_r;
    let shared = recipient * memo_r;
    let point_digest = Sha256::digest(
        [
            shared.x().unwrap().as_le_bytes(),
            shared.y().unwrap().as_le_bytes(),
        ]
        .concat(),
    );
    let memo = Fr::from(3u64) + field(&pair_hash(&point_digest, &tag("Noctium:memo:amount")));
    let expected = [
        c1.x().unwrap(),
        c1.y().unwrap(),
        c2.x().unwrap(),
        c2.y().unwrap(),
        ephemeral.x().unwrap(),
        ephemeral.y().unwrap(),
        memo,
    ];
    for altered_account in [false, true] {
        let mut supplied_account = account;
        if altered_account {
            supplied_account[31] ^= 1;
        }
        let inputs = BTreeMap::from([
            ("account".into(), bytes(&supplied_account)),
            (
                "recipient".into(),
                json!({"kind":"jubjubPoint", "x":field_decimal(recipient.x().unwrap()), "y":field_decimal(recipient.y().unwrap())}),
            ),
        ]);
        let attempt = if altered_account { "d" } else { "e" }.repeat(64);
        let mut context = source_context(&signatures(&plan), &attempt);
        context
            .capabilities
            .iter_mut()
            .find(|capability| capability.id == "commit")
            .unwrap()
            .key_prefix = "noctium/Wallet/".into();
        let digest = hex::encode(Sha256::digest(plan["binding"].as_str().unwrap().as_bytes()));
        let mut session = Session::from_json_with_invocation_target(
            plan.clone(),
            inputs,
            context,
            Some(&digest),
            Some(InvocationTarget {
                contract_address: "a".repeat(64),
                entrypoint: "register".into(),
            }),
        )
        .unwrap();
        loop {
            let status = session.advance().unwrap();
            if status["status"] != "need_host" {
                assert_eq!(
                    status["status"],
                    if altered_account {
                        "failed"
                    } else {
                        "completed"
                    },
                    "{status}"
                );
                break;
            }
            let request = &status["request"];
            let value = if request["operation"] == host::READ {
                let private = session.private_request().unwrap();
                match private["arguments"]["key"].as_str().unwrap() {
                    "noctium/Wallet/accountSecret" => bytes(&account_secret),
                    "noctium/Wallet/encryptionSecret" => bytes(&encryption_secret),
                    other => panic!("unexpected private read {other}"),
                }
            } else {
                match request["name"].as_str().unwrap() {
                    "randomnessSeed" => bytes(&seed),
                    "plaintext" => json!("3"),
                    other => panic!("unexpected provider {other}"),
                }
            };
            session
                .resume_typed(reply(request, &attempt, "value", Some(value)))
                .unwrap();
        }
        let relation = binding(&plan)["nativeRelation"].clone();
        if altered_account {
            refused(
                session.private_completion(&relation),
                "native witness inputs require a completed bound execution",
            );
            continue;
        }
        let completion = session.private_completion(&relation).unwrap();
        assert_eq!(
            completion["hostWrites"]["noctium/Wallet/lastSeed"]["value"],
            bytes(&seed)
        );
        let names = ["c1x", "c1y", "c2x", "c2y", "memoX", "memoY", "memoAmount"];
        let initial = create_state(
            &native_plan,
            &names
                .iter()
                .map(|name| ((*name).into(), json!("0")))
                .collect(),
        )
        .unwrap();
        let native_inputs = serde_json::from_value(completion["inputs"].clone()).unwrap();
        let execution = prepare(
            &native_plan,
            &native_inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
        .unwrap();
        check(&execution, &circuit).unwrap();
        let StateValue::Array(state) = execution.after.state.get_ref() else {
            panic!("expected state array")
        };
        for (index, expected) in expected.into_iter().enumerate() {
            let StateValue::Cell(cell) = state.get(index).unwrap() else {
                panic!("expected ciphertext cell")
            };
            assert_eq!(**cell, field_value(expected));
        }
    }
}

#[test]
fn witness_backed_curve_helpers_bind_elgamal_outputs_and_reject_a_wrong_key() {
    use noctium_runtime::{
        Plan, check, create_state, field_decimal, field_value, load_circuit, prepare,
    };
    use onchain_runtime::state::StateValue;
    use transient_crypto::curve::{EmbeddedFr, EmbeddedGroupAffine};

    let source =
        include_str!("fixtures/curve-helpers/321/CurveHelpers.encrypt.witness.control.json");
    let native_plan: Plan = serde_json::from_str(include_str!(
        "fixtures/curve-helpers/321/CurveHelpers.encrypt.impact.json"
    ))
    .unwrap();
    let circuit: &[u8] = include_bytes!("fixtures/curve-helpers/321/CurveHelpers.encrypt.zkir");
    let circuit = load_circuit(circuit).unwrap();
    let generator = EmbeddedGroupAffine::generator();
    let recipient = generator * EmbeddedFr::from(7u64);
    for key in [7u64, 8] {
        let inputs = BTreeMap::from([(
            "recipient".into(),
            json!({"kind":"jubjubPoint", "x":field_decimal(recipient.x().unwrap()), "y":field_decimal(recipient.y().unwrap())}),
        )]);
        let attempt = format!("{key:064x}");
        let (mut session, plan) = bound_session(source, inputs, &attempt);
        loop {
            let status = session.advance().unwrap();
            if status["status"] != "need_host" {
                assert_eq!(
                    status["status"],
                    if key == 7 { "completed" } else { "failed" },
                    "{status}"
                );
                break;
            }
            let request = &status["request"];
            let value = match request["name"].as_str().unwrap() {
                "secret" => key,
                "randomness" => 11,
                "plaintext" => 3,
                other => panic!("unexpected provider {other}"),
            };
            session
                .resume_typed(reply(
                    request,
                    &attempt,
                    "value",
                    Some(json!(value.to_string())),
                ))
                .unwrap();
        }
        let relation = binding(&plan)["nativeRelation"].clone();
        if key != 7 {
            refused(
                session.private_completion(&relation),
                "native witness inputs require a completed bound execution",
            );
            continue;
        }
        let completion = session.private_completion(&relation).unwrap();
        let native_inputs = serde_json::from_value(completion["inputs"].clone()).unwrap();
        let initial = create_state(
            &native_plan,
            &BTreeMap::from([
                ("c1x".into(), json!("0")),
                ("c1y".into(), json!("0")),
                ("c2x".into(), json!("0")),
                ("c2y".into(), json!("0")),
            ]),
        )
        .unwrap();
        let execution = prepare(
            &native_plan,
            &native_inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
        .unwrap();
        check(&execution, &circuit).unwrap();
        let StateValue::Array(state) = execution.after.state.get_ref() else {
            panic!("expected state array")
        };
        let c1 = generator * EmbeddedFr::from(11u64);
        let c2 = generator * EmbeddedFr::from(80u64);
        for (index, expected) in [
            c1.x().unwrap(),
            c1.y().unwrap(),
            c2.x().unwrap(),
            c2.y().unwrap(),
        ]
        .into_iter()
        .enumerate()
        {
            let StateValue::Cell(cell) = state.get(index).unwrap() else {
                panic!("expected ciphertext cell")
            };
            assert_eq!(**cell, field_value(expected));
        }
    }
}

#[test]
fn typed_curve_witnesses_keep_private_values_and_feed_the_native_relation() {
    use noctium_runtime::{Plan, check, create_state, field_decimal, load_circuit, prepare};
    use transient_crypto::curve::{EmbeddedFr, EmbeddedGroupAffine};

    let source = include_str!("fixtures/curve-witness/321/CurveWitness.claim.witness.control.json");
    let plan: Json = serde_json::from_str(source).unwrap();
    let scalar = json!({"kind":"jubjubScalar","value":"7"});
    let p = EmbeddedGroupAffine::generator() * EmbeddedFr::from(7u64);
    let point = json!({"kind":"jubjubPoint", "x":field_decimal(p.x().unwrap()), "y":field_decimal(p.y().unwrap())});
    let inputs = plan["inputs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|input| {
            let value = match input["type"].as_str().unwrap() {
                "JubjubScalar" => scalar.clone(),
                "JubjubPoint" => point.clone(),
                other => panic!("unexpected source type {other}"),
            };
            (input["name"].as_str().unwrap().to_owned(), value)
        })
        .collect();
    let attempt = "c".repeat(64);
    let (mut session, _) = bound_session(source, inputs, &attempt);
    let mut seen = BTreeSet::new();
    loop {
        let status = session.advance().unwrap();
        if status["status"] == "completed" {
            assert_eq!(status["result"], true);
            break;
        }
        assert_eq!(status["status"], "need_host");
        let request = &status["request"];
        let schema = request["schema"].as_str().unwrap();
        seen.insert(schema.to_owned());
        let value = match schema {
            "JubjubScalar" => scalar.clone(),
            "JubjubPoint" => {
                let invalid = json!({"kind":"jubjubPoint","x":"0","y":"0"});
                refused(
                    session.resume_typed(reply(request, &attempt, "value", Some(invalid))),
                    "invalid Jubjub point",
                );
                point.clone()
            }
            other => panic!("unexpected provider result {other}"),
        };
        let private = session.private_request().unwrap();
        assert_eq!(
            private["arguments"]
                .as_object()
                .unwrap()
                .values()
                .next()
                .unwrap(),
            &value
        );
        session
            .resume_typed(reply(request, &attempt, "value", Some(value)))
            .unwrap();
    }
    assert_eq!(
        seen,
        BTreeSet::from(["JubjubScalar".into(), "JubjubPoint".into()])
    );
    let relation = binding(&plan)["nativeRelation"].clone();
    let completion = session.private_completion(&relation).unwrap();
    let native_inputs = completion["inputs"]
        .as_object()
        .unwrap()
        .iter()
        .map(|(name, value)| (name.clone(), value.clone()))
        .collect();
    let native_plan: Plan = serde_json::from_str(include_str!(
        "fixtures/curve-witness/321/CurveWitness.claim.impact.json"
    ))
    .unwrap();
    let initial = create_state(&native_plan, &BTreeMap::new()).unwrap();
    let execution = prepare(
        &native_plan,
        &native_inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
    .unwrap();
    let circuit =
        load_circuit(&include_bytes!("fixtures/curve-witness/321/CurveWitness.claim.zkir")[..])
            .unwrap();
    check(&execution, &circuit).unwrap();
}

const SCALAR_PLAN: &str =
    include_str!("fixtures/witness/321/TypedWitness.ScalarWitness.claim.witness.control.json");
const PAIR_PLAN: &str =
    include_str!("fixtures/witness/321/TypedWitness.PairWitness.claim.witness.control.json");
const UNIT_PLAN: &str =
    include_str!("fixtures/witness/321/TypedWitness.unitRelation.witness.control.json");
const EMPTY_PLAN: &str =
    include_str!("fixtures/witness/321/TypedWitness.emptyRelation.witness.control.json");

fn signatures(plan: &Json) -> Vec<WitnessSignature> {
    plan["witnesses"]
        .as_array()
        .unwrap()
        .iter()
        .map(|value| WitnessSignature {
            name: value["name"].as_str().unwrap().to_owned(),
            operation: value["operation"].as_str().unwrap().to_owned(),
            capability: value["capability"].as_str().unwrap().to_owned(),
            parameters: value["parameters"]
                .as_array()
                .unwrap()
                .iter()
                .map(|parameter| Parameter {
                    name: parameter["name"].as_str().unwrap().to_owned(),
                    type_token: parameter["type"].as_str().unwrap().to_owned(),
                })
                .collect(),
            result_type: value["resultType"].as_str().unwrap().to_owned(),
            private_key: value["privateKey"].as_str().map(str::to_owned),
        })
        .collect()
}

fn source_context(signatures: &[WitnessSignature], attempt_id: &str) -> Context {
    let mut operations = BTreeMap::<String, Operation>::new();
    let mut providers = Vec::new();
    let mut capability_map = BTreeMap::<String, (String, BTreeSet<String>)>::new();
    for signature in signatures {
        let mut arguments: BTreeMap<_, _> = signature
            .parameters
            .iter()
            .map(|parameter| (parameter.name.clone(), parameter.type_token.clone()))
            .collect();
        if signature.operation == host::READ {
            arguments.insert("key".into(), "Key".into());
        }
        let operation = Operation {
            operation: signature.operation.clone(),
            argument_schema: arguments,
            result_schema: signature.result_type.clone(),
        };
        if let Some(previous) = operations.insert(signature.operation.clone(), operation) {
            assert_eq!(
                previous.argument_schema,
                operations[&signature.operation].argument_schema
            );
            if signature.operation == host::READ && previous.result_schema != signature.result_type
            {
                operations.get_mut(host::READ).unwrap().result_schema =
                    host::SOURCE_CELL_TYPE.into();
            } else {
                assert_eq!(previous.result_schema, signature.result_type);
            }
        }
        let prefix = signature
            .private_key
            .as_deref()
            .map(|key| match key.rsplit_once('/') {
                Some((root, _)) => format!("{root}/"),
                None => key.to_owned(),
            })
            .unwrap_or_else(|| "lookup/".into());
        let entry = capability_map
            .entry(signature.capability.clone())
            .or_insert_with(|| (prefix.clone(), BTreeSet::new()));
        assert_eq!(entry.0, prefix);
        entry.1.insert(signature.operation.clone());
        if signature.private_key.is_some() {
            entry.1.insert(host::STAGE.into());
        }
        providers.push(Provider {
            input: signature.name.clone(),
            operation: signature.operation.clone(),
            capability: signature.capability.clone(),
            arguments: signature
                .private_key
                .as_ref()
                .map(|key| BTreeMap::from([("key".into(), json!(key))]))
                .unwrap_or_default(),
        });
    }
    let private = capability_map
        .entry("private".into())
        .or_insert_with(|| ("cache/".into(), BTreeSet::new()));
    assert_eq!(private.0, "cache/");
    private.1.insert(host::STAGE.into());
    let mut capabilities = capability_map
        .into_iter()
        .map(|(id, (key_prefix, operations))| Capability {
            id,
            namespace: "noctium".into(),
            key_prefix,
            operations: operations.into_iter().collect(),
        })
        .collect::<Vec<_>>();
    capabilities.push(Capability {
        id: "commit".into(),
        namespace: "noctium".into(),
        key_prefix: "cache/".into(),
        operations: vec![host::CAS.into()],
    });
    Context {
        protocol_version: 1,
        namespace: "noctium".into(),
        base_revision: "preview-r0".into(),
        attempt_id: attempt_id.into(),
        capabilities,
        operations: operations.into_values().collect(),
        providers,
        commit_capability: "commit".into(),
        limits: Limits::default(),
    }
}

fn bound_session(
    plan_text: &str,
    inputs: BTreeMap<String, Json>,
    attempt_id: &str,
) -> (Session, Json) {
    let plan: Json = serde_json::from_str(plan_text).unwrap();
    let digest = hex::encode(Sha256::digest(plan["binding"].as_str().unwrap().as_bytes()));
    let context = source_context(&signatures(&plan), attempt_id);
    let target = binding(&plan)["target"]["entrypoint"]
        .as_str()
        .map(str::to_owned)
        .unwrap_or_else(|| plan["name"].as_str().unwrap().to_owned());
    let session = Session::from_json_with_invocation_target(
        plan.clone(),
        inputs,
        context,
        Some(&digest),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: target,
        }),
    )
    .unwrap();
    (session, plan)
}

fn binding(plan: &Json) -> Json {
    serde_json::from_str(plan["binding"].as_str().unwrap()).unwrap()
}

fn reply_json(request: &Json, attempt_id: &str, outcome: &str, value: Option<Json>) -> Json {
    let mut response = json!({
        "protocolVersion": 2,
        "requestId": request["requestId"],
        "attemptId": attempt_id,
        "outcome": outcome,
        "operation": request["operation"],
        "capability": request["capability"],
        "schema": request["schema"],
    });
    if outcome == "value" {
        response["value"] = value.unwrap();
    } else {
        response["error"] = json!({"code":"provider_failed"});
    }
    response
}

fn reply(request: &Json, attempt_id: &str, outcome: &str, value: Option<Json>) -> TypedResponse {
    serde_json::from_value(reply_json(request, attempt_id, outcome, value)).unwrap()
}

fn scalar_inputs() -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("expected".into(), json!("14")),
        ("seed".into(), json!("7")),
    ])
}

fn respond_scalar(session: &mut Session, request: &Json, attempt_id: &str) {
    let name = request["name"].as_str().unwrap();
    let value = match name {
        "cache" => session.private_request().unwrap()["invocationWrites"]["cache/last"]["value"]
            .as_str()
            .map(str::to_owned)
            .map(Json::String)
            .unwrap_or_else(|| json!("0")),
        "lookup" => json!("14"),
        _ => panic!("unexpected provider name"),
    };
    session
        .resume_typed(reply(request, attempt_id, "value", Some(value)))
        .unwrap();
}

#[test]
#[ignore = "requires fresh TypedWitness artifacts in NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS"]
fn emitted_scalar_control_checks_independent_replies() -> anyhow::Result<()> {
    let artifacts =
        std::path::PathBuf::from(std::env::var("NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS")?);
    let source = std::fs::read_to_string(
        artifacts.join("TypedWitness.ScalarWitness.claim.witness.control.json"),
    )?;
    let staged = json!({"cache/last": {"type": "UIntRange<256>", "value": "1"}});

    for (attempt_digit, lookups, expected_status) in [
        ("a", ["14", "14"], "completed"),
        ("b", ["12", "14"], "failed"),
        ("c", ["14", "13"], "failed"),
        ("d", ["12", "13"], "failed"),
    ] {
        let attempt = attempt_digit.repeat(64);
        let (mut session, plan) = bound_session(&source, scalar_inputs(), &attempt);
        let relation = &binding(&plan)["nativeRelation"];
        let mut request_ids = BTreeSet::new();

        for (name, value) in [
            ("cache", "1"),
            ("cache", "1"),
            ("lookup", lookups[0]),
            ("cache", "1"),
            ("lookup", lookups[1]),
        ] {
            let pending = session.advance()?;
            assert_eq!(pending["status"], "need_host");
            let request = &pending["request"];
            assert_eq!(request["name"], name);
            assert!(request_ids.insert(request["requestId"].as_str().unwrap().to_owned()));
            let private = session.private_request()?;
            assert_eq!(private["invocationWrites"], staged);

            if name == "cache" {
                assert_eq!(private["arguments"]["key"], "cache/last");
                let wrong = reply(request, &attempt, "value", Some(json!("0")));
                refused_in(
                    "cache reply must match the staged value",
                    session.resume_typed(wrong),
                    "invalid host response",
                );
                assert_eq!(session.advance()?, pending);
                assert_eq!(session.private_request()?, private);
            } else {
                assert_eq!(private["arguments"]["seed"], "7");
            }
            session.resume_typed(reply(request, &attempt, "value", Some(json!(value))))?;
        }

        let terminal = session.advance()?;
        assert_eq!(
            terminal["status"], expected_status,
            "lookup replies {lookups:?}"
        );
        refused(session.private_request(), "invalid control lifecycle state");
        if expected_status == "completed" {
            assert_eq!(terminal["result"], "14");
            let completion = session.private_completion(relation)?;
            assert_eq!(
                completion["hostWrites"],
                json!({"cache/last": {"type": "UIntRange<256>", "value": "14"}})
            );
        } else {
            refused(
                session.private_completion(relation),
                "native witness inputs require a completed bound execution",
            );
        }
        assert_eq!(session.advance()?, terminal);
    }
    Ok(())
}

#[test]
fn typed_repeated_calls_bind_exact_relation_inputs_and_transfer_staged_runtime() {
    let attempt = "a".repeat(64);
    let (mut session, plan) = bound_session(SCALAR_PLAN, scalar_inputs(), &attempt);
    refused(
        session.stage(host::Stage {
            abi_version: 2,
            operation: host::STAGE.into(),
            capability: "private".into(),
            key: "cache/forged".into(),
            ty: "UIntRange<256>".into(),
            value: json!("999"),
        }),
        "manual writes are disabled for source-bound v2 plans",
    );
    let first = session.advance().unwrap();
    assert_eq!(first["status"], "need_host");
    assert_eq!(first["request"]["protocolVersion"], 2);
    assert!(first["request"]["requestId"].as_str().is_some_and(|id| {
        id.parse::<u64>()
            .is_ok_and(|number| number.to_string() == id)
    }));
    assert_eq!(first["request"]["name"], "cache");
    assert!(first["request"].get("attemptId").is_some());
    assert!(first["request"].to_string().find("cache/last").is_none());
    let private = session.private_request().unwrap();
    assert_eq!(private["arguments"]["key"], "cache/last");
    assert_eq!(private["invocationWrites"]["cache/last"]["value"], "1");
    assert!(private["invocationWrites"].get("cache/forged").is_none());
    let wrong_attempt = reply(
        &first["request"],
        &"b".repeat(64),
        "value",
        Some(json!("0")),
    );
    refused(
        session.resume_typed(wrong_attempt),
        "invalid typed control host response",
    );
    assert_eq!(session.advance().unwrap(), first);
    respond_scalar(&mut session, &first["request"], &attempt);

    let second = session.advance().unwrap();
    assert_eq!(second["request"]["name"], "cache");
    assert_ne!(
        first["request"]["requestId"],
        second["request"]["requestId"]
    );
    assert_eq!(second["request"]["arguments"], json!([]));
    assert_eq!(
        session.private_request().unwrap()["arguments"]["key"],
        "cache/last"
    );
    respond_scalar(&mut session, &second["request"], &attempt);

    let third = session.advance().unwrap();
    assert_eq!(third["request"]["name"], "lookup");
    assert_eq!(
        third["request"]["arguments"],
        json!([{"name":"seed","type":"UIntRange<256>"}])
    );
    assert_eq!(session.private_request().unwrap()["arguments"]["seed"], "7");
    respond_scalar(&mut session, &third["request"], &attempt);

    let mut previous = third;
    for expected_name in ["cache", "lookup"] {
        let next = session.advance().unwrap();
        assert_eq!(next["request"]["name"], expected_name);
        refused(
            session.resume_typed(reply(
                &previous["request"],
                &attempt,
                "value",
                Some(json!("14")),
            )),
            "invalid typed control host response",
        );
        assert_eq!(session.advance().unwrap(), next);
        respond_scalar(&mut session, &next["request"], &attempt);
        previous = next;
    }
    let complete = session.advance().unwrap();
    assert_eq!(complete["status"], "completed");
    assert_eq!(complete["result"], "14");

    let relation = binding(&plan)["nativeRelation"].clone();
    let completion = session.private_completion(&relation).unwrap();
    assert_eq!(completion["inputs"]["expected"], "14");
    assert_eq!(completion["inputs"]["seed"], "7");
    assert_eq!(completion["inputs"]["$helper3"], "1");
    assert_eq!(completion["inputs"]["$helper6"], "1");
    assert_eq!(completion["inputs"]["$helper9"], "14");
    assert_eq!(completion["inputs"]["$helper12"], "1");
    assert_eq!(completion["inputs"]["$helper15"], "14");
    assert_eq!(completion["hostWrites"]["cache/last"]["value"], "14");
    let mut crossed = relation.clone();
    crossed["instructions"][0]["op"] = json!("private_input");
    refused(
        session.private_completion(&crossed),
        "native witness relation mismatch",
    );

    assert_eq!(completion["target"]["entrypoint"], "claim");
}

#[test]
fn malformed_crossed_reordered_and_provider_failure_responses_keep_or_reject_the_right_state() {
    let attempt = "d".repeat(64);
    let (mut session, _) = bound_session(SCALAR_PLAN, scalar_inputs(), &attempt);
    let first = session.advance().unwrap();
    let mut malformed = reply_json(&first["request"], &attempt, "value", Some(json!("0")));
    malformed["requestId"] = json!("01");
    refused(
        session.resume_typed(serde_json::from_value(malformed).unwrap()),
        "noncanonical control request id",
    );
    let bad_shape = reply(&first["request"], &attempt, "value", Some(json!("00")));
    refused(
        session.resume_typed(bad_shape),
        "expected canonical unsigned decimal string",
    );
    assert_eq!(session.advance().unwrap(), first);
    respond_scalar(&mut session, &first["request"], &attempt);
    let second = session.advance().unwrap();
    let failed = reply(&second["request"], &attempt, "error", None);
    assert_eq!(session.resume_typed(failed).unwrap()["status"], "failed");
    assert_eq!(session.advance().unwrap()["status"], "failed");
    refused(session.private_request(), "invalid control lifecycle state");
}

#[test]
fn dishonest_provider_result_fails_independent_source_constraints() {
    let attempt = "e".repeat(64);
    let (mut session, _) = bound_session(SCALAR_PLAN, scalar_inputs(), &attempt);
    let first = session.advance().unwrap();
    respond_scalar(&mut session, &first["request"], &attempt);
    let second = session.advance().unwrap();
    respond_scalar(&mut session, &second["request"], &attempt);
    let third = session.advance().unwrap();
    assert_eq!(third["request"]["name"], "lookup");
    session
        .resume_typed(reply(
            &third["request"],
            &attempt,
            "value",
            Some(json!("0")),
        ))
        .unwrap();
    let fourth = session.advance().unwrap();
    respond_scalar(&mut session, &fourth["request"], &attempt);
    let fifth = session.advance().unwrap();
    respond_scalar(&mut session, &fifth["request"], &attempt);
    assert_eq!(session.advance().unwrap()["status"], "failed");
    refused(session.private_request(), "invalid control lifecycle state");
}

#[test]
fn readable_private_state_source_binds_callbacks_stages_and_native_constraints() {
    use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
    use onchain_runtime::state::StateValue;
    use transient_crypto::{curve::Fr, fab::AlignedValueExt};

    let plan: Json = serde_json::from_str(include_str!(
        "fixtures/private-authoring/321/NoctiumExamples.PrivateStateCounter.advance.witness.control.json"
    ))
    .unwrap();
    let native_plan: Plan = serde_json::from_str(include_str!(
        "fixtures/private-authoring/321/NoctiumExamples.PrivateStateCounter.advance.impact.json"
    ))
    .unwrap();
    let circuit = load_circuit(
        include_bytes!(
            "fixtures/private-authoring/321/NoctiumExamples.PrivateStateCounter.advance.zkir"
        )
        .as_slice(),
    )
    .unwrap();
    let relation = binding(&plan)["nativeRelation"].clone();
    let key = "noctium/NoctiumExamples.Wallet/saved";
    assert_eq!(
        binding(&plan)["ledgerInputs"],
        json!([
            {"name":"current", "type":"UIntRange<256>", "visibility":"public"}
        ])
    );
    for answer in ["2", "3"] {
        let attempt = "7".repeat(64);
        let make_context = || {
            let mut context = source_context(&signatures(&plan), &attempt);
            context
                .capabilities
                .iter_mut()
                .find(|capability| capability.id == "commit")
                .unwrap()
                .key_prefix = "noctium/NoctiumExamples.Wallet/".into();
            context
        };
        let digest = hex::encode(Sha256::digest(plan["binding"].as_str().unwrap().as_bytes()));
        refused(
            Session::from_json_with_invocation_target(
                plan.clone(),
                BTreeMap::from([
                    ("expected".into(), json!("2")),
                    ("current".into(), json!("1")),
                ]),
                make_context(),
                Some(&digest),
                Some(InvocationTarget {
                    contract_address: "a".repeat(64),
                    entrypoint: "advance".into(),
                }),
            ),
            "control input schema mismatch",
        );
        let mut session = Session::from_json_with_invocation_target(
            plan.clone(),
            BTreeMap::from([("expected".into(), json!("2"))]),
            make_context(),
            Some(&digest),
            Some(InvocationTarget {
                contract_address: "a".repeat(64),
                entrypoint: "advance".into(),
            }),
        )
        .unwrap();
        let read = session.advance().unwrap();
        assert_eq!(read["request"]["operation"], host::READ);
        assert_eq!(session.private_request().unwrap()["arguments"]["key"], key);
        session
            .resume_typed(reply(&read["request"], &attempt, "value", Some(json!("1"))))
            .unwrap();
        let call = session.advance().unwrap();
        assert_eq!(
            session.private_request().unwrap()["arguments"]["previous"],
            "1"
        );
        refused(
            session.resume_typed(reply(
                &call["request"],
                &attempt,
                "value",
                Some(json!("256")),
            )),
            "unsigned value outside declared type",
        );
        assert_eq!(session.advance().unwrap(), call);
        session
            .resume_typed(reply(
                &call["request"],
                &attempt,
                "value",
                Some(json!(answer)),
            ))
            .unwrap();
        let complete = session.advance().unwrap();
        if answer == "3" {
            assert_eq!(complete["status"], "failed");
            refused(
                session.private_completion(&relation),
                "native witness inputs require a completed bound execution",
            );
            continue;
        }
        assert_eq!(complete["status"], "completed", "{complete}");
        assert_eq!(complete["result"], "2");
        let completion = session.private_completion(&relation).unwrap();
        assert!(completion["inputs"].get("current").is_none());
        assert_eq!(completion["hostWrites"][key]["value"], "2");
        let inputs = serde_json::from_value(completion["inputs"].clone()).unwrap();
        let state = create_state(
            &native_plan,
            &BTreeMap::from([(native_plan.state[0].name.clone(), json!("1"))]),
        )
        .unwrap();
        let mut execution = prepare(
            &native_plan,
            &inputs,
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
        .unwrap();
        check(&execution, &circuit).unwrap();
        let wrong_state = create_state(
            &native_plan,
            &BTreeMap::from([(native_plan.state[0].name.clone(), json!("7"))]),
        )
        .unwrap();
        let wrong = prepare(
            &native_plan,
            &inputs,
            &wrong_state,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
        .unwrap();
        refused(
            wrong.preimage.check(circuit.as_ir()),
            "Failed direct assertion",
        );
        let StateValue::Array(state) = execution.after.state.get_ref() else {
            panic!("expected public state array")
        };
        let StateValue::Cell(count) = &*state.get(0).unwrap() else {
            panic!("expected public counter cell")
        };
        let mut fields = Vec::new();
        count.value_only_field_repr(&mut fields);
        assert_eq!(fields, vec![Fr::from(2u64)]);
        // Alter the private read after host validation to exercise the native relation alone.
        execution.preimage.private_transcript[0] = Fr::from(9u64);
        refused(
            execution.preimage.check(circuit.as_ir()),
            "Failed direct assertion",
        );
    }
}

#[test]
#[ignore = "requires fresh ReadableContainerLoop artifacts in NOCTIUM_READABLE_CONTAINER_LOOP_DIR"]
fn readable_container_loop_discards_staged_state_after_final_assertion() -> anyhow::Result<()> {
    use coin_structure::contract::ContractAddress;
    use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
    use onchain_runtime::state::StateValue;
    use serialize::Serializable;
    use std::{fs, path::PathBuf};
    use transient_crypto::{curve::Fr, fab::AlignedValueExt};

    let directory = PathBuf::from(std::env::var("NOCTIUM_READABLE_CONTAINER_LOOP_DIR")?);
    let stem = "ReadableContainerLoop.update";
    let control = fs::read_to_string(directory.join(format!("{stem}.witness.control.json")))?;
    let control_json: Json = serde_json::from_str(&control)?;
    let binding = binding(&control_json);
    let witness_binding: Json = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.witness.json")),
    )?)?;
    assert_eq!(binding, witness_binding);
    let source_control: Json = serde_json::from_reader(fs::File::open(
        directory.join("readableContainerLoopHost.control.json"),
    )?)?;
    assert_eq!(
        source_control["name"],
        "noctium.witness-circuit.readableContainerLoop.v1"
    );
    assert_eq!(
        binding["sourceExport"],
        "noctium.witness-circuit.readableContainerLoop.v1"
    );
    let expected_calls = [
        "containerBytes",
        "private_state.read.ContainerWallet.last.v1",
        "containerStep",
        "private_state.read.ContainerWallet.last.v1",
        "containerStep",
        "emptyContainer",
        "private_state.read.ContainerWallet.last.v1",
    ];
    let actual_calls = binding["calls"]
        .as_array()
        .unwrap()
        .iter()
        .map(|call| call["name"].as_str().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(actual_calls, expected_calls);
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.impact.json")),
    )?)?;
    let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let initial = create_state(&plan, &BTreeMap::from([("total".into(), json!("0"))]))?;
    let state_bytes = || -> anyhow::Result<Vec<u8>> {
        let mut bytes = Vec::new();
        initial.get_ref().serialize(&mut bytes)?;
        Ok(bytes)
    };
    let original_ledger_bytes = state_bytes()?;
    let persisted_private = json!("0");
    let private_key = "noctium/ContainerWallet/last";
    let callbacks = [
        (
            "containerBytes",
            json!({"kind":"bytes","values":[4,5]}),
            "bytes",
        ),
        (
            "private_state.read.ContainerWallet.last.v1",
            json!("0"),
            "read:0",
        ),
        ("containerStep", json!("4"), "step:4:0"),
        (
            "private_state.read.ContainerWallet.last.v1",
            json!("4"),
            "read:4",
        ),
        ("containerStep", json!("9"), "step:5:4"),
        (
            "emptyContainer",
            json!({"kind":"bytes","values":[]}),
            "empty",
        ),
        (
            "private_state.read.ContainerWallet.last.v1",
            json!("9"),
            "read:9",
        ),
    ];
    let expected_trace = callbacks
        .iter()
        .map(|(_, _, event)| (*event).to_owned())
        .collect::<Vec<_>>();
    let run = |expected: &str, attempt: &str| -> anyhow::Result<(Session, Json, Vec<String>)> {
        let mut context = source_context(&signatures(&control_json), attempt);
        context
            .capabilities
            .iter_mut()
            .find(|capability| capability.id == "commit")
            .unwrap()
            .key_prefix = "noctium/ContainerWallet/".into();
        let digest = hex::encode(Sha256::digest(
            control_json["binding"].as_str().unwrap().as_bytes(),
        ));
        let mut session = Session::from_json_with_invocation_target(
            control_json.clone(),
            BTreeMap::from([("expected".into(), json!(expected))]),
            context,
            Some(&digest),
            Some(InvocationTarget {
                contract_address: "a".repeat(64),
                entrypoint: "update".into(),
            }),
        )?;
        let mut trace = Vec::new();
        for (index, (name, value, event)) in callbacks.iter().enumerate() {
            let pending = session.advance()?;
            assert_eq!(pending["status"], "need_host", "index {index}: {pending}");
            assert_eq!(pending["request"]["name"], *name);
            let private = session.private_request()?;
            if name.starts_with("private_state.read") {
                assert_eq!(private["arguments"]["key"], private_key);
                if index == 1 {
                    assert!(private["invocationWrites"].get(private_key).is_none());
                }
                if index == 3 || index == 6 {
                    assert_eq!(private["invocationWrites"][private_key]["value"], *value);
                }
            }
            if *name == "containerStep" {
                let (item, before) = if index == 2 { ("4", "0") } else { ("5", "4") };
                assert_eq!(private["arguments"]["item"], item);
                assert_eq!(private["arguments"]["previous"], before);
            }
            trace.push((*event).to_owned());
            session.resume_typed(reply(
                &pending["request"],
                attempt,
                "value",
                Some(value.clone()),
            ))?;
        }
        let terminal = session.advance()?;
        Ok((session, terminal, trace))
    };

    let (mut failed_session, failed, failed_trace) = run("8", &"a".repeat(64))?;
    assert_eq!(failed_trace, expected_trace);
    assert_eq!(failed["status"], "failed");
    assert_eq!(failed["error"]["code"], "execution_rejected");
    refused(
        failed_session.private_completion(&binding["nativeRelation"]),
        "native witness inputs require a completed bound execution",
    );
    assert!(failed["hostWrites"].is_null());
    assert_eq!(persisted_private, "0");
    assert_eq!(state_bytes()?, original_ledger_bytes);

    let (mut retry_session, completed, retry_trace) = run("9", &"b".repeat(64))?;
    assert_eq!(retry_trace, expected_trace);
    assert_eq!(
        retry_trace
            .iter()
            .filter(|call| call.starts_with("step:"))
            .count(),
        2
    );
    assert_eq!(completed["status"], "completed");
    assert_eq!(completed["result"], "9");
    let completion = retry_session.private_completion(&binding["nativeRelation"])?;
    assert_eq!(completion["hostWrites"][private_key]["value"], "9");
    let inputs = serde_json::from_value(completion["inputs"].clone())?;
    let execution = prepare(
        &plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    assert_eq!(execution.returns_json()["updated"], "9");
    let StateValue::Array(slots) = execution.after.state.get_ref() else {
        panic!("expected public state array")
    };
    let StateValue::Cell(total) = &*slots.get(0).unwrap() else {
        panic!("expected public total cell")
    };
    let mut fields = Vec::new();
    total.value_only_field_repr(&mut fields);
    assert_eq!(fields, vec![Fr::from(9u64)]);
    assert_eq!(state_bytes()?, original_ledger_bytes);
    Ok(())
}

#[test]
#[ignore = "requires fresh TypedPointKeccak Lean artifacts"]
fn typed_point_keccak_runs_through_the_witness_plan() -> anyhow::Result<()> {
    use coin_structure::contract::ContractAddress;
    use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
    use std::{fs, path::PathBuf};

    let root = PathBuf::from(std::env::var_os("NOCTIUM_HOSTED_POINT_KECCAK_DIR").unwrap());
    let stem = "TypedPointKeccak.hashHosted";
    let control = fs::read_to_string(root.join(format!("{stem}.witness.control.json")))?;
    let expected = json!({"kind":"bytes", "values":hex::decode(
        "571cf838e63c171196cd7a301bb8fab87d13d946769a41e1004d9da49f6bfca8"
    )?});
    let attempt = "c".repeat(64);
    let (mut session, _) = bound_session(
        &control,
        BTreeMap::from([("expected".into(), expected.clone())]),
        &attempt,
    );
    let pending = session.advance()?;
    assert_eq!(pending["status"], "need_host");
    let request = &pending["request"];
    let wrong_curve = json!({"kind":"foreign", "type":"Secp256r1Point", "bytes": vec![0; 33]});
    refused(
        session.resume_typed(reply(request, &attempt, "value", Some(wrong_curve))),
        "invalid foreign value object",
    );
    assert_eq!(session.advance()?, pending);
    let point = json!({"kind":"foreign", "type":"Secp256k1Point", "bytes": hex::decode(
        "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"
    )?});
    session.resume_typed(reply(request, &attempt, "value", Some(point)))?;
    assert_eq!(session.advance()?["status"], "completed");

    let relation_bytes = fs::read(root.join(format!("{stem}.zkir")))?;
    let relation = serde_json::from_slice(&relation_bytes)?;
    let completion = session.private_completion(&relation)?;
    let inputs = serde_json::from_value(completion["inputs"].clone())?;
    let plan: Plan = serde_json::from_slice(&fs::read(root.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(relation_bytes.as_slice())?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let execution = prepare(
        &plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    assert_eq!(execution.returns_json()["pointDigest"], expected);
    Ok(())
}

#[test]
#[ignore = "requires fresh artifacts, pinned Compact results and the profile SRS"]
fn readable_ethereum_address_matches_compact_and_binds_a_native_proof() -> anyhow::Result<()> {
    use coin_structure::contract::ContractAddress;
    use noctium_runtime::{
        Plan, check, create_state,
        foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignValue},
        load_circuit, prepare,
        proof::TrustedParameters,
    };
    use rand::rngs::OsRng;
    use std::{fs, path::PathBuf};
    use transient_crypto::{
        curve::Fr,
        proofs::{ParamsVerifier, Zkir},
    };

    let root = PathBuf::from(std::env::var_os("NOCTIUM_ETHEREUM_ADDRESS_DIR").unwrap());
    let compact_path = std::env::var_os("NOCTIUM_ETHEREUM_ADDRESS_COMPACT_RESULTS")
        .expect("NOCTIUM_ETHEREUM_ADDRESS_COMPACT_RESULTS must point to Compact vectors");
    let proof_parameters_path = std::env::var_os("NOCTIUM_ETHEREUM_ADDRESS_PROOF_PARAMETERS")
        .expect("NOCTIUM_ETHEREUM_ADDRESS_PROOF_PARAMETERS must point to the official SRS");
    let proof_parameters_bytes = fs::read(&proof_parameters_path)?;
    let proof_parameters_sha256 =
        std::env::var("NOCTIUM_ETHEREUM_ADDRESS_PROOF_PARAMETERS_SHA256")?;
    let oracle: serde_json::Value = serde_json::from_slice(&fs::read(compact_path)?)?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    let cases = oracle["cases"].as_array().expect("Compact case array");
    assert_eq!(cases.len(), 3);
    assert!(oracle["identityRejected"].as_bool().unwrap());
    let case_ids = ["generator", "double-generator", "negative-double-generator"];
    let stem = "ReadableEthereumAddress.derive";
    let control = fs::read_to_string(root.join(format!("{stem}.witness.control.json")))?;
    let relation_bytes = fs::read(root.join(format!("{stem}.zkir")))?;
    let relation = serde_json::from_slice(&relation_bytes)?;
    let plan: Plan = serde_json::from_slice(&fs::read(root.join(format!("{stem}.impact.json")))?)?;
    assert_eq!(
        plan.target.as_deref(),
        Some("midnight-ledger-10-zkir-4.0.0-rc.2")
    );
    let circuit = load_circuit(relation_bytes.as_slice())?;
    assert_eq!(circuit.k(), 14);
    assert_eq!(
        proof_parameters_sha256,
        "fc253016885ec830e97808c9ec920bb5cab5c21af590380a6cb5eb0538e2b244"
    );

    let initial = create_state(&plan, &BTreeMap::new())?;
    let proof_parameters = TrustedParameters::from_bytes(
        &proof_parameters_bytes,
        circuit.k(),
        &proof_parameters_sha256,
    )?;
    let verifier_parameters = ParamsVerifier::read(proof_parameters_bytes.as_slice())?;
    let mut proof_generated = false;
    for (index, (case, id)) in cases.iter().zip(case_ids).enumerate() {
        assert_eq!(case["id"], id);
        let attempt = format!("{:x}", index + 10).repeat(64);
        let (mut session, _) = bound_session(&control, BTreeMap::new(), &attempt);
        let pending = session.advance()?;
        assert_eq!(pending["status"], "need_host");
        let request = &pending["request"];
        assert_eq!(request["name"], "keyForAddress");
        assert_eq!(request["arguments"], json!([]));
        assert_eq!(
            session.advance()?,
            pending,
            "pending callback was not correlated"
        );
        session.resume_typed(reply(
            request,
            &attempt,
            "value",
            Some(case["point"].clone()),
        ))?;
        let completed = session.advance()?;
        assert_eq!(completed["status"], "completed", "{}", case["id"]);
        assert!(
            completed.get("request").is_none(),
            "expected one callback request"
        );

        let completion = session.private_completion(&relation)?;
        let inputs = serde_json::from_value(completion["inputs"].clone())?;
        let mut execution = prepare(
            &plan,
            &inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(
            check(&execution, &circuit)?,
            execution.activity_schedule,
            "{}",
            case["id"]
        );
        assert_eq!(
            execution.returns_json()["derivedAddress"],
            case["expected"],
            "{}",
            case["id"]
        );
        assert_eq!(
            case["expected"]["values"].as_array().unwrap().len(),
            20,
            "{}",
            case["id"]
        );
        assert!(
            !execution.preimage.private_transcript.is_empty(),
            "provider key should remain a private native witness"
        );

        if case["id"] == "generator" {
            let (prover_key, verifier_key) =
                futures::executor::block_on(circuit.keygen(&proof_parameters))?;
            let (proof, statement, activity) = futures::executor::block_on(circuit.prove(
                OsRng,
                &proof_parameters,
                prover_key,
                &execution.preimage,
            ))?;
            assert_eq!(activity, execution.activity_schedule);
            verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
            let (commitment, _) = execution
                .preimage
                .communications_commitment
                .expect("public address return has a communication commitment");
            assert_eq!(statement.get(1), Some(&commitment));
            let mut changed_statement = statement;
            changed_statement[1] = commitment + Fr::from(1u64);
            refused_in(
                "proof accepted an altered public address return",
                verifier_key.verify(
                    &verifier_parameters,
                    &proof,
                    changed_statement.iter().copied(),
                ),
                "Invalid outer proof",
            );
            proof_generated = true;
        }

        // Another valid key of the same call has another address.
        let other = &cases[(index + 1) % cases.len()]["point"]["bytes"];
        execution.preimage.private_transcript = ForeignValue::from_bytes(
            ForeignType::new(ForeignFamily::Secp256k1, ForeignRole::Point),
            &serde_json::from_value::<Vec<u8>>(other.clone())?,
        )?
        .encode()?;
        refused(
            execution.preimage.check(circuit.as_ir()),
            "Communications commitment mismatch",
        );
    }
    assert!(
        proof_generated,
        "Compact vectors must include the generator proof case"
    );
    println!(
        "Ethereum address proof passed: profile={}, k={}, srs_sha256={}, vectors={}, altered_return_commitment=rejected",
        plan.target.as_deref().unwrap(),
        circuit.k(),
        proof_parameters.sha256(),
        cases.len(),
    );

    let identity_attempt = "f".repeat(64);
    let (mut identity_session, _) = bound_session(&control, BTreeMap::new(), &identity_attempt);
    let identity_pending = identity_session.advance()?;
    assert_eq!(identity_pending["status"], "need_host");
    let identity_request = &identity_pending["request"];
    assert_eq!(identity_request["name"], "keyForAddress");
    assert_eq!(identity_request["arguments"], json!([]));
    let identity = json!({"kind":"foreign", "type":"Secp256k1Point", "bytes":vec![0; 33]});
    identity_session.resume_typed(reply(
        identity_request,
        &identity_attempt,
        "value",
        Some(identity),
    ))?;
    let rejected = identity_session.advance()?;
    assert_eq!(rejected["status"], "failed");
    refused(
        identity_session.private_completion(&relation),
        "native witness inputs require a completed bound execution",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh PrivateStateMixed Lean artifacts"]
fn conditional_private_record_stage_uses_latest_pending_value() -> anyhow::Result<()> {
    use coin_structure::contract::ContractAddress;
    use ledger::structure::INITIAL_PARAMETERS;
    use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
    use std::{fs, path::PathBuf};

    let root = PathBuf::from(std::env::var("NOCTIUM_MIXED_PRIVATE_STATE_ARTIFACTS")?);
    let stem = "PrivateStateMixed.Meter.advanceConditional";
    let control: Json = serde_json::from_slice(&fs::read(
        root.join(format!("{stem}.witness.control.json")),
    )?)?;
    let plan: Plan = serde_json::from_slice(&fs::read(root.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(root.join(format!("{stem}.zkir")))?)?;
    let receipt_key = "noctium/PrivateStateMixed.Wallet/receipt";
    let receipt = |amount: &str, okay: bool| {
        json!({"kind":"struct", "id":"MeterReceipt", "fields":[
            {"name":"amount", "value":{"kind":"uint", "maximum":"255", "value":amount}},
            {"name":"okay", "value":{"kind":"bool", "value":okay}}
        ]})
    };
    let seed = receipt("2", true);
    let first = receipt("3", false);
    let second = receipt("7", true);
    let relation = binding(&control)["nativeRelation"].clone();
    let new_session = |stage_again: bool, attempt: &str| {
        let mut context = source_context(&signatures(&control), attempt);
        context
            .capabilities
            .iter_mut()
            .find(|capability| capability.id == "commit")
            .unwrap()
            .key_prefix = "noctium/PrivateStateMixed.Wallet/".into();
        let pin = hex::encode(Sha256::digest(
            control["binding"].as_str().unwrap().as_bytes(),
        ));
        Session::from_json_with_invocation_target(
            control.clone(),
            BTreeMap::from([
                ("expected".into(), json!("2")),
                ("stageAgain".into(), json!(stage_again)),
            ]),
            context,
            Some(&pin),
            Some(InvocationTarget {
                contract_address: "a".repeat(64),
                entrypoint: "advanceConditional".into(),
            }),
        )
        .unwrap()
    };

    for (stage_again, expected_final, expected_stages) in
        [(false, first.clone(), 1), (true, second.clone(), 2)]
    {
        let attempt = if stage_again { "7" } else { "3" }.repeat(64);
        let mut session = new_session(stage_again, &attempt);
        for (ordinal, expected) in [seed.clone(), first.clone(), expected_final.clone()]
            .into_iter()
            .enumerate()
        {
            let pending = session.advance()?;
            let request = &pending["request"];
            assert_eq!(
                pending["status"], "need_host",
                "ordinal {ordinal}, stage_again {stage_again}, pending: {pending}"
            );
            assert_eq!(request["operation"], host::READ);
            assert_eq!(session.private_request()?["arguments"]["key"], receipt_key);
            if ordinal > 0 {
                assert_eq!(
                    session.private_request()?["invocationWrites"][receipt_key]["value"],
                    expected
                );
            }
            if ordinal == 2 && stage_again {
                refused(
                    session.resume_typed(reply(request, &attempt, "value", Some(first.clone()))),
                    "invalid host response",
                );
                assert_eq!(session.advance()?, pending);
            }
            session.resume_typed(reply(request, &attempt, "value", Some(expected)))?;
        }
        let completed = session.advance()?;
        assert_eq!(completed["status"], "completed");
        let completion = session.private_completion(&relation)?;
        let writes = completion["hostWrites"].as_object().unwrap();
        assert_eq!(writes.len(), 1);
        assert_eq!(writes[receipt_key]["value"], expected_final);
        assert_eq!(
            session.private_trace()["events"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|event| **event == "stage")
                .count(),
            expected_stages
        );
        let state = create_state(&plan, &BTreeMap::from([("count".into(), json!("0"))]))?;
        let execution = prepare(
            &plan,
            &serde_json::from_value(completion["inputs"].clone())?,
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        check(&execution, &circuit)?;
        assert_eq!(execution.returns_json()["firstReadAmount"], "3");
        assert_eq!(execution.returns_json()["firstReadOkay"], false);
        assert_eq!(
            execution.returns_json()["finalReadAmount"],
            if stage_again { "7" } else { "3" }
        );
        assert_eq!(execution.returns_json()["finalReadOkay"], stage_again);
    }

    let host_store = BTreeMap::from([(receipt_key, seed.clone())]);
    let host_read = |session: &mut Session| -> anyhow::Result<(Json, Json)> {
        let pending = session.advance()?;
        assert_eq!(pending["status"], "need_host");
        assert_eq!(pending["request"]["operation"], host::READ);
        let private = session.private_request()?;
        let key = private["arguments"]["key"].as_str().unwrap();
        assert_eq!(key, receipt_key);
        let value = private["invocationWrites"]
            .get(key)
            .map(|write| &write["value"])
            .unwrap_or(&host_store[key]);
        Ok((pending, value.clone()))
    };

    let attempt = "c".repeat(64);
    let mut cancelled = new_session(true, &attempt);
    for expected in [&seed, &first] {
        let (pending, value) = host_read(&mut cancelled)?;
        assert_eq!(&value, expected);
        cancelled.resume_typed(reply(&pending["request"], &attempt, "value", Some(value)))?;
    }
    let (_, staged) = host_read(&mut cancelled)?;
    assert_eq!(staged, second);
    assert_eq!(cancelled.cancel()?["status"], "cancelled");
    refused(
        cancelled.private_request(),
        "invalid control lifecycle state",
    );
    refused(
        cancelled.private_completion(&relation),
        "native witness inputs require a completed bound execution",
    );

    let attempt = "d".repeat(64);
    let mut restarted = new_session(false, &attempt);
    let (pending, value) = host_read(&mut restarted)?;
    assert_eq!(value, seed);
    restarted.resume_typed(reply(&pending["request"], &attempt, "value", Some(value)))?;
    let (_, restarted_stage) = host_read(&mut restarted)?;
    assert_eq!(restarted_stage, first);
    Ok(())
}

#[test]
#[ignore = "requires fresh PrivateStateMixed Lean artifacts"]
fn typed_private_cells_bind_distinct_read_types() {
    use coin_structure::contract::ContractAddress;
    use ledger::structure::INITIAL_PARAMETERS;
    use noctium_runtime::{Plan, check, create_state, field_decimal, load_circuit, prepare};
    use std::{fs, path::PathBuf};
    use transient_crypto::curve::{EmbeddedFr, EmbeddedGroupAffine, Fr};

    let root = PathBuf::from(std::env::var_os("NOCTIUM_MIXED_PRIVATE_STATE_ARTIFACTS").unwrap());
    let stem = "PrivateStateMixed.Meter.advance";
    let control: Json = serde_json::from_slice(
        &fs::read(root.join(format!("{stem}.witness.control.json"))).unwrap(),
    )
    .unwrap();
    let attempt = "e".repeat(64);
    let witness_signatures = signatures(&control);
    let receipt_schema = &witness_signatures
        .iter()
        .find(|signature| {
            signature.private_key.as_deref() == Some("noctium/PrivateStateMixed.Wallet/receipt")
        })
        .unwrap()
        .result_type;
    assert!(receipt_schema.starts_with("Aggregate:"));
    let mut context = source_context(&witness_signatures, &attempt);
    context
        .capabilities
        .iter_mut()
        .find(|c| c.id == "commit")
        .unwrap()
        .key_prefix = "noctium/PrivateStateMixed.Wallet/".into();
    let pin = hex::encode(Sha256::digest(
        control["binding"].as_str().unwrap().as_bytes(),
    ));
    let point = |value: EmbeddedGroupAffine| json!({"kind":"jubjubPoint", "x":field_decimal(value.x().unwrap()), "y":field_decimal(value.y().unwrap())});
    let scalar = |value: &str| json!({"kind":"jubjubScalar", "value":value});
    let generator = EmbeddedGroupAffine::generator();
    let recipient = generator * EmbeddedFr::from(7u64);
    let mut session = Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::from([
            ("expected".into(), json!("2")),
            ("replacement".into(), scalar("11")),
            ("replacementAmount".into(), json!("23")),
        ]),
        context,
        Some(&pin),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "advance".into(),
        }),
    )
    .unwrap();
    for (key, schema, response, invalid, reason) in [
        (
            "saved",
            "UIntRange<256>",
            json!("1"),
            json!(true),
            "expected canonical unsigned decimal",
        ),
        (
            "enabled",
            "Bool",
            json!(true),
            json!("1"),
            "expected Boolean value",
        ),
        (
            "secret",
            "JubjubScalar",
            scalar("7"),
            scalar("07"),
            "Native input must be a canonical decimal string",
        ),
        (
            "recipient",
            "JubjubPoint",
            point(recipient),
            json!({"kind":"jubjubPoint", "x":"0", "y":"0"}),
            "invalid Jubjub point",
        ),
        (
            "receipt",
            receipt_schema.as_str(),
            json!({"kind":"struct", "id":"MeterReceipt", "fields":[
                {"name":"amount", "value":{"kind":"uint","maximum":"255","value":"2"}},
                {"name":"okay", "value":{"kind":"bool","value":true}}
            ]}),
            json!({"kind":"struct", "id":"MeterReceipt", "fields":[]}),
            "aggregate field arity mismatch",
        ),
        (
            "amount",
            "Native",
            json!("19"),
            json!("019"),
            "Native input must be a canonical decimal string",
        ),
    ] {
        let pending = session.advance().unwrap();
        let request = &pending["request"];
        assert_eq!(request["operation"], host::READ);
        assert_eq!(request["schema"], schema);
        assert_eq!(
            session.private_request().unwrap()["arguments"]["key"],
            format!("noctium/PrivateStateMixed.Wallet/{key}")
        );
        refused_in(
            key,
            session.resume_typed(reply(request, &attempt, "value", Some(invalid))),
            reason,
        );
        assert_eq!(session.advance().unwrap(), pending);
        session
            .resume_typed(reply(request, &attempt, "value", Some(response)))
            .unwrap();
    }
    let staged_receipt = json!({"kind":"struct", "id":"MeterReceipt", "fields":[
        {"name":"amount", "value":{"kind":"uint","maximum":"255","value":"3"}},
        {"name":"okay", "value":{"kind":"bool","value":false}}
    ]});
    let receipt_key = "noctium/PrivateStateMixed.Wallet/receipt";
    let pending = session.advance().unwrap();
    let request = &pending["request"];
    assert_eq!(request["operation"], host::READ);
    assert_eq!(request["schema"], receipt_schema.as_str());
    let private = session.private_request().unwrap();
    assert_eq!(private["arguments"]["key"], receipt_key);
    assert_eq!(
        private["invocationWrites"][receipt_key]["value"],
        staged_receipt
    );
    let mut substituted = staged_receipt.clone();
    substituted["fields"][0]["value"]["value"] = json!("2");
    refused(
        session.resume_typed(reply(request, &attempt, "value", Some(substituted))),
        "invalid host response",
    );
    assert_eq!(session.advance().unwrap(), pending);
    session
        .resume_typed(reply(
            request,
            &attempt,
            "value",
            Some(staged_receipt.clone()),
        ))
        .unwrap();
    let amount_key = "noctium/PrivateStateMixed.Wallet/amount";
    let pending = session.advance().unwrap();
    let request = &pending["request"];
    assert_eq!(request["operation"], host::READ);
    assert_eq!(request["schema"], "Native");
    let private = session.private_request().unwrap();
    assert_eq!(private["arguments"]["key"], amount_key);
    assert_eq!(private["invocationWrites"][amount_key]["value"], "42");
    session
        .resume_typed(reply(request, &attempt, "value", Some(json!("42"))))
        .unwrap();
    let public = session.advance().unwrap();
    assert_eq!(public["status"], "completed");
    assert!(public.get("hostWrites").is_none());
    let completed = session
        .private_completion(&binding(&control)["nativeRelation"])
        .unwrap();
    assert_eq!(
        completed["hostWrites"][receipt_key]["value"],
        staged_receipt
    );
    assert_eq!(
        completed["hostWrites"]["noctium/PrivateStateMixed.Wallet/saved"]["value"],
        "2"
    );
    assert_eq!(
        completed["hostWrites"]["noctium/PrivateStateMixed.Wallet/enabled"]["value"],
        false
    );
    assert_eq!(
        completed["hostWrites"]["noctium/PrivateStateMixed.Wallet/secret"]["value"],
        scalar("11")
    );
    assert_eq!(
        completed["hostWrites"]["noctium/PrivateStateMixed.Wallet/recipient"]["value"],
        point(generator * EmbeddedFr::from(11u64))
    );
    assert_eq!(completed["hostWrites"][amount_key]["value"], "42");
    let plan: Plan =
        serde_json::from_slice(&fs::read(root.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap();
    let circuit = load_circuit(fs::File::open(root.join(format!("{stem}.zkir"))).unwrap()).unwrap();
    let state = create_state(&plan, &BTreeMap::from([("count".into(), json!("1"))])).unwrap();
    let mut execution = prepare(
        &plan,
        &serde_json::from_value(completed["inputs"].clone()).unwrap(),
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .unwrap();
    check(&execution, &circuit).unwrap();
    assert_eq!(execution.returns_json()["accepted"], true);
    assert_eq!(execution.returns_json()["amountResult"], "42");
    assert_eq!(
        execution.preimage.private_transcript,
        [
            Fr::from(11u64),
            Fr::from(23u64),
            Fr::from(1u64),
            Fr::from(1u64),
            Fr::from(7u64),
            recipient.x().unwrap(),
            recipient.y().unwrap(),
            Fr::from(2u64),
            Fr::from(1u64),
            Fr::from(19u64),
            Fr::from(3u64),
            Fr::from(0u64),
            Fr::from(42u64),
        ]
    );
    execution.preimage.private_transcript[2] = Fr::from(0u64);
    refused(
        execution.preimage.check(circuit.as_ir()),
        "Failed direct assertion",
    );
    execution.preimage.private_transcript[2] = Fr::from(1u64);
    // The source asserts that the recipient is the public key of the secret.
    let mut other_secret = execution.preimage.clone();
    other_secret.private_transcript[4] = Fr::from(8u64);
    refused(
        other_secret.check(circuit.as_ir()),
        "Failed direct assertion",
    );
    let other = generator * EmbeddedFr::from(8u64);
    let mut other_recipient = execution.preimage.clone();
    other_recipient.private_transcript[5..7]
        .copy_from_slice(&[other.x().unwrap(), other.y().unwrap()]);
    refused(
        other_recipient.check(circuit.as_ir()),
        "Failed direct assertion",
    );
}

fn pair_value(amount: &str) -> Json {
    json!({
        "kind":"struct",
        "id":"TypedWitness.Pair",
        "fields":[
            {"name":"amount","value":{"kind":"uint","maximum":"255","value":amount}},
            {"name":"okay","value":{"kind":"bool","value":true}}
        ]
    })
}

#[test]
fn fixed_composite_arguments_and_results_keep_component_types_and_private_leaves() {
    let attempt = "f".repeat(64);
    let request = pair_value("7");
    let inputs = BTreeMap::from([
        ("expected".into(), json!("14")),
        ("request".into(), request.clone()),
    ]);
    let (mut session, plan) = bound_session(PAIR_PLAN, inputs, &attempt);
    let pending = session.advance().unwrap();
    assert_eq!(pending["request"]["name"], "pair");
    assert_eq!(
        pending["request"]["arguments"],
        json!([{"name":"request","type":"Aggregate:t0"}])
    );
    assert_eq!(
        session.private_request().unwrap()["arguments"]["request"],
        request
    );
    let result = pair_value("14");
    session
        .resume_typed(reply(&pending["request"], &attempt, "value", Some(result)))
        .unwrap();
    let complete = session.advance().unwrap();
    assert_eq!(complete["status"], "completed");
    assert_eq!(complete["result"]["kind"], "struct");
    let completion = session
        .private_completion(&binding(&plan)["nativeRelation"])
        .unwrap();
    assert_eq!(completion["inputs"]["request.amount"], "7");
    assert_eq!(completion["inputs"]["request.okay"], "1");
    assert_eq!(completion["inputs"]["$helper7"], "14");
    assert_eq!(completion["inputs"]["$helper8"], "1");
    assert_eq!(completion["hostWrites"]["cache/last"]["value"], "14");
}

#[test]
#[ignore = "requires fresh WitnessSource Lean artifacts"]
fn aggregate_argument_binds_hosted_callee_and_typed_caller() {
    let artifacts =
        std::path::PathBuf::from(std::env::var_os("NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS").unwrap());
    assemble_pair_arguments(|name| std::fs::read(artifacts.join(name)).unwrap());
}

fn assemble_pair_arguments(
    read: impl Fn(&str) -> Vec<u8>,
) -> (
    noctium_runtime::assembly::NativeIntent,
    noctium_runtime::CheckedCircuit,
    noctium_runtime::CheckedCircuit,
) {
    use base_crypto::hash::HashOutput;
    use coin_structure::contract::ContractAddress;
    use ledger::structure::INITIAL_PARAMETERS;
    use noctium_runtime::{
        Plan,
        assembly::{CheckedNativeCall, assemble_checked_calls},
        create_state, load_circuit, prepare,
    };
    use onchain_runtime::{context::QueryContext, state::EntryPointBuf};
    use rand::rngs::OsRng;
    use transient_crypto::curve::Fr;

    let load = |stem: &str| {
        let plan = serde_json::from_slice::<Plan>(&read(&format!("{stem}.impact.json"))).unwrap();
        (plan, read(&format!("{stem}.zkir")))
    };
    let callee_stem = "TypedWitness.PairCallArguments.claim";
    let (callee_plan, callee_bytes) = load(callee_stem);
    let (caller_plan, caller_bytes) = load("TypedWitness.PairCaller.forward");
    let callee_circuit = load_circuit(callee_bytes.as_slice()).unwrap();
    let caller_circuit = load_circuit(caller_bytes.as_slice()).unwrap();
    let control = String::from_utf8(read(&format!("{callee_stem}.witness.control.json"))).unwrap();
    let request = pair_value("7");
    let inputs = BTreeMap::from([
        ("expected".into(), json!("14")),
        ("request".into(), request.clone()),
    ]);
    let attempt = "f".repeat(64);
    let (mut session, control) = bound_session(&control, inputs.clone(), &attempt);
    let pending = session.advance().unwrap();
    assert_eq!(pending["request"]["name"], "pair");
    assert_eq!(
        session.private_request().unwrap()["arguments"]["request"],
        request
    );
    session
        .resume_typed(reply(
            &pending["request"],
            &attempt,
            "value",
            Some(pair_value("14")),
        ))
        .unwrap();
    assert_eq!(session.advance().unwrap()["status"], "completed");
    let relation = serde_json::from_slice::<Json>(&callee_bytes).unwrap();
    assert_eq!(binding(&control)["nativeRelation"], relation);
    let handoff = session.private_completion(&relation).unwrap();
    // Match the invocation target used by bound_session.
    let callee_address = ContractAddress(HashOutput([0xaa; 32]));
    let caller_address = ContractAddress(HashOutput([8; 32]));
    let callee_state = create_state(
        &callee_plan,
        &BTreeMap::from([("total".into(), json!("1"))]),
    )
    .unwrap();
    let callee = prepare(
        &callee_plan,
        &serde_json::from_value(handoff["inputs"].clone()).unwrap(),
        &callee_state,
        &INITIAL_PARAMETERS,
        callee_address,
    )
    .unwrap();
    assert_eq!(callee.preimage.inputs, [Fr::from(7u64), Fr::from(1u64)]);
    assert_eq!(
        callee.preimage.private_transcript,
        [Fr::from(14u64), Fr::from(1u64)]
    );
    assert_eq!(
        callee.returns_json(),
        BTreeMap::from([("amount".into(), json!("14"))])
    );
    assert_eq!(
        callee.after.state,
        create_state(
            &callee_plan,
            &BTreeMap::from([("total".into(), json!("14"))])
        )
        .unwrap()
    );
    let caller_state = create_state(
        &caller_plan,
        &BTreeMap::from([(
            "route".into(),
            json!({"kind":"bytes", "values":callee_address.0.0}),
        )]),
    )
    .unwrap();
    let assemble = |amount: &str, okay: bool, expected: &str| {
        let caller = prepare(
            &caller_plan,
            &BTreeMap::from([
                ("opening".into(), json!("101")),
                ("requestAmount".into(), json!(amount)),
                ("requestOkay".into(), json!(okay)),
                ("expected".into(), json!(expected)),
            ]),
            &caller_state,
            &INITIAL_PARAMETERS,
            caller_address,
        )
        .unwrap();
        assemble_checked_calls(
            &[
                CheckedNativeCall {
                    execution: &caller,
                    circuit: &caller_circuit,
                    initial_context: QueryContext::new(caller_state.clone(), caller_address),
                    entry_point: EntryPointBuf(b"forward".to_vec()),
                    communication_commitment_rand: Fr::from(53u64),
                },
                CheckedNativeCall {
                    execution: &callee,
                    circuit: &callee_circuit,
                    initial_context: QueryContext::new(callee_state.clone(), callee_address),
                    entry_point: EntryPointBuf(b"claim".to_vec()),
                    communication_commitment_rand: Fr::from(101u64),
                },
            ],
            &INITIAL_PARAMETERS,
            1_800_000_000,
            &mut OsRng,
        )
    };
    let intent = assemble("7", true, "14").unwrap();
    {
        let mut calls = intent.calls();
        assert!(calls.next().unwrap().calls(calls.next().unwrap()));
        assert!(calls.next().is_none());
    }
    refused_in(
        "amount",
        assemble("6", true, "14"),
        "contract claim has no matching later call in this intent",
    );
    refused_in(
        "approval",
        assemble("7", false, "14"),
        "contract claim has no matching later call in this intent",
    );
    refused_in(
        "result",
        assemble("7", true, "13"),
        "contract claim has no matching later call in this intent",
    );

    for fields in [
        json!(["request.okay", "request.amount"]),
        json!(["request.amount"]),
    ] {
        let mut changed = binding(&control);
        changed["callInputs"] = fields;
        let text = changed.to_string();
        let digest = hex::encode(Sha256::digest(text.as_bytes()));
        let context = source_context(&signatures(&control), &attempt);
        let mut altered = control.clone();
        altered["binding"] = json!(text);
        let rejected = Session::from_json_with_invocation_target(
            altered,
            inputs.clone(),
            context,
            Some(&digest),
            Some(InvocationTarget {
                contract_address: "a".repeat(64),
                entrypoint: "claim".into(),
            }),
        );
        let Err(error) = rejected else {
            panic!("invalid aggregate call arguments were accepted")
        };
        assert!(
            error.to_string().contains("all leaves in layout order"),
            "{error:#}"
        );
    }
    (intent, callee_circuit, caller_circuit)
}

#[test]
#[ignore = "requires fresh WitnessSource artifacts and the pinned K9 SRS"]
fn aggregate_argument_proves_the_assembled_callee_commitment() -> anyhow::Result<()> {
    prove_pair_arguments(None)
}

#[test]
#[ignore = "requires fresh WitnessSource artifacts and pinned K9 parameters"]
fn aggregate_argument_proves_the_assembled_caller_and_callee_commitments() -> anyhow::Result<()> {
    let srs = std::fs::read(std::env::var("NOCTIUM_PAIR_CALLER_PROOF_SRS")?)?;
    prove_pair_arguments(Some(&srs))
}

fn prove_pair_arguments(caller_srs: Option<&[u8]>) -> anyhow::Result<()> {
    use base_crypto::fab::AlignedValue;
    use futures::executor::block_on;
    use ledger::structure::ProofPreimageVersioned;
    use noctium_runtime::{artifacts::digest, field_value, proof::TrustedParameters};
    use onchain_runtime::communication_commitment;
    use rand::rngs::OsRng;
    use serialize::tagged_serialize;
    use std::{env, fs, path::PathBuf};
    use transient_crypto::{
        curve::Fr,
        proofs::{ParamsVerifier, Zkir},
    };

    assert_eq!(
        digest(include_bytes!("../../tests/WitnessSource.lean")),
        "b4bda4b8f401ac4dacb5ee9828f96aabe6a437666047c5e7aa6a72e02b1031ad"
    );
    assert_eq!(
        digest(include_bytes!(
            "../../profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
        )),
        "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871"
    );
    let artifacts = PathBuf::from(env::var("NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS")?);
    let read = |name: &str| {
        let pin = match name {
            "noctium.json" => "81a9c494744aee3f3d6d6f5626f1f70223d00a6a6d227ec9e5203827df82ffe2",
            "TypedWitness.PairCallArguments.claim.impact.json" => {
                "46622cd518d0ed66aa50f87d6ae3e5379cff640a6010acb85a39e89d657d31b0"
            }
            "TypedWitness.PairCallArguments.claim.witness.control.json" => {
                "c5cdfa381bd73a1b71e2d18f816ab5e720a7edbfba8fb9a244531d9067dcb27b"
            }
            "TypedWitness.PairCallArguments.claim.witness.json" => {
                "1c7c89294d23e070ad44929888b53a4558170701aa89c09211439dda1865b5c0"
            }
            "TypedWitness.PairCallArguments.claim.zkir" => {
                "5eccda5d14b9530a773e6c5114746c5335ab86d6758727e182bd4da10b66c2da"
            }
            "TypedWitness.PairCaller.forward.impact.json" => {
                "2c714bd8502d3b46e3827cf606f99c0e4003af71f5b47302e0d8a3fbd0014244"
            }
            "TypedWitness.PairCaller.forward.zkir" => {
                "bfb0d1703b39d18ee266304cadf7984bd70de1a60af15a5229e09e4fa4ec6725"
            }
            _ => panic!("unreviewed artifact {name}"),
        };
        let bytes = fs::read(artifacts.join(name)).unwrap();
        assert_eq!(digest(&bytes), pin, "{name}");
        bytes
    };
    read("noctium.json");
    read("TypedWitness.PairCallArguments.claim.witness.json");
    let (intent, circuit, caller_circuit) = assemble_pair_arguments(read);
    assert_eq!(circuit.k(), 9);
    let callee = intent.calls().nth(1).unwrap();
    let ProofPreimageVersioned::V2(preimage) = &callee.proof else {
        panic!("expected the assembled callee preimage")
    };
    let preimage = &**preimage;
    assert_eq!(preimage.inputs, [7u64, 1].map(Fr::from));
    assert_eq!(preimage.private_transcript, [14u64, 1].map(Fr::from));
    assert_eq!(preimage.public_transcript_outputs, [Fr::from(14u64)]);

    // Reconstruct the caller's ordered argument and return with its test opening.
    let commit = |amount: u64, okay: u64, result: u64, opening: u64| {
        let inputs = [amount, okay].map(|n| field_value(Fr::from(n)));
        communication_commitment(
            AlignedValue::concat(inputs.iter()),
            field_value(Fr::from(result)),
            Fr::from(opening),
        )
    };
    let commitment = commit(7, 1, 14, 101);
    assert_eq!(callee.communication_commitment, commitment);
    assert_eq!(
        preimage.communications_commitment,
        Some((commitment, Fr::from(101u64)))
    );
    // Recommit each altered request so the native width checks stand on their own.
    for (amount, okay, reason) in [
        (6, 1, None),
        (7, 0, None),
        (256, 1, Some("is not 8-bit")),
        (7, 2, Some("is not 1-bit")),
    ] {
        let mut changed = preimage.clone();
        changed.inputs = [amount, okay].map(Fr::from).to_vec();
        changed.communications_commitment = Some((commit(amount, okay, 14, 101), Fr::from(101u64)));
        if let Some(reason) = reason {
            refused(changed.check(circuit.as_ir()), reason);
        } else {
            changed.check(circuit.as_ir())?;
        }
    }
    for (slot, value) in [(0, 13u64), (1, 0)] {
        let mut changed = preimage.clone();
        changed.private_transcript[slot] = Fr::from(value);
        refused(changed.check(circuit.as_ir()), "Failed direct assertion");
    }

    let srs = fs::read(env::var("NOCTIUM_PAIR_ARGUMENTS_PROOF_SRS")?)?;
    let params = TrustedParameters::from_bytes(
        &srs,
        circuit.k(),
        "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    )?;
    let verifier_params = ParamsVerifier::read(srs.as_slice())?;
    let (pk, vk) = block_on(circuit.keygen(&params))?;
    // Independently generated by the pinned ZKIR compiler for this 108-row circuit.
    let mut pk_bytes = Vec::new();
    let mut vk_bytes = Vec::new();
    tagged_serialize(&pk, &mut pk_bytes)?;
    tagged_serialize(&vk, &mut vk_bytes)?;
    assert_eq!(
        digest(&pk_bytes),
        "d715ce2c8a058c0240f82d5b536ea54eb4213854d816022f693701aff5870a39"
    );
    assert_eq!(
        digest(&vk_bytes),
        "3bc10c07d8b3a3156ac39d6b291888549e825a4c874f0feffc91cf213452bca3"
    );

    // Five unguarded Impact operations follow the two public header fields.
    let f = Fr::from;
    let field_tag = -f(2u64);
    #[rustfmt::skip]
    let statement = [
        f(0), commitment,
        f(16), f(1), f(1), field_tag, f(14),
        f(12), f(1), field_tag, f(14),
        f(16), f(1), f(1), f(1), f(0),
        f(17), f(1), f(1), f(1), f(14),
        f(145),
    ];
    assert_eq!(preimage.binding_input, statement[0]);
    assert_eq!(preimage.public_transcript_inputs, statement[2..]);
    let (proof, proved, activity) = block_on(circuit.prove(OsRng, &params, pk, preimage))?;
    assert_eq!(activity, [None; 5]);
    assert_eq!(proved, statement);
    vk.verify(&verifier_params, &proof, statement.into_iter())?;
    let altered = [
        commit(6, 1, 14, 101),
        commit(7, 0, 14, 101),
        commit(1, 7, 14, 101),
        commit(7, 1, 13, 101),
        commit(7, 1, 14, 102),
    ];
    for (slot, value) in [(0, f(1)), (6, f(13)), (10, f(13)), (20, f(13))]
        .into_iter()
        .chain(altered.map(|value| (1, value)))
    {
        let mut changed = statement;
        changed[slot] = value;
        refused_in(
            slot,
            vk.verify(&verifier_params, &proof, changed.into_iter()),
            "Invalid outer proof",
        );
    }
    if let Some(srs) = caller_srs {
        prove_pair_caller(&intent, &caller_circuit, read, srs, &altered)?;
    }
    Ok(())
}

fn prove_pair_caller(
    intent: &noctium_runtime::assembly::NativeIntent,
    circuit: &noctium_runtime::CheckedCircuit,
    read: impl Fn(&str) -> Vec<u8>,
    srs: &[u8],
    altered_commitments: &[transient_crypto::curve::Fr],
) -> anyhow::Result<()> {
    use base_crypto::fab::AlignedValue;
    use futures::executor::block_on;
    use ledger::structure::{INITIAL_PARAMETERS, ProofPreimageVersioned};
    use noctium_runtime::{artifacts::digest, create_state, prepare, proof::TrustedParameters};
    use onchain_runtime::{communication_commitment, state::EntryPointBuf};
    use rand::rngs::OsRng;
    use serialize::tagged_serialize;
    use transient_crypto::{
        curve::Fr,
        hash::transient_hash,
        proofs::{ParamsVerifier, Zkir},
    };

    let mut calls = intent.calls();
    let caller = calls.next().unwrap();
    let callee = calls.next().unwrap();
    assert!(caller.calls(callee) && calls.next().is_none());
    assert_eq!(&caller.entry_point[..], b"forward");
    assert_eq!(&callee.entry_point[..], b"claim");
    assert_eq!(callee.address.0.0, [0xaa; 32]);
    let ProofPreimageVersioned::V2(preimage) = &caller.proof else {
        panic!("expected the assembled caller preimage")
    };
    let preimage = &**preimage;
    let f = Fr::from;
    assert!(preimage.inputs.is_empty());
    assert_eq!(preimage.private_transcript, [101u64, 7, 1, 14].map(f));
    let empty = AlignedValue::concat(&[]);
    let own = communication_commitment(empty.clone(), empty, f(53));
    assert_eq!(caller.communication_commitment, own);
    assert_eq!(preimage.communications_commitment, Some((own, f(53))));

    // Bytes32 uses the last byte first, then the low 31 bytes in little-endian order.
    let limbs = |bytes: [u8; 32]| {
        let mut low = bytes;
        low[31] = 0;
        [f(u64::from(bytes[31])), Fr::from_le_bytes(&low).unwrap()]
    };
    let [route_hi, route_lo] = limbs([0xaa; 32]);
    let [entry_hi, entry_lo] = limbs(EntryPointBuf(b"claim".to_vec()).ep_hash().0);
    let linked = callee.communication_commitment;
    let field_tag = -f(2);
    // Reconstruct the route read and the exact claimed call from the same intent.
    #[rustfmt::skip]
    let statement = [
        f(0), own,
        f(48), f(80), f(1), f(1), f(0),
        f(12), f(1), f(32), route_hi, route_lo,
        f(64), f(128), f(1), f(1), f(3), f(48), f(4),
        f(16), f(1), f(3), f(32), f(32), field_tag, route_hi, route_lo,
        entry_hi, entry_lo, linked,
        f(23), f(160), f(16), f(0), f(162), f(64),
    ];
    assert_eq!(preimage.binding_input, statement[0]);
    assert_eq!(preimage.public_transcript_inputs, statement[2..]);
    assert_eq!(preimage.public_transcript_outputs, [route_hi, route_lo]);
    assert_eq!(entry_hi, f(138));
    assert_eq!(transient_hash(&preimage.private_transcript), linked);

    // The assembled address repeats a byte. Prepare an asymmetric route to
    // distinguish both limb order and byte order in the production read.
    let impact = read("TypedWitness.PairCaller.forward.impact.json");
    let plan = serde_json::from_slice(&impact)?;
    let route: [u8; 32] = std::array::from_fn(|i| i as u8);
    let state = create_state(
        &plan,
        &BTreeMap::from([("route".into(), json!({"kind":"bytes","values":route}))]),
    )?;
    let alternate = prepare(
        &plan,
        &BTreeMap::from([
            ("opening".into(), json!("101")),
            ("requestAmount".into(), json!("7")),
            ("requestOkay".into(), json!(true)),
            ("expected".into(), json!("14")),
        ]),
        &state,
        &INITIAL_PARAMETERS,
        caller.address,
    )?;
    let mut tape = statement[2..].to_vec();
    let route_fields = limbs(route);
    tape[8..10].copy_from_slice(&route_fields);
    tape[23..25].copy_from_slice(&route_fields);
    assert_eq!(alternate.preimage.public_transcript_outputs, route_fields);
    assert_eq!(alternate.preimage.public_transcript_inputs, tape);
    let alternate_activity = alternate.preimage.check(circuit.as_ir())?;
    assert_eq!(alternate_activity, [None; 12]);

    // Keep the read, the claim and both proposed route fields consistent.
    // Only the caller's 8- and 248-bit constraints distinguish these cases.
    let mut limit = [0u8; 32];
    limit[31] = 1;
    let limit = Fr::from_le_bytes(&limit).unwrap();
    for (hi, lo, reason) in [
        (f(255), limit - f(1), None),
        (f(256), route_lo, Some("is not 8-bit")),
        (route_hi, limit, Some("is not 248-bit")),
    ] {
        let mut changed = preimage.clone();
        changed.public_transcript_outputs.copy_from_slice(&[hi, lo]);
        for offset in [8, 23] {
            changed.public_transcript_inputs[offset..offset + 2].copy_from_slice(&[hi, lo]);
        }
        if let Some(reason) = reason {
            refused(changed.check(circuit.as_ir()), reason);
        } else {
            changed.check(circuit.as_ir())?;
        }
    }
    // Recompute the linked digest to distinguish a range error from a
    // mismatch with the original public claim. No new callee is assembled.
    for (slot, value, reason) in [
        (1, 255, None),
        (1, 256, Some("is not 8-bit")),
        (2, 0, None),
        (2, 2, Some("Expected boolean, found: 02")),
        (3, 255, None),
        (3, 256, Some("is not 8-bit")),
    ] {
        let mut changed = preimage.clone();
        changed.private_transcript[slot] = f(value);
        changed.public_transcript_inputs[27] = transient_hash(&changed.private_transcript);
        if let Some(reason) = reason {
            refused(changed.check(circuit.as_ir()), reason);
        } else {
            changed.check(circuit.as_ir())?;
        }
    }
    for lane in 0..4 {
        let mut changed = preimage.clone();
        match lane {
            0 => changed.inputs.push(f(0)),
            1 => changed.private_transcript.push(f(0)),
            2 => changed.public_transcript_outputs.push(f(0)),
            _ => changed.public_transcript_inputs.push(f(0)),
        }
        refused_in(
            lane,
            changed.check(circuit.as_ir()),
            if lane == 0 {
                "Expected 0 raw inputs, received 1"
            } else {
                "Transcripts not fully consumed"
            },
        );
    }
    for (slot, value) in [(0, 102), (1, 6), (2, 0), (3, 13)] {
        let mut changed = preimage.clone();
        changed.private_transcript[slot] = f(value);
        refused(
            changed.check(circuit.as_ir()),
            "Public transcript input mismatch for input 27;",
        );
    }
    assert_eq!(circuit.k(), 9);
    let params = TrustedParameters::from_bytes(
        srs,
        circuit.k(),
        "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    )?;
    let verifier_params = ParamsVerifier::read(srs)?;
    let (pk, vk) = block_on(circuit.keygen(&params))?;
    // Independently regenerated by the pinned ZKIR compiler for the 234-row caller.
    let mut pk_bytes = Vec::new();
    let mut vk_bytes = Vec::new();
    tagged_serialize(&pk, &mut pk_bytes)?;
    tagged_serialize(&vk, &mut vk_bytes)?;
    assert_eq!(
        digest(&pk_bytes),
        "c6687e3900557816f1d9670495fa42e234f02618fddcca8f3e8f7750cd24c3dd"
    );
    assert_eq!(
        digest(&vk_bytes),
        "265bfa262023386eadac0a04662b70a84cf4a2289fbc890667f835966eff0369"
    );
    let (proof, proved, activity) = block_on(circuit.prove(OsRng, &params, pk, preimage))?;
    assert_eq!(activity, [None; 12]);
    assert_eq!(proved, statement);
    vk.verify(&verifier_params, &proof, statement.into_iter())?;
    // The same altered headers, return and opening rejected by the callee
    // must also invalidate the caller's claimed call.
    for (slot, value) in [(0, f(1)), (1, linked)]
        .into_iter()
        .chain([10, 11, 25, 26, 27, 28].map(|slot| (slot, f(0))))
        .chain(altered_commitments.iter().map(|&value| (29, value)))
    {
        let mut changed = statement;
        changed[slot] = value;
        refused_in(
            slot,
            vk.verify(&verifier_params, &proof, changed.into_iter()),
            "Invalid outer proof",
        );
    }
    if let Some(path) = std::env::var_os("NOCTIUM_PAIR_CALLER_STATEMENT_FIXTURE") {
        use noctium_runtime::field_decimal;
        use std::io::Write;
        use transient_crypto::{proofs::ProofPreimage, repr::FieldRepr};

        // Fixed synthetic samples only. Neither proof bytes nor random
        // prover material enter the cross-language comparison.
        let decimals = |xs: &[Fr]| xs.iter().copied().map(field_decimal).collect::<Vec<_>>();
        let sample = |address: [u8; 32],
                      input: &ProofPreimage,
                      groups: Vec<Vec<Fr>>,
                      activity: &[Option<usize>]| {
            assert!(input.inputs.is_empty());
            assert_eq!(input.private_transcript, [101u64, 7, 1, 14].map(f));
            assert_eq!(input.public_transcript_outputs, limbs(address));
            assert_eq!(groups.len(), 12);
            assert_eq!(groups.concat(), input.public_transcript_inputs);
            json!({
                "route":address, "callInputs":decimals(&input.inputs),
                "privateTape":decimals(&input.private_transcript),
                "publicOutputs":decimals(&input.public_transcript_outputs),
                "publicInputs":decimals(&input.public_transcript_inputs),
                "groups":groups.iter().map(|g| decimals(g)).collect::<Vec<_>>(),
                "activity":activity,
            })
        };
        let assembled = caller
            .guaranteed_transcript
            .iter()
            .chain(&caller.fallible_transcript)
            .flat_map(|part| part.program.iter_deref())
            .map(|op| op.field_vec())
            .collect();
        let prepared = alternate
            .guaranteed
            .iter()
            .chain(&alternate.fallible)
            .flat_map(|part| part.program.iter_deref())
            .map(|op| op.field_vec())
            .collect();
        let fixture = json!({
            "schemaVersion":1, "operation":"TypedWitness.PairCaller.forward", "k":circuit.k(),
            "impactSha256":digest(&impact),
            "callSha256":digest(&read("TypedWitness.PairCaller.forward.zkir")),
            "assembled":sample(callee.address.0.0, preimage, assembled, &activity),
            "prepared":sample(route, &alternate.preimage, prepared, &alternate_activity),
            "proofStatement":decimals(&proved),
        });
        std::fs::File::create_new(path)?.write_all(&serde_json::to_vec(&fixture)?)?;
    }
    Ok(())
}

#[test]
fn same_provider_across_live_sessions_rejects_crossed_replies() {
    let (mut first, _) = bound_session(SCALAR_PLAN, scalar_inputs(), &"1".repeat(64));
    let (mut second, _) = bound_session(
        SCALAR_PLAN,
        BTreeMap::from([
            ("expected".into(), json!("22")),
            ("seed".into(), json!("9")),
        ]),
        &"2".repeat(64),
    );
    let a = first.advance().unwrap();
    let b = second.advance().unwrap();
    assert_eq!(a["request"]["name"], b["request"]["name"]);
    assert_ne!(a["request"]["requestId"], b["request"]["requestId"]);
    refused(
        second.resume_typed(reply(
            &a["request"],
            &"1".repeat(64),
            "value",
            Some(json!("0")),
        )),
        "invalid typed control host response",
    );
    refused(
        first.resume_typed(reply(
            &b["request"],
            &"2".repeat(64),
            "value",
            Some(json!("0")),
        )),
        "invalid typed control host response",
    );
    assert_eq!(first.advance().unwrap(), a);
    assert_eq!(second.advance().unwrap(), b);
}

#[test]
fn unit_and_zero_leaf_nominal_calls_have_canonical_values_and_keep_call_records() {
    let attempt = "9".repeat(64);
    let (mut unit, unit_plan) = bound_session(UNIT_PLAN, BTreeMap::new(), &attempt);
    let pending = unit.advance().unwrap();
    assert_eq!(pending["request"]["name"], "unit");
    assert_eq!(pending["request"]["arguments"], json!([]));
    refused(
        unit.resume_typed(reply(
            &pending["request"],
            &attempt,
            "value",
            Some(Json::Null),
        )),
        "invalid Unit value",
    );
    let mut missing = reply_json(
        &pending["request"],
        &attempt,
        "value",
        Some(json!({"kind":"unit"})),
    );
    missing.as_object_mut().unwrap().remove("value");
    refused(
        unit.resume_typed(serde_json::from_value::<TypedResponse>(missing).unwrap()),
        "missing typed provider value",
    );
    assert_eq!(unit.advance().unwrap(), pending);
    unit.resume_typed(reply(
        &pending["request"],
        &attempt,
        "value",
        Some(json!({"kind":"unit"})),
    ))
    .unwrap();
    assert_eq!(unit.advance().unwrap()["status"], "completed");
    let relation = binding(&unit_plan)["nativeRelation"].clone();
    assert_eq!(
        unit.private_completion(&relation).unwrap()["inputs"],
        json!({})
    );

    let (mut empty, empty_plan) = bound_session(EMPTY_PLAN, BTreeMap::new(), &attempt);
    let pending = empty.advance().unwrap();
    assert_eq!(pending["request"]["arguments"], json!([]));
    empty
        .resume_typed(reply(
            &pending["request"],
            &attempt,
            "value",
            Some(json!({"kind":"struct","id":"TypedWitness.Empty","fields":[]})),
        ))
        .unwrap();
    assert_eq!(empty.advance().unwrap()["status"], "completed");
    let relation = binding(&empty_plan)["nativeRelation"].clone();
    assert_eq!(
        empty.private_completion(&relation).unwrap()["inputs"],
        json!({})
    );

    let (mut failed, _) = bound_session(UNIT_PLAN, BTreeMap::new(), &attempt);
    let pending = failed.advance().unwrap();
    assert_eq!(
        failed
            .resume_typed(reply(&pending["request"], &attempt, "error", None))
            .unwrap()["status"],
        "failed"
    );
}

#[test]
fn native_typed_plans_require_a_frozen_matching_target_before_execution() {
    let plan: Json = serde_json::from_str(SCALAR_PLAN).unwrap();
    let digest = hex::encode(Sha256::digest(plan["binding"].as_str().unwrap().as_bytes()));
    let attempt = "8".repeat(64);
    let context = source_context(&signatures(&plan), &attempt);
    refused(
        Session::from_json_with_binding_sha256(
            plan.clone(),
            scalar_inputs(),
            context,
            Some(&digest),
        ),
        "native witness invocation target required",
    );
    let wrong_context = source_context(&signatures(&plan), &attempt);
    refused(
        Session::from_json_with_invocation_target(
            plan,
            scalar_inputs(),
            wrong_context,
            Some(&digest),
            Some(InvocationTarget {
                contract_address: "a".repeat(64),
                entrypoint: "other".into(),
            }),
        ),
        "native witness invocation entrypoint mismatch",
    );
}

#[test]
fn typed_witness_providers_cannot_impersonate_reserved_state_journal_operations() {
    let attempt = "c".repeat(64);
    for operation in [host::STAGE, host::CAS] {
        let mut plan: Json = serde_json::from_str(UNIT_PLAN).unwrap();
        plan["mode"] = json!("host");
        plan["binding"] = Json::Null;
        plan["witnesses"][0]["operation"] = json!(operation);
        let context = source_context(&signatures(&plan), &attempt);
        refused(
            Session::from_json(plan, BTreeMap::new(), context),
            "private state journal operations are reserved for source effects",
        );
    }
}
