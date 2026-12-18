//! Exercise actual emitted CALL constraints independently of provider and host checks.
use noctium_runtime::{Plan, check, create_state, prepare, zkir::IrSource};
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use transient_crypto::curve::Fr;

#[cfg(feature = "zkir-320")]
const SCALAR_PLAN: &str =
    include_str!("fixtures/witness/320/TypedWitness.ScalarWitness.claim.impact.json");
#[cfg(feature = "zkir-321")]
const SCALAR_PLAN: &str =
    include_str!("fixtures/witness/321/TypedWitness.ScalarWitness.claim.impact.json");
#[cfg(feature = "zkir-320")]
const PAIR_PLAN: &str =
    include_str!("fixtures/witness/320/TypedWitness.PairWitness.claim.impact.json");
#[cfg(feature = "zkir-321")]
const PAIR_PLAN: &str =
    include_str!("fixtures/witness/321/TypedWitness.PairWitness.claim.impact.json");
#[cfg(feature = "zkir-320")]
const SCALAR_CIRCUIT: &[u8] =
    include_bytes!("fixtures/witness/320/TypedWitness.ScalarWitness.claim.zkir");
#[cfg(feature = "zkir-321")]
const SCALAR_CIRCUIT: &[u8] =
    include_bytes!("fixtures/witness/321/TypedWitness.ScalarWitness.claim.zkir");
#[cfg(feature = "zkir-320")]
const PAIR_CIRCUIT: &[u8] =
    include_bytes!("fixtures/witness/320/TypedWitness.PairWitness.claim.zkir");
#[cfg(feature = "zkir-321")]
const PAIR_CIRCUIT: &[u8] =
    include_bytes!("fixtures/witness/321/TypedWitness.PairWitness.claim.zkir");

fn check_mutations(plan_json: &str, circuit_bytes: &[u8], inputs: Json, mutations: &[(&str, u64)]) {
    let plan: Plan = serde_json::from_str(plan_json).unwrap();
    let inputs: BTreeMap<String, Json> = serde_json::from_value(inputs).unwrap();
    let initial = create_state(&plan, &BTreeMap::from([("total".into(), json!("0"))])).unwrap();
    let mut execution = prepare(
        &plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
    .unwrap();
    let circuit = IrSource::load(circuit_bytes).unwrap();
    check(&execution, &circuit).unwrap();
    let private_names: Vec<_> = plan
        .circuit
        .inputs
        .iter()
        .filter(|input| input.visibility == "private")
        .map(|input| input.name.as_str())
        .collect();
    assert_eq!(
        private_names.len(),
        execution.preimage.private_transcript.len()
    );
    for (name, dishonest_value) in mutations {
        let position = private_names
            .iter()
            .position(|input| input == name)
            .unwrap();
        let honest_value = execution.preimage.private_transcript[position];
        execution.preimage.private_transcript[position] = Fr::from(*dishonest_value);
        // The host evaluator and provider validators have already run. Only the
        // upstream native relation checker sees this altered private preimage.
        assert!(
            check(&execution, &circuit).is_err(),
            "unchecked leaf {name}"
        );
        execution.preimage.private_transcript[position] = honest_value;
        check(&execution, &circuit).unwrap();
    }
}

#[test]
fn official_call_checker_rejects_each_dishonest_scalar_witness() {
    check_scalar(SCALAR_PLAN, SCALAR_CIRCUIT);
}

fn check_scalar(plan: &str, circuit: &[u8]) {
    check_mutations(
        plan,
        circuit,
        json!({
            "expected":"14", "seed":"7", "$helper3":"1", "$helper6":"1",
            "$helper9":"14", "$helper12":"1", "$helper15":"14"
        }),
        &[
            ("$helper3", 0),
            ("$helper6", 0),
            ("$helper9", 13),
            ("$helper12", 0),
            ("$helper15", 13),
            ("$helper9", 256),
        ],
    );
}

#[test]
fn official_call_checker_rejects_dishonest_nominal_result_and_encodings() {
    check_pair(PAIR_PLAN, PAIR_CIRCUIT);
}

fn check_pair(plan: &str, circuit: &[u8]) {
    check_mutations(
        plan,
        circuit,
        json!({
            "expected":"14", "request.amount":"7", "request.okay":"1",
            "$helper7":"14", "$helper8":"1"
        }),
        &[
            ("$helper7", 13),
            ("$helper7", 256),
            ("$helper8", 0),
            ("$helper8", 2),
            ("request.amount", 256),
            ("request.okay", 2),
        ],
    );
}

#[cfg(feature = "zkir-321")]
#[test]
#[ignore = "requires freshly emitted WitnessSource ledger and witness artifacts"]
fn emitted_callbacks_bind_the_checked_scalar_and_nominal_inputs() -> anyhow::Result<()> {
    use std::{env, fs, path::PathBuf};

    let root = PathBuf::from(env::var("NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS")?);
    for (name, expected, verify) in [
        (
            "ScalarWitness",
            json!([
                ["$helper3"],
                ["$helper6"],
                ["$helper9"],
                ["$helper12"],
                ["$helper15"]
            ]),
            check_scalar as fn(&str, &[u8]),
        ),
        ("PairWitness", json!([["$helper7", "$helper8"]]), check_pair),
    ] {
        let read =
            |suffix: &str| fs::read(root.join(format!("TypedWitness.{name}.claim.{suffix}")));
        let circuit = read("zkir")?;
        let control: Json = serde_json::from_slice(&read("witness.control.json")?)?;
        let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
        assert_eq!(
            binding,
            serde_json::from_slice::<Json>(&read("witness.json")?)?
        );
        assert_eq!(
            binding["nativeRelation"],
            serde_json::from_slice::<Json>(&circuit)?
        );
        let names: Vec<_> = binding["calls"]
            .as_array()
            .unwrap()
            .iter()
            .map(|call| &call["inputs"])
            .collect();
        assert_eq!(json!(names), expected);
        verify(std::str::from_utf8(&read("impact.json")?)?, &circuit);
    }
    Ok(())
}

#[cfg(feature = "zkir-321")]
#[test]
#[ignore = "requires fresh WitnessSource 3.2.1 ledger, witness and control artifacts"]
fn emitted_pair_control_drives_the_optimized_claim() -> anyhow::Result<()> {
    prepared_pair_claim()?;
    Ok(())
}

#[cfg(feature = "zkir-321")]
fn prepared_pair_claim() -> anyhow::Result<(noctium_runtime::Execution, IrSource)> {
    use noctium_runtime::{
        artifacts::digest,
        control::{InvocationTarget, Session},
        host,
    };
    use std::{env, fs, path::PathBuf};

    let root = PathBuf::from(env::var("NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS")?);
    let read =
        |suffix: &str| fs::read(root.join(format!("TypedWitness.PairWitness.claim.{suffix}")));
    let control_bytes = read("witness.control.json")?;
    assert_eq!(
        digest(&control_bytes),
        "e7b50e68dab10019d65ed30376c4acc3125731d2211b02822bab2102dd359eeb"
    );
    let control: Json = serde_json::from_slice(&control_bytes)?;
    let binding = read("witness.json")?;
    let binding_digest = digest(&binding);
    assert_eq!(
        binding_digest,
        "3546da7ec46ddb5def530d194b0f1c4f85a3c2874aaf7308aa3dc537f441f7ad"
    );
    assert_eq!(control["binding"], std::str::from_utf8(&binding)?);
    let circuit = read("zkir")?;
    assert_eq!(
        digest(&circuit),
        "7b20626911c207f51fadca82ae381432abf01c793383a4fea74e007a108069ab"
    );
    let relation: Json = serde_json::from_slice(&circuit)?;
    assert_eq!(
        serde_json::from_slice::<Json>(&binding)?["nativeRelation"],
        relation
    );

    // For this call the default 3.2.1 lowering drops only repeated checks.
    let mut previous: Json = serde_json::from_slice(PAIR_CIRCUIT)?;
    let instructions = previous["instructions"].as_array_mut().unwrap();
    assert_eq!(instructions.len(), 47);
    let mut kept = Vec::new();
    for instruction in instructions.drain(..) {
        if matches!(
            instruction["op"].as_str(),
            Some("constrain_bits" | "assert")
        ) && kept.contains(&instruction)
        {
            continue;
        }
        kept.push(instruction);
    }
    assert_eq!(kept.len(), 36);
    *instructions = kept;
    assert_eq!(previous, relation);

    let pair = |amount: &str, okay: bool| {
        json!({
            "kind":"struct", "id":"TypedWitness.Pair",
            "fields":[
                {"name":"amount", "value":{"kind":"uint", "maximum":"255", "value":amount}},
                {"name":"okay", "value":{"kind":"bool", "value":okay}}
            ]
        })
    };
    let respond = |id: &str, amount: &str, okay: bool| -> anyhow::Result<Session> {
        let attempt = id.repeat(64);
        let context = serde_json::from_value(json!({
            "protocolVersion":1, "namespace":"noctium", "baseRevision":"preview-r0",
            "attemptId":attempt, "commitCapability":"commit",
            "capabilities":[
                {"id":"pair","namespace":"noctium","keyPrefix":"lookup/","operations":["noctium.pair.v1"]},
                {"id":"private","namespace":"noctium","keyPrefix":"cache/","operations":[host::STAGE]},
                {"id":"commit","namespace":"noctium","keyPrefix":"cache/","operations":[host::CAS]}
            ],
            "operations":[{"operation":"noctium.pair.v1","argumentSchema":{"request":"Aggregate:t0"},
                "resultSchema":"Aggregate:t0"}],
            "providers":[{"input":"pair","operation":"noctium.pair.v1","capability":"pair","arguments":{}}]
        }))?;
        let mut session = Session::from_json_with_invocation_target(
            control.clone(),
            BTreeMap::from([
                ("expected".into(), json!("14")),
                ("request".into(), pair("7", true)),
            ]),
            context,
            Some(&binding_digest),
            Some(InvocationTarget {
                contract_address: "a".repeat(64),
                entrypoint: "claim".into(),
            }),
        )?;
        let pending = session.advance()?;
        let request = &pending["request"];
        assert_eq!(request["name"], "pair");
        assert_eq!(
            session.private_request()?["arguments"]["request"],
            pair("7", true)
        );
        session.resume_typed(serde_json::from_value(json!({
            "protocolVersion":2, "requestId":request["requestId"], "attemptId":attempt,
            "operation":"noctium.pair.v1", "capability":"pair", "schema":request["schema"],
            "outcome":"value", "value":pair(amount, okay)
        }))?)?;
        Ok(session)
    };
    for (id, amount, okay) in [("b", "13", true), ("c", "14", false)] {
        let mut session = respond(id, amount, okay)?;
        let failed = session.advance()?;
        assert_eq!(failed["status"], "failed");
        assert_eq!(failed["error"]["code"], "execution_rejected");
        assert!(failed["hostWrites"].is_null());
        assert!(session.private_completion(&relation).is_err());
    }
    let mut session = respond("f", "14", true)?;
    assert_eq!(session.advance()?["status"], "completed");
    assert!(
        session
            .private_completion(&serde_json::from_slice(PAIR_CIRCUIT)?)
            .is_err()
    );
    let completion = session.private_completion(&relation)?;
    assert_eq!(completion["hostWrites"]["cache/last"]["value"], "14");
    assert_eq!(
        completion["inputs"],
        json!({
            "expected":"14", "request.amount":"7", "request.okay":"1",
            "$helper7":"14", "$helper8":"1"
        })
    );
    let impact = read("impact.json")?;
    assert_eq!(
        digest(&impact),
        "4a8ed37f277a5acd1192f2ac85b0fee6fb343f62a1f3e2af9a97971135800048"
    );
    let plan: Plan = serde_json::from_slice(&impact)?;
    let total =
        |value: &str| create_state(&plan, &BTreeMap::from([("total".into(), json!(value))]));
    let execution = prepare(
        &plan,
        &serde_json::from_value(completion["inputs"].clone())?,
        &total("0")?,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    let circuit = IrSource::load(circuit.as_slice())?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    assert_eq!(execution.after.state, total("14")?);
    Ok((execution, circuit))
}

#[cfg(feature = "zkir-321")]
#[test]
#[ignore = "requires fresh WitnessSource artifacts and NOCTIUM_PAIR_WITNESS_PROOF_SRS pointing to the official K7 SRS"]
fn emitted_pair_claim_proves_and_verifies_the_bound_statement() -> anyhow::Result<()> {
    use transient_crypto::proofs::Zkir;
    let (mut execution, circuit) = prepared_pair_claim()?;
    assert_eq!(circuit.k(), 7);
    assert_eq!(
        execution.preimage.private_transcript,
        [7u64, 1, 14, 1].map(Fr::from)
    );
    // Bypass host checks and alter each reply leaf independently at the native boundary.
    for (slot, changed) in [(2, 13u64), (3, 0)] {
        let original = execution.preimage.private_transcript[slot];
        execution.preimage.private_transcript[slot] = Fr::from(changed);
        assert!(check(&execution, &circuit).is_err());
        execution.preimage.private_transcript[slot] = original;
    }
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    // Two header fields, then the first five-field Impact push carries expected.
    assert_eq!(
        execution.preimage.public_transcript_inputs[4],
        Fr::from(14u64)
    );
    verify_claim(
        &execution,
        &circuit,
        "6602598a58f0779c2c202a080ded7e3236ec1bed2eeea4989edfbadf6177dc45",
        "09fbb2cbba08107900bf453d988c275d7903a142eefa19753abbd9de738161bd",
        [6],
    )?;
    Ok(())
}

#[cfg(feature = "zkir-321")]
fn decimals(fields: &[Fr]) -> Vec<String> {
    fields
        .iter()
        .copied()
        .map(noctium_runtime::field_decimal)
        .collect()
}

#[cfg(feature = "zkir-321")]
fn change(tape: &str, index: usize, value: Fr, accepted: bool) -> Json {
    json!([tape, index, noctium_runtime::field_decimal(value), accepted])
}

#[cfg(feature = "zkir-321")]
#[test]
#[ignore = "requires fresh WitnessSource artifacts and NOCTIUM_PAIR_WITNESS_PROOF_SRS pointing to the official K7 SRS"]
fn emitted_scalar_claim_proves_and_verifies_the_bound_statement() -> anyhow::Result<()> {
    use noctium_runtime::{artifacts::digest, field_decimal};
    use onchain_runtime::state::StateValue;
    use std::{env, fs, io::Write, path::PathBuf};
    use transient_crypto::{
        fab::AlignedValueExt, hash::transient_commit, proofs::Zkir, repr::FieldRepr,
    };

    let root = PathBuf::from(env::var("NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS")?);
    let read =
        |suffix: &str| fs::read(root.join(format!("TypedWitness.ScalarWitness.claim.{suffix}")));
    let impact = read("impact.json")?;
    let bytes = read("zkir")?;
    assert_eq!(
        digest(&impact),
        "7ff9ef2745646e2ca3cee0ffefc2beb7bdc0a1a4a24a2de2f7ee41df150e7bf2"
    );
    assert_eq!(
        digest(&bytes),
        "2633a900cefbc639c58b1fea4b8b003c145f637854543239ac832c243a45a0f7"
    );
    let plan: Plan = serde_json::from_slice(&impact)?;
    let circuit = IrSource::load(bytes.as_slice())?;
    assert_eq!(circuit.k(), 7);
    let total = |n: u64| {
        create_state(
            &plan,
            &BTreeMap::from([("total".into(), json!(n.to_string()))]),
        )
    };
    let zero = Fr::from(0u64);
    let one = Fr::from(1u64);
    let marker = zero - Fr::from(2u64);
    // Direct processor inputs. Host callback order and binding are checked separately.
    let run = |expected: u64, seed: u64, old: u64| -> anyhow::Result<_> {
        let inputs = serde_json::from_value(json!({
            "expected":expected.to_string(), "seed":seed.to_string(), "$helper3":"1",
            "$helper6":"1", "$helper9":expected.to_string(), "$helper12":"1",
            "$helper15":expected.to_string(),
        }))?;
        let execution = prepare(
            &plan,
            &inputs,
            &total(old)?,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        let activity = check(&execution, &circuit)?;
        assert_eq!(activity, vec![None; 5]);
        assert_eq!(execution.after.state, total(expected)?);
        // SDKScalarRelation.slots and .groups, independently of op.field_repr.
        let x = Fr::from(expected);
        let preimage = &execution.preimage;
        assert!(preimage.inputs.is_empty());
        assert_eq!(
            preimage.private_transcript,
            [Fr::from(seed), one, one, x, one, x]
        );
        assert_eq!(preimage.public_transcript_outputs, [x]);
        let groups = [
            vec![Fr::from(16u64), one, one, marker, x],
            vec![Fr::from(12u64), one, marker, x],
            vec![Fr::from(16u64), one, one, marker, zero],
            vec![Fr::from(17u64), one, one, marker, x],
            vec![Fr::from(145u64)],
        ];
        let actual: Vec<_> = execution
            .guaranteed
            .iter()
            .chain(&execution.fallible)
            .flat_map(|part| part.program.iter_deref())
            .map(|op| op.field_vec())
            .collect();
        assert_eq!(actual, groups);
        assert_eq!(preimage.public_transcript_inputs, groups.concat());
        // Diagnostic prepare uses zero binding and opening. No committed arguments or returns.
        assert_eq!(preimage.binding_input, zero);
        assert_eq!(
            preimage.communications_commitment,
            Some((transient_commit(&[] as &[Fr], zero), zero))
        );
        let StateValue::Array(slots) = execution.after.state.get_ref() else {
            anyhow::bail!("missing scalar ledger")
        };
        let Some(StateValue::Cell(cell)) = slots.get(0) else {
            anyhow::bail!("missing total cell")
        };
        let mut successor = Vec::new();
        cell.value_only_field_repr(&mut successor);
        let (commitment, _) = preimage.communications_commitment.unwrap();
        // Only the three synthetic test cases enter this projection. Never serialize
        // a live request, proof bytes, random opening, wallet or host state.
        let observation = json!({
            "expected":expected.to_string(), "seed":seed.to_string(), "old":old.to_string(),
            "total":decimals(&successor), "activity":activity,
            "bindingInput":field_decimal(preimage.binding_input),
            "commitment":field_decimal(commitment), "callInputs":decimals(&preimage.inputs),
            "privateTape":decimals(&preimage.private_transcript),
            "publicOutputs":decimals(&preimage.public_transcript_outputs),
            "publicInputs":decimals(&preimage.public_transcript_inputs),
            "groups":actual.iter().map(|group| decimals(group)).collect::<Vec<_>>(),
        });
        Ok((execution, observation))
    };
    let (_, low) = run(0, 255, 255)?;
    let (_, high) = run(255, 0, 0)?;
    let (mut execution, sample) = run(14, 7, 19)?;
    let mut changes = Vec::new();
    // A different in-range seed is admissible. Only its range is constrained.
    execution.preimage.private_transcript[0] = Fr::from(255u64);
    let alternate = check(&execution, &circuit);
    changes.push(change(
        "privateTape",
        0,
        execution.preimage.private_transcript[0],
        alternate.is_ok(),
    ));
    alternate?;
    execution.preimage.private_transcript[0] = Fr::from(7u64);
    for (slot, changed) in [256u64, 0, 0, 13, 0, 13].into_iter().enumerate() {
        let original = execution.preimage.private_transcript[slot];
        execution.preimage.private_transcript[slot] = Fr::from(changed);
        let accepted = check(&execution, &circuit).is_ok();
        changes.push(change(
            "privateTape",
            slot,
            execution.preimage.private_transcript[slot],
            accepted,
        ));
        assert!(!accepted, "accepted private slot {slot}");
        execution.preimage.private_transcript[slot] = original;
    }
    execution.preimage.public_transcript_outputs[0] = Fr::from(13u64);
    let accepted = check(&execution, &circuit).is_ok();
    changes.push(change(
        "publicOutputs",
        0,
        execution.preimage.public_transcript_outputs[0],
        accepted,
    ));
    assert!(!accepted);
    execution.preimage.public_transcript_outputs[0] = Fr::from(14u64);
    for slot in 0..20 {
        let original = execution.preimage.public_transcript_inputs[slot];
        execution.preimage.public_transcript_inputs[slot] = original - one;
        let accepted = check(&execution, &circuit).is_ok();
        changes.push(change(
            "publicInputs",
            slot,
            execution.preimage.public_transcript_inputs[slot],
            accepted,
        ));
        assert!(!accepted, "accepted Impact field {slot}");
        execution.preimage.public_transcript_inputs[slot] = original;
    }
    check(&execution, &circuit)?;
    let (proved, proof_changes) = verify_claim(
        &execution,
        &circuit,
        "6562daef72e883e917da3c1b717153e4be9e79b596625311ef476b9db9b3fba8",
        "68158626b25f84549786a1b5f75d993b1a9ae02853e8a1dd4bc3fd08befc8482",
        0..22,
    )?;
    if let Some(path) = env::var_os("NOCTIUM_SCALAR_STATEMENT_FIXTURE") {
        changes.extend(proof_changes);
        let fixture = json!({
            "schemaVersion":1, "operation":"TypedWitness.ScalarWitness.claim",
            "callSha256":digest(&bytes), "impactSha256":digest(&impact), "k":circuit.k(),
            "cases":[low, high, sample], "proofStatement":decimals(&proved),
            "changes":changes,
        });
        fs::File::create_new(path)?.write_all(&serde_json::to_vec(&fixture)?)?;
    }
    Ok(())
}

#[cfg(feature = "zkir-321")]
fn verify_claim(
    execution: &noctium_runtime::Execution,
    circuit: &IrSource,
    prover_hash: &str,
    verifier_hash: &str,
    changed_positions: impl IntoIterator<Item = usize>,
) -> anyhow::Result<(Vec<Fr>, Vec<Json>)> {
    use futures::executor::block_on;
    use noctium_runtime::{artifacts::digest, proof::TrustedParameters};
    use rand::rngs::OsRng;
    use serialize::tagged_serialize;
    use transient_crypto::proofs::{ParamsVerifier, Zkir};

    let srs = std::fs::read(std::env::var("NOCTIUM_PAIR_WITNESS_PROOF_SRS")?)?;
    let params = TrustedParameters::from_bytes(
        &srs,
        circuit.k(),
        "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d",
    )?;
    let verifier_params = ParamsVerifier::read(srs.as_slice())?;
    let (pk, vk) = block_on(circuit.keygen(&params))?;
    // Independently generated with the pinned 3.2.1 CLI, matching CALL and K7 SRS.
    let mut pk_bytes = Vec::new();
    let mut vk_bytes = Vec::new();
    tagged_serialize(&pk, &mut pk_bytes)?;
    tagged_serialize(&vk, &mut vk_bytes)?;
    assert_eq!(digest(&pk_bytes), prover_hash);
    assert_eq!(digest(&vk_bytes), verifier_hash);

    // No skipped Impact groups. The public header precedes the ordered operation fields.
    assert!(execution.activity_schedule.iter().all(Option::is_none));
    let preimage = &execution.preimage;
    let (commitment, _) = preimage.communications_commitment.expect("CALL commitment");
    let mut statement: Vec<_> = [preimage.binding_input, commitment]
        .into_iter()
        .chain(preimage.public_transcript_inputs.iter().copied())
        .collect();
    let (proof, proved, activity) = block_on(circuit.prove(OsRng, &params, pk, preimage))?;
    assert_eq!(activity, execution.activity_schedule);
    assert_eq!(proved, statement);
    vk.verify(&verifier_params, &proof, statement.iter().copied())?;
    let mut changes = Vec::new();
    for slot in changed_positions {
        let original = statement[slot];
        statement[slot] = original - Fr::from(1u64);
        let accepted = vk
            .verify(&verifier_params, &proof, statement.iter().copied())
            .is_ok();
        changes.push(change("statement", slot, statement[slot], accepted));
        assert!(!accepted, "accepted changed proof statement field {slot}");
        statement[slot] = original;
    }
    Ok((proved, changes))
}
