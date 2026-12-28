//! Exercise actual emitted CALL constraints independently of provider and host checks.
#[path = "common/constraints.rs"]
mod constraints;
#[path = "common/refusal.rs"]
mod refusal;
use constraints::Relation;
use noctium_runtime::{CheckedCircuit, Plan, check, create_state, load_circuit, prepare};
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use transient_crypto::curve::Fr;

const SCALAR_PLAN: &str =
    include_str!("fixtures/witness/321/TypedWitness.ScalarWitness.claim.impact.json");
const PAIR_PLAN: &str =
    include_str!("fixtures/witness/321/TypedWitness.PairWitness.claim.impact.json");
const SCALAR_CIRCUIT: &[u8] =
    include_bytes!("fixtures/witness/321/TypedWitness.ScalarWitness.claim.zkir");
const PAIR_CIRCUIT: &[u8] =
    include_bytes!("fixtures/witness/321/TypedWitness.PairWitness.claim.zkir");

fn check_mutations(
    plan_json: &str,
    circuit_bytes: &[u8],
    inputs: Json,
    mutations: &[(&str, u64, &str)],
) {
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
    let circuit = load_circuit(circuit_bytes).unwrap();
    check(&execution, &circuit).unwrap();
    let relation = Relation::new(circuit_bytes);
    let satisfied = |execution: &noctium_runtime::Execution| {
        relation.satisfied(&[], execution, &execution.preimage, &[])
    };
    assert!(satisfied(&execution));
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
    for (name, dishonest_value, reason) in mutations {
        let position = private_names
            .iter()
            .position(|input| input == name)
            .unwrap();
        let honest_value = execution.preimage.private_transcript[position];
        execution.preimage.private_transcript[position] = Fr::from(*dishonest_value);
        // The host evaluator and provider validators have already run. Only the
        // upstream native relation checker sees this altered private preimage.
        refusal::refused_in(name, execution.preimage.check(circuit.as_ir()), reason);
        refusal::refused_in(
            name,
            check(&execution, &circuit),
            "native circuit assertion or preimage check failed",
        );
        assert!(
            !satisfied(&execution),
            "the constraint system accepts {name} = {dishonest_value}"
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
            ("$helper3", 0, "Failed direct assertion"),
            ("$helper6", 0, "Failed direct assertion"),
            ("$helper9", 13, "Failed direct assertion"),
            ("$helper12", 0, "Failed direct assertion"),
            ("$helper15", 13, "Failed direct assertion"),
            ("$helper9", 256, "is not 8-bit"),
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
            ("$helper7", 13, "Failed direct assertion"),
            ("$helper7", 256, "is not 8-bit"),
            ("$helper8", 0, "Failed direct assertion"),
            ("$helper8", 2, "is not 1-bit"),
            ("request.amount", 256, "is not 8-bit"),
            ("request.okay", 2, "is not 1-bit"),
        ],
    );
}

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

#[test]
#[ignore = "requires fresh WitnessSource ledger, witness and control artifacts"]
fn emitted_pair_control_drives_the_optimized_claim() -> anyhow::Result<()> {
    prepared_pair_claim()?;
    Ok(())
}

fn prepared_pair_claim() -> anyhow::Result<(noctium_runtime::Execution, CheckedCircuit)> {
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
        "0a8ee7d1bd3d313303fce2e2c68c54ab6a5f04abb8c9db8ad579823c972300df"
    );
    let control: Json = serde_json::from_slice(&control_bytes)?;
    let binding = read("witness.json")?;
    let binding_digest = digest(&binding);
    assert_eq!(
        binding_digest,
        "366ea68324ae21ccfc31cd1896f3b5ee3e181e6af4b31f778c5d8ea030c8dfcb"
    );
    assert_eq!(control["binding"], std::str::from_utf8(&binding)?);
    let circuit = read("zkir")?;
    assert_eq!(
        digest(&circuit),
        "86ffbce1736c76294b3d08381966be03c2ec25d0253d675a29731053a55669c2"
    );
    let relation: Json = serde_json::from_slice(&circuit)?;
    assert_eq!(
        serde_json::from_slice::<Json>(&binding)?["nativeRelation"],
        relation
    );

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
        refusal::refused(
            session.private_completion(&relation),
            "native witness inputs require a completed bound execution",
        );
    }
    let mut session = respond("f", "14", true)?;
    assert_eq!(session.advance()?["status"], "completed");
    let mut repeated = relation.clone();
    let instructions = repeated["instructions"].as_array_mut().unwrap();
    assert_eq!(instructions[1]["op"], "constrain_bits");
    instructions.insert(2, instructions[1].clone());
    refusal::refused(
        session.private_completion(&repeated),
        "native witness relation mismatch",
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
        "ea54d8446e866d446eaafac0a163598401a35db57ac288c5e7053fcad6abbc59"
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
    let circuit = load_circuit(circuit.as_slice())?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    assert_eq!(execution.after.state, total("14")?);
    Ok((execution, circuit))
}

#[test]
#[ignore = "requires fresh WitnessSource artifacts and NOCTIUM_PAIR_WITNESS_PROOF_SRS pointing to the official K9 SRS"]
fn emitted_pair_claim_proves_and_verifies_the_bound_statement() -> anyhow::Result<()> {
    use transient_crypto::proofs::Zkir;
    let (mut execution, circuit) = prepared_pair_claim()?;
    assert_eq!(circuit.k(), 9);
    assert_eq!(
        execution.preimage.private_transcript,
        [7u64, 1, 14, 1].map(Fr::from)
    );
    // Bypass host checks and alter each reply leaf independently at the native boundary.
    for (slot, changed) in [(2, 13u64), (3, 0)] {
        let original = execution.preimage.private_transcript[slot];
        execution.preimage.private_transcript[slot] = Fr::from(changed);
        refusal::refused_in(
            slot,
            execution.preimage.check(circuit.as_ir()),
            "Failed direct assertion",
        );
        refusal::refused(
            check(&execution, &circuit),
            "native circuit assertion or preimage check failed",
        );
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
        "74595fb4ecdd2fe180d02b321c721c709ac4845d5b3fa43303e835496bff0990",
        "88e32ef60dfa70767f56528cbe9ea659b4a9e8aeaf93c81ccde9e8e703da1abe",
        [6],
    )?;
    Ok(())
}

fn decimals(fields: &[Fr]) -> Vec<String> {
    fields
        .iter()
        .copied()
        .map(noctium_runtime::field_decimal)
        .collect()
}

fn change(tape: &str, index: usize, value: Fr, accepted: bool) -> Json {
    json!([tape, index, noctium_runtime::field_decimal(value), accepted])
}

#[test]
#[ignore = "requires fresh WitnessSource artifacts and NOCTIUM_PAIR_WITNESS_PROOF_SRS pointing to the official K9 SRS"]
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
        "f271beb300c2cf3ca8272fb0c2534d398ac7724b7693b527b6d378406adfb692"
    );
    assert_eq!(
        digest(&bytes),
        "338e14c842cdbbb50fbde5d702f94077bb45c5227a6de839d055ea16cbf56720"
    );
    let plan: Plan = serde_json::from_slice(&impact)?;
    let circuit = load_circuit(bytes.as_slice())?;
    assert_eq!(circuit.k(), 9);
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
            vec![Fr::from(16u64), one, one, one, zero],
            vec![Fr::from(17u64), one, one, one, x],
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
        let result = check(&execution, &circuit);
        changes.push(change(
            "privateTape",
            slot,
            execution.preimage.private_transcript[slot],
            result.is_ok(),
        ));
        refusal::refused(
            execution.preimage.check(circuit.as_ir()),
            if slot == 0 {
                "is not 8-bit"
            } else {
                "Failed direct assertion"
            },
        );
        refusal::refused(result, "native circuit assertion or preimage check failed");
        execution.preimage.private_transcript[slot] = original;
    }
    execution.preimage.public_transcript_outputs[0] = Fr::from(13u64);
    let result = check(&execution, &circuit);
    changes.push(change(
        "publicOutputs",
        0,
        execution.preimage.public_transcript_outputs[0],
        result.is_ok(),
    ));
    refusal::refused(
        execution.preimage.check(circuit.as_ir()),
        "Failed direct assertion",
    );
    refusal::refused(result, "native circuit assertion or preimage check failed");
    execution.preimage.public_transcript_outputs[0] = Fr::from(14u64);
    for slot in 0..20 {
        let original = execution.preimage.public_transcript_inputs[slot];
        execution.preimage.public_transcript_inputs[slot] = original - one;
        let result = check(&execution, &circuit);
        changes.push(change(
            "publicInputs",
            slot,
            execution.preimage.public_transcript_inputs[slot],
            result.is_ok(),
        ));
        refusal::refused(
            execution.preimage.check(circuit.as_ir()),
            &format!("Public transcript input mismatch for input {slot};"),
        );
        refusal::refused(result, "native circuit assertion or preimage check failed");
        execution.preimage.public_transcript_inputs[slot] = original;
    }
    check(&execution, &circuit)?;
    let (proved, proof_changes, key) = verify_claim(
        &execution,
        &circuit,
        "e69a6388abbc675bde16bf16f57747baf05ac5d25bbaeab9bf8530a22e3aed89",
        "181c4c1f190500676438a6b401ca2ab6146c58e835c3b431669b825f199e2e14",
        0..22,
    )?;
    if let Some(path) = env::var_os("NOCTIUM_SCALAR_STATEMENT_FIXTURE") {
        changes.extend(proof_changes);
        let fixture = json!({
            "schemaVersion":1, "operation":"TypedWitness.ScalarWitness.claim",
            "callSha256":digest(&bytes), "impactSha256":digest(&impact),
            "k":key.k, "verifierKeySha256":key.verifier_sha256,
            "cases":[low, high, sample], "proofStatement":decimals(&proved),
            "changes":changes,
        });
        fs::File::create_new(path)?.write_all(&serde_json::to_vec(&fixture)?)?;
    }
    Ok(())
}

struct ProvedKey {
    k: u8,
    verifier_sha256: String,
}

fn verify_claim(
    execution: &noctium_runtime::Execution,
    circuit: &CheckedCircuit,
    prover_hash: &str,
    verifier_hash: &str,
    changed_positions: impl IntoIterator<Item = usize>,
) -> anyhow::Result<(Vec<Fr>, Vec<Json>, ProvedKey)> {
    use futures::executor::block_on;
    use noctium_runtime::{artifacts::digest, proof::TrustedParameters};
    use rand::rngs::OsRng;
    use serialize::tagged_serialize;
    use transient_crypto::proofs::{ParamsVerifier, Zkir};

    let srs = std::fs::read(std::env::var("NOCTIUM_PAIR_WITNESS_PROOF_SRS")?)?;
    let params = TrustedParameters::from_bytes(
        &srs,
        circuit.k(),
        "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    )?;
    let verifier_params = ParamsVerifier::read(srs.as_slice())?;
    let (pk, vk) = block_on(circuit.keygen(&params))?;
    // Independently generated with the pinned ZKIR compiler, matching CALL and K9 SRS.
    let mut pk_bytes = Vec::new();
    let mut vk_bytes = Vec::new();
    tagged_serialize(&pk, &mut pk_bytes)?;
    tagged_serialize(&vk, &mut vk_bytes)?;
    assert_eq!(digest(&pk_bytes), prover_hash);
    assert_eq!(digest(&vk_bytes), verifier_hash);
    let key = ProvedKey {
        k: pk
            .init()
            .map_err(|_| anyhow::anyhow!("the generated prover key does not load"))?
            .k(),
        verifier_sha256: digest(&vk_bytes),
    };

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
        let result = vk.verify(&verifier_params, &proof, statement.iter().copied());
        changes.push(change("statement", slot, statement[slot], result.is_ok()));
        refusal::refused_in(slot, result, "Invalid outer proof");
        statement[slot] = original;
    }
    Ok((proved, changes, key))
}
