#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use futures::executor::block_on;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, MODULUS, Plan, canonical_field, check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state, field_decimal, field_value,
    host::{self, Capability, Context, Limits, Operation, Provider},
    load_circuit, prepare,
    proof::TrustedParameters,
};
use onchain_runtime::state::ChargedState;
use rand::rngs::OsRng;
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    env, fs,
    path::{Path, PathBuf},
};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, Zkir},
};

const EXPECTED_ROOT: &str =
    "23615363679718302500648733510038242834016166715802047945282536128750549339216";
const PROOF_K: u8 = 9;
const RELATION_SHA256: &str = "e520c5af4e9f66197348bcfbf954d4b5e6f16e9f8ee84ae5c84c2375dc64d65e";
const OFFICIAL_SRS_SHA256: &str =
    "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";

fn artifacts() -> PathBuf {
    env::var_os("NOCTIUM_MERKLE_PATH_TYPES_DIR")
        .map(PathBuf::from)
        .expect("set fresh outputs in NOCTIUM_MERKLE_PATH_TYPES_DIR")
}

fn context(control: &Json, attempt_id: &str) -> Context {
    let signature = &control["witnesses"][0];
    let name = signature["name"].as_str().unwrap().to_owned();
    let operation = signature["operation"].as_str().unwrap().to_owned();
    let capability = signature["capability"].as_str().unwrap().to_owned();
    let arguments = signature["parameters"]
        .as_array()
        .unwrap()
        .iter()
        .map(|parameter| {
            (
                parameter["name"].as_str().unwrap().to_owned(),
                parameter["type"].as_str().unwrap().to_owned(),
            )
        })
        .collect();
    Context {
        protocol_version: 1,
        namespace: "noctium".into(),
        base_revision: "merkle-path-types-test".into(),
        attempt_id: attempt_id.into(),
        capabilities: vec![
            Capability {
                id: capability.clone(),
                namespace: "noctium".into(),
                key_prefix: "lookup/".into(),
                operations: vec![operation.clone()],
            },
            Capability {
                id: "private".into(),
                namespace: "noctium".into(),
                key_prefix: "cache/".into(),
                operations: vec![host::STAGE.into()],
            },
            Capability {
                id: "commit".into(),
                namespace: "noctium".into(),
                key_prefix: "cache/".into(),
                operations: vec![host::CAS.into()],
            },
        ],
        operations: vec![Operation {
            operation: operation.clone(),
            argument_schema: arguments,
            result_schema: signature["resultType"].as_str().unwrap().into(),
        }],
        providers: vec![Provider {
            input: name,
            operation,
            capability,
            arguments: BTreeMap::new(),
        }],
        commit_capability: "commit".into(),
        limits: Limits::default(),
    }
}

fn session(control: &Json, attempt_id: &str) -> Session {
    let binding_text = control["binding"].as_str().unwrap();
    let binding: Json = serde_json::from_str(binding_text).unwrap();
    let digest = hex::encode(Sha256::digest(binding_text.as_bytes()));
    Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::new(),
        context(control, attempt_id),
        Some(&digest),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: binding["target"]["entrypoint"].as_str().unwrap().into(),
        }),
    )
    .unwrap()
}

fn reply(request: &Json, attempt_id: &str, value: Json) -> TypedResponse {
    serde_json::from_value(json!({
        "protocolVersion": 2,
        "requestId": request["requestId"],
        "attemptId": attempt_id,
        "outcome": "value",
        "operation": request["operation"],
        "capability": request["capability"],
        "schema": request["schema"],
        "value": value,
    }))
    .unwrap()
}

fn digest(field: &str) -> Json {
    json!({
        "kind":"struct", "id":"MerkleTreeDigest", "fields":[
            {"name":"field","value":{"kind":"native","value":field}}
        ]
    })
}

fn path_entry(sibling: &str, direction: Json) -> Json {
    json!({
        "kind":"struct", "id":"MerkleTreePathEntry", "fields":[
            {"name":"sibling","value":digest(sibling)},
            {"name":"goes_left","value":{"kind":"bool", "value":direction}}
        ]
    })
}

/// The Native leaf that `insertHash` stores for a Bytes32 hash, as an honest caller computes it.
fn stored_leaf(hash: &[u8]) -> String {
    field_decimal(Fr::from_le_bytes(&hash[..31]).unwrap())
}

fn leaf_payload(leaf: &str, entries: Vec<Json>) -> Json {
    json!({
        "kind":"struct", "id":"MerklePathRootNoLeafHash.Path", "fields":[
            {"name":"leaf","value":{"kind":"native","value":leaf}},
            {"name":"path","value":{"kind":"vector","items":entries}}
        ]
    })
}

fn path_payload(direction: Option<Json>, depth: usize) -> Json {
    let siblings = ["17", "29", "41"];
    let directions = [json!(true), json!(false), json!(true)];
    let entries = (0..depth)
        .map(|index| {
            path_entry(
                siblings[index],
                direction
                    .clone()
                    .unwrap_or_else(|| directions[index].clone()),
            )
        })
        .collect::<Vec<_>>();
    leaf_payload(&stored_leaf(&(1u8..=32).collect::<Vec<_>>()), entries)
}

fn reject_provider_payload(control: &Json, value: Json, reason: &str) {
    let attempt_id = "b".repeat(64);
    let mut session = session(control, &attempt_id);
    let pending = session.advance().unwrap();
    assert_eq!(pending["status"], "need_host");
    refused(
        session.resume_typed(reply(&pending["request"], &attempt_id, value)),
        reason,
    );
}

fn check_path_root(
    directory: &Path,
    stem: &str,
    control: &Json,
    payload: Json,
) -> anyhow::Result<Json> {
    let (execution, _) = check_path_execution(directory, stem, control, payload)?;
    Ok(execution.returns_json()["root"].clone())
}

fn completed_inputs(control: &Json, payload: Json) -> anyhow::Result<BTreeMap<String, Json>> {
    let attempt_id = "a".repeat(64);
    let mut session = session(control, &attempt_id);
    let pending = session.advance()?;
    assert_eq!(pending["status"], "need_host");
    session.resume_typed(reply(&pending["request"], &attempt_id, payload))?;
    assert_eq!(session.advance()?["status"], "completed");
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    let completion = session.private_completion(&binding["nativeRelation"])?;
    Ok(serde_json::from_value(completion["inputs"].clone())?)
}

fn check_path_execution(
    directory: &Path,
    stem: &str,
    control: &Json,
    payload: Json,
) -> anyhow::Result<(Execution, CheckedCircuit)> {
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.impact.json")),
    )?)?;
    let relation = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let inputs = completed_inputs(control, payload)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let execution = prepare(
        &plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    Ok((execution, relation))
}

#[test]
#[ignore = "requires fresh MerklePathRootNoLeafHash outputs in NOCTIUM_MERKLE_PATH_TYPES_DIR"]
fn nested_merkle_path_preserves_entry_order_and_checks_provider_shape() -> anyhow::Result<()> {
    let directory = artifacts();
    let stem = "MerklePathRootNoLeafHashSource.digest";
    let control: Json = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let (execution, relation) =
        check_path_execution(&directory, stem, &control, path_payload(None, 2))?;
    assert_eq!(execution.returns_json()["root"], digest(EXPECTED_ROOT));
    let mut reversed = execution.preimage;
    assert_eq!(reversed.private_transcript[2], Fr::from(1u64));
    reversed.private_transcript[2] = Fr::from(0u64);
    let (changed, _) = check_path_execution(
        &directory,
        stem,
        &control,
        path_payload(Some(json!(false)), 2),
    )?;
    assert_eq!(
        reversed.private_transcript,
        changed.preimage.private_transcript
    );
    assert_ne!(changed.returns_json()["root"], digest(EXPECTED_ROOT));
    refused(
        reversed.check(relation.as_ir()),
        "Communications commitment mismatch",
    );

    reject_provider_payload(
        &control,
        path_payload(Some(json!(2)), 2),
        "aggregate Boolean is not a JSON boolean",
    );
    reject_provider_payload(
        &control,
        path_payload(None, 1),
        "aggregate vector length mismatch",
    );

    let mut wrong_entry_id = path_payload(None, 2);
    wrong_entry_id["fields"][1]["value"]["items"][0]["id"] = json!("WrongPathEntry");
    reject_provider_payload(&control, wrong_entry_id, "aggregate nominal type mismatch");
    let mut wrong_digest_id = path_payload(None, 2);
    wrong_digest_id["fields"][1]["value"]["items"][0]["fields"][0]["value"]["id"] =
        json!("WrongMerkleDigest");
    reject_provider_payload(&control, wrong_digest_id, "aggregate nominal type mismatch");
    Ok(())
}

#[test]
#[ignore = "requires fresh MerklePathRootNoLeafHash outputs in NOCTIUM_MERKLE_PATH_TYPES_DIR"]
fn no_leaf_hash_root_matches_compact_at_depth_zero_and_three() -> anyhow::Result<()> {
    let directory = artifacts();
    for (depth, stem, path_id, expected) in [
        (
            0,
            "MerklePathRootNoLeafHashZeroSource.digestZero",
            "MerklePathRootNoLeafHashZero.Path",
            "54980096196880238888162309298627284197919427551736292421657099673115230721",
        ),
        (
            3,
            "MerklePathRootNoLeafHashThreeSource.digestThree",
            "MerklePathRootNoLeafHashThree.Path",
            "16638844364555447002226514103550815772834617616994228403980866356241338707105",
        ),
    ] {
        let control: Json = serde_json::from_reader(fs::File::open(
            directory.join(format!("{stem}.witness.control.json")),
        )?)?;
        let mut payload = path_payload(None, depth);
        payload["id"] = json!(path_id);
        assert_eq!(
            check_path_root(&directory, stem, &control, payload)?,
            digest(expected),
            "depth {depth}"
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh MerklePathRootNoLeafHash outputs in NOCTIUM_MERKLE_PATH_TYPES_DIR"]
fn a_leaf_is_spent_once_for_every_encoding() -> anyhow::Result<()> {
    let directory = artifacts();
    let load = |entry: &str| -> anyhow::Result<(Plan, CheckedCircuit)> {
        let stem = directory.join(format!("SpentLeafSource.{entry}"));
        let file = |suffix: &str| fs::File::open(format!("{}.{suffix}", stem.display()));
        Ok((
            serde_json::from_reader(file("impact.json")?)?,
            load_circuit(file("zkir")?)?,
        ))
    };
    let (add_plan, add_relation) = load("addHash")?;
    let (plan, relation) = load("spend")?;
    let control: Json = serde_json::from_reader(fs::File::open(
        directory.join("SpentLeafSource.spend.witness.control.json"),
    )?)?;
    let hash: Vec<u8> = (1u8..=32).collect();
    let empty = create_state(
        &add_plan,
        &BTreeMap::from([("entries".into(), json!([])), ("spent".into(), json!([]))]),
    )?;
    let added = prepare(
        &add_plan,
        &BTreeMap::from([("leafHash".into(), json!({"kind":"bytes", "values":hash}))]),
        &empty,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    check(&added, &add_relation)?;
    let payload = |leaf: &str| {
        leaf_payload(
            leaf,
            vec![path_entry("0", json!(true)), path_entry("0", json!(true))],
        )
    };
    let spend = |leaf: &str, state: &ChargedState<Db>| -> anyhow::Result<Execution> {
        let execution = prepare(
            &plan,
            &completed_inputs(&control, payload(leaf))?,
            state,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        check(&execution, &relation)?;
        Ok(execution)
    };
    let leaf = stored_leaf(&hash);
    let spent = spend(&leaf, &added.after.state)?.after.state;
    refused(
        spend(&leaf, &spent),
        "native circuit assertion or preimage check failed",
    );

    // The dropped byte does not reach the leaf, so no choice of it gives a second marker.
    for last in [0u8, 33, 255] {
        let mut other = hash.clone();
        other[31] = last;
        assert_eq!(stored_leaf(&other), leaf);
    }
    // A second name of the same field element is refused before it reaches the circuit.
    let unreduced = num_bigint::BigUint::parse_bytes(leaf.as_bytes(), 10).unwrap()
        + num_bigint::BigUint::parse_bytes(MODULUS.as_bytes(), 10).unwrap();
    reject_provider_payload(
        &control,
        payload(&unreduced.to_string()),
        "aggregate scalar outside declared range",
    );
    reject_provider_payload(
        &control,
        payload(&format!("0{leaf}")),
        "expected canonical aggregate scalar decimal",
    );
    // Any other field element has a root that the tree never had.
    let next = field_decimal(canonical_field(&leaf)? + Fr::from(1u64));
    refused(
        spend(&next, &spent),
        "native circuit assertion or preimage check failed",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh MerklePathRootNoLeafHash outputs and the pinned trusted SRS"]
fn merkle_path_entry_generates_and_binds_native_proof() -> anyhow::Result<()> {
    let directory = artifacts();
    let stem = "MerklePathRootNoLeafHashSource.digest";
    let control: Json = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let relation_bytes = fs::read(directory.join(format!("{stem}.zkir")))?;
    assert_eq!(
        hex::encode(Sha256::digest(&relation_bytes)),
        RELATION_SHA256
    );
    let relation = load_circuit(relation_bytes.as_slice())?;
    assert_eq!(relation.k(), PROOF_K);
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.impact.json")),
    )?)?;

    let attempt_id = "c".repeat(64);
    let mut invocation = session(&control, &attempt_id);
    let pending = invocation.advance()?;
    assert_eq!(pending["status"], "need_host");
    invocation.resume_typed(reply(
        &pending["request"],
        &attempt_id,
        path_payload(None, 2),
    ))?;
    assert_eq!(invocation.advance()?["status"], "completed");
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    let completion = invocation.private_completion(&binding["nativeRelation"])?;
    let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let execution = prepare(
        &plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    assert_eq!(execution.returns_json()["root"], digest(EXPECTED_ROOT));
    assert_eq!(
        execution.preimage.private_transcript,
        std::iter::once(canonical_field(&stored_leaf(
            &(1u8..=32).collect::<Vec<_>>()
        ))?)
        .chain([17u64, 1, 29, 0].map(Fr::from))
        .collect::<Vec<_>>()
    );

    let mut invalid_direction = execution.preimage.clone();
    invalid_direction.private_transcript[2] = Fr::from(2u64);
    refused(
        invalid_direction.check(relation.as_ir()),
        "Bit bound failed",
    );

    let parameter_bytes = fs::read(
        env::var_os("NOCTIUM_MERKLE_PATH_PROOF_PARAMETERS")
            .expect("NOCTIUM_MERKLE_PATH_PROOF_PARAMETERS"),
    )?;
    let parameters = TrustedParameters::from_bytes(&parameter_bytes, PROOF_K, OFFICIAL_SRS_SHA256)?;
    assert_eq!(parameters.sha256(), OFFICIAL_SRS_SHA256);
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())?;
    let (prover_key, verifier_key) = block_on(relation.keygen(&parameters))?;
    let (proof, statement, activity) =
        block_on(relation.prove(OsRng, &parameters, prover_key, &execution.preimage))?;
    assert_eq!(activity, execution.activity_schedule);
    let (return_commitment, _) = execution
        .preimage
        .communications_commitment
        .expect("public return is bound by the communication commitment");
    assert_eq!(statement.get(1), Some(&return_commitment));
    verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;

    let mut changed_return_commitment = statement;
    changed_return_commitment[1] = return_commitment + Fr::from(1u64);
    refused(
        verifier_key.verify(
            &verifier_parameters,
            &proof,
            changed_return_commitment.iter().copied(),
        ),
        "Invalid outer proof",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh TypedMerklePathRoot outputs in NOCTIUM_TYPED_MERKLE_PATH_ROOT_DIR"]
fn typed_merkle_path_hashes_the_canonical_leaf_and_matches_compact() -> anyhow::Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_TYPED_MERKLE_PATH_ROOT_DIR")?);
    let stem = "TypedMerklePathRootSource.root";
    let control: Json = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let payload = json!({"kind":"struct", "id":"TypedMerklePathRoot.Path", "fields":[
        {"name":"leaf","value":{"kind":"struct", "id":"TypedMerklePathRoot.MixedMerkleLeaf", "fields":[
            {"name":"tag", "value":{"kind":"bytes","values":[12,0,0]}},
            {"name":"details", "value":{"kind":"tuple","items":[
                {"kind":"bool","value":true},
                {"kind":"uint","maximum":"65535","value":"258"},
                {"kind":"enum","id":"TypedMerklePathRoot.LeafMarker","variant":"Only","fields":[]}
            ]}}
        ]}},
        {"name":"path","value":{"kind":"vector","items":[
            path_entry("0", json!(false)), path_entry("0", json!(false))
        ]}}
    ]});
    let root = check_path_root(&directory, stem, &control, payload.clone())?;
    assert_eq!(
        root,
        digest("31400609395615079034746563944767363629115546679921774204850545210160415781421")
    );

    let mut wrong_leaf = payload;
    wrong_leaf["fields"][0]["value"]["id"] = json!("WrongLeaf");
    reject_provider_payload(&control, wrong_leaf, "aggregate nominal type mismatch");
    Ok(())
}

#[test]
#[ignore = "requires fresh FixedByteMerklePath outputs in NOCTIUM_FIXED_BYTE_MERKLE_PATH_DIR"]
fn fixed_byte_merkle_path_matches_compact_in_both_directions() -> anyhow::Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_FIXED_BYTE_MERKLE_PATH_DIR")?);
    let stem = "FixedByteMerklePath.root";
    let control: Json = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let leaf = [1u8, 128, 0, 255];
    let payload = |first_goes_left: bool| {
        json!({"kind":"struct", "id":"FixedByteMerklePath.Path", "fields":[
            {"name":"leaf","value":{"kind":"bytes","values":leaf}},
            {"name":"path","value":{"kind":"vector","items":[
                path_entry("17", json!(first_goes_left)),
                path_entry("29", json!(!first_goes_left))
            ]}}
        ]})
    };
    for (first_goes_left, root) in [
        (
            true,
            "43460874762405577373840353518779454156723919775191638695719126197511748711014",
        ),
        (
            false,
            "5418827883819618659171818453698598583619545996716587883723013221124914701007",
        ),
    ] {
        let (mut execution, relation) =
            check_path_execution(&directory, stem, &control, payload(first_goes_left))?;
        assert_eq!(execution.returns_json()["root"], digest(root));
        let ordered_fields: Vec<_> = leaf
            .into_iter()
            .map(u64::from)
            .chain([
                17,
                u64::from(first_goes_left),
                29,
                u64::from(!first_goes_left),
            ])
            .map(Fr::from)
            .collect();
        assert_eq!(execution.preimage.private_transcript, ordered_fields);
        assert!(execution.preimage.inputs.is_empty());
        let (commitment, randomness) = execution.preimage.communications_commitment.unwrap();
        let commit_root = |root| {
            onchain_runtime::communication_commitment(
                AlignedValue::concat(std::iter::empty::<&AlignedValue>()),
                field_value(root),
                randomness,
            )
        };
        let root = canonical_field(root)?;
        assert_eq!(commitment, commit_root(root));
        execution.preimage.communications_commitment =
            Some((commit_root(root + Fr::from(1u64)), randomness));
        refused(
            execution.preimage.check(relation.as_ir()),
            "Communications commitment mismatch",
        );
    }

    let mut short_leaf = payload(true);
    short_leaf["fields"][0]["value"]["values"] = json!([1, 128, 0]);
    reject_provider_payload(&control, short_leaf, "aggregate byte length mismatch");

    let mut short_path = payload(true);
    short_path["fields"][1]["value"]["items"] = json!([path_entry("17", json!(true))]);
    reject_provider_payload(&control, short_path, "aggregate vector length mismatch");
    Ok(())
}

#[test]
#[ignore = "requires fresh FixedByteMerklePathZero outputs in NOCTIUM_FIXED_BYTE_MERKLE_PATH_DIR"]
fn typed_fixed_byte_leaf_hashes_once_at_depth_zero() -> anyhow::Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_FIXED_BYTE_MERKLE_PATH_DIR")?);
    let stem = "FixedByteMerklePathZero.root";
    let control: Json = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let payload = |leaf: Vec<u8>| {
        json!({"kind":"struct", "id":"FixedByteMerklePathZero.Path", "fields":[
            {"name":"leaf","value":{"kind":"bytes","values":leaf}},
            {"name":"path","value":{"kind":"vector","items":[]}}
        ]})
    };
    let first_root = "87245037283889863152114458741197029242255010271027528819718202959415651015";
    let second_root = "282726604918136521278782807257617679969174669201878267096710299131781239910";
    let (mut first, first_relation) =
        check_path_execution(&directory, stem, &control, payload(vec![1, 128, 0, 255]))?;
    assert_eq!(first.returns_json()["root"], digest(first_root));
    assert_eq!(
        first.preimage.private_transcript,
        [1u64, 128, 0, 255]
            .into_iter()
            .map(Fr::from)
            .collect::<Vec<_>>()
    );
    let (second, _) =
        check_path_execution(&directory, stem, &control, payload(vec![1, 128, 0, 254]))?;
    assert_eq!(second.returns_json()["root"], digest(second_root));

    let (_, randomness) = first.preimage.communications_commitment.unwrap();
    let switched = onchain_runtime::communication_commitment(
        AlignedValue::concat(std::iter::empty::<&AlignedValue>()),
        field_value(canonical_field(second_root)?),
        randomness,
    );
    first.preimage.communications_commitment = Some((switched, randomness));
    refused(
        first.preimage.check(first_relation.as_ir()),
        "Communications commitment mismatch",
    );

    reject_provider_payload(
        &control,
        payload(vec![1, 128, 0]),
        "aggregate byte length mismatch",
    );
    let mut nonempty_path = payload(vec![1, 128, 0, 255]);
    nonempty_path["fields"][1]["value"]["items"] = json!([path_entry("17", json!(true))]);
    reject_provider_payload(&control, nonempty_path, "aggregate vector length mismatch");
    Ok(())
}
