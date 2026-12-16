#![cfg(feature = "zkir-330")]

//! Opt-in cross-language proof smoke for the exact Lean-authored IR exports.
//! Run after generating the files with the Lean CLI:
//! NOCTIUM_AUTHORED_STANDALONE_ZKIR=... NOCTIUM_AUTHORED_LEDGER_ZKIR=... MIDNIGHT_PP=... cargo +1.100.0 test --no-default-features --features zkir-330 --test zkir330_authored -- --ignored
//! This stays ignored in normal local and CI runs because the compiler exports
//! and official public-parameter cache are generated separately.

use std::{
    borrow::Cow,
    collections::BTreeMap,
    fs::File,
    io::{self, BufReader},
    path::PathBuf,
};

use futures::executor::block_on;
use noctium_runtime::zkir::IrSource;
use rand::{SeedableRng, rngs::StdRng};
use serde_json::Value as Json;
use serialize::tagged_serialize;
use sha2::{Digest, Sha256};
use transient_crypto::{
    curve::Fr,
    hash::transient_commit,
    proofs::{
        KeyLocation, PARAMS_VERIFIER, ParamsProver, ParamsProverProvider, ProofPreimage,
        ProvingKeyMaterial, Resolver, Zkir,
    },
};

const INPUTS: [u64; 3] = [0, 1, 2];
const OUTPUTS_HEX: [&str; 3] = [
    "0adce03a461e0b599b8fcb8e6b304f984a344dc79e9c625de7f57bd5b3e49ed6",
    "630e9f46c1f70f1091e45f0318856e13f60f70adbf5ffa489f547f1f47a748e5",
    "523b675602a83a5172c413259e4f2d6efd5d5f6b519baa7eac71340c47029939",
];

struct CachedParams {
    root: PathBuf,
}

impl ParamsProverProvider for CachedParams {
    async fn get_params(&self, k: u8) -> io::Result<ParamsProver> {
        ParamsProver::read(BufReader::new(File::open(
            self.root.join(format!("bls_midnight_2p{k}")),
        )?))
    }
}

struct FixtureResolver {
    material: ProvingKeyMaterial,
}

impl Resolver for FixtureResolver {
    async fn resolve_key(&self, key: KeyLocation) -> io::Result<Option<ProvingKeyMaterial>> {
        if key.0 != "lean-authored-330" {
            return Err(io::Error::other("unexpected key location"));
        }
        Ok(Some(self.material.clone()))
    }
}

fn fr_from_hex(value: &str) -> Fr {
    let mut bytes = hex::decode(value).expect("canonical field hex");
    bytes.reverse();
    Fr::from_le_bytes(&bytes).expect("field value is canonical")
}

fn operand(value: &Json, memory: &BTreeMap<String, Fr>) -> Fr {
    let text = value.as_str().expect("native operand is a string");
    if text.starts_with('%') {
        return *memory
            .get(text)
            .unwrap_or_else(|| panic!("missing operand {text}"));
    }
    if let Some(hex) = text.strip_prefix("0x") {
        let bytes = hex::decode(hex).expect("canonical ZKIR immediate hex");
        return Fr::from_le_bytes(&bytes)
            .expect("ZKIR immediate is a canonical little-endian field");
    }
    Fr::from(text.parse::<u64>().expect("small native immediate"))
}

struct Witness {
    transcript_outputs: Vec<Fr>,
    transcript_inputs: Vec<Fr>,
    lane_public_input_indices: Vec<(usize, usize)>,
    outputs: Vec<Fr>,
}

fn expected_witness(json: &Json) -> Witness {
    assert_eq!(json["version"]["major"], 3);
    assert_eq!(json["version"]["minor"], 3);
    let mut memory = BTreeMap::<String, Fr>::new();
    let mut transcript_outputs = Vec::new();
    let mut transcript_inputs = Vec::new();
    let mut lane_public_input_indices = Vec::new();
    let outputs = OUTPUTS_HEX.map(fr_from_hex).to_vec();
    let mut lane_names = BTreeMap::<String, usize>::new();
    let mut public_input_index = 0;
    let mut permutation_count = 0;

    for instruction in json["instructions"].as_array().expect("instructions") {
        match instruction["op"].as_str().expect("instruction opcode") {
            "public_input" => {
                let name = instruction["output"].as_str().expect("input output name");
                let value = Fr::from(INPUTS[public_input_index]);
                public_input_index += 1;
                transcript_outputs.push(value);
                memory.insert(name.to_owned(), value);
            }
            "poseidon_permutation_v1" => {
                permutation_count += 1;
                let input_names = instruction["inputs"]
                    .as_array()
                    .expect("permutation inputs");
                assert_eq!(input_names.len(), 3);
                assert_eq!(
                    input_names
                        .iter()
                        .map(|value| operand(value, &memory))
                        .collect::<Vec<_>>(),
                    INPUTS.map(Fr::from)
                );
                let output_names = instruction["outputs"]
                    .as_array()
                    .expect("permutation outputs");
                assert_eq!(output_names.len(), 3);
                for (lane, (name, value)) in
                    output_names.iter().zip(outputs.iter().copied()).enumerate()
                {
                    let name = name.as_str().expect("lane name").to_owned();
                    lane_names.insert(name.clone(), lane);
                    memory.insert(name, value);
                }
            }
            "impact" => {
                assert_eq!(operand(&instruction["guard"], &memory), Fr::from(1u64));
                for value in instruction["inputs"].as_array().expect("impact inputs") {
                    let name = value.as_str().expect("impact operand");
                    let index = transcript_inputs.len();
                    transcript_inputs.push(operand(value, &memory));
                    if let Some(lane) = lane_names.get(name) {
                        lane_public_input_indices.push((index, *lane));
                    }
                }
            }
            "output" => {}
            other => panic!("unexpected opcode in authored smoke: {other}"),
        }
    }
    assert_eq!(public_input_index, 3);
    assert_eq!(permutation_count, 1);
    assert_eq!(outputs, OUTPUTS_HEX.map(fr_from_hex));
    assert!(!lane_public_input_indices.is_empty());
    if json["outputs"].as_array().expect("outputs").len() == 3 {
        assert_eq!(
            lane_public_input_indices
                .iter()
                .map(|(_, lane)| *lane)
                .collect::<Vec<_>>(),
            [0, 1, 2]
        );
    }
    Witness {
        transcript_outputs,
        transcript_inputs,
        lane_public_input_indices,
        outputs,
    }
}

fn tagged<T: serialize::Serializable + serialize::Tagged>(value: &T) -> Vec<u8> {
    let mut bytes = Vec::new();
    tagged_serialize(value, &mut bytes).expect("tagged serialization");
    bytes
}

async fn prove_exact_file(path_var: &str, hash_var: &str, expected_hash: &str) {
    let path = PathBuf::from(std::env::var(path_var).expect(path_var));
    let raw = std::fs::read(&path).expect("read exact Lean compiler export");
    assert_eq!(hex::encode(Sha256::digest(&raw)), expected_hash);
    assert_eq!(
        std::env::var(hash_var).expect(hash_var),
        expected_hash,
        "run command must pin the exact export SHA-256"
    );
    let source_json: Json = serde_json::from_slice(&raw).expect("Lean export JSON");
    let witness = expected_witness(&source_json);
    let ir = IrSource::load(raw.as_slice()).expect("ZKIR continuation parser accepts Lean export");
    let k = ir.k();
    assert!((6..=8).contains(&k), "authored smoke model grew to K={k}");
    eprintln!("proved Lean export {path_var} sha256={expected_hash} at K={k}");
    let params = CachedParams {
        root: PathBuf::from(std::env::var("MIDNIGHT_PP").expect("MIDNIGHT_PP")),
    };
    let (pk, vk) = ir
        .keygen(&params)
        .await
        .expect("keygen exact authored relation");

    let binding = Fr::from(42u64);
    let comm_rand = Fr::from(7u64);
    let comm = source_json["do_communications_commitment"]
        .as_bool()
        .expect("commitment flag")
        .then(|| (transient_commit(&[] as &[Fr], comm_rand), comm_rand));
    let preimage = ProofPreimage {
        inputs: Vec::new(),
        private_transcript: Vec::new(),
        public_transcript_inputs: witness.transcript_inputs.clone(),
        public_transcript_outputs: witness.transcript_outputs.clone(),
        binding_input: binding,
        communications_commitment: comm,
        key_location: KeyLocation(Cow::Borrowed("lean-authored-330")),
    };
    preimage
        .check(&ir)
        .expect("Lean-authored impact witness passes ZKIR check");

    let material = ProvingKeyMaterial {
        prover_key: tagged(&pk),
        verifier_key: tagged(&vk),
        ir_source: tagged(&ir),
    };
    let resolver = FixtureResolver { material };
    let (proof, _) = preimage
        .prove::<IrSource>(&mut StdRng::from_seed([0x33; 32]), &params, &resolver)
        .await
        .expect("proof of exact Lean-authored relation");

    let mut statement = vec![binding];
    if let Some((commitment, _)) = comm {
        statement.push(commitment);
    }
    statement.extend(witness.transcript_inputs.iter().copied());
    vk.verify(&PARAMS_VERIFIER, &proof, statement.iter().copied())
        .expect("proof verifies against exact public impact lanes");

    let mut changed_statement = statement;
    let offset = 1 + usize::from(comm.is_some());
    for (index, lane) in witness.lane_public_input_indices.iter().copied() {
        changed_statement[offset + index] = witness.outputs[lane] + Fr::from(1u64);
        assert!(
            vk.verify(&PARAMS_VERIFIER, &proof, changed_statement.iter().copied())
                .is_err(),
            "proof accepted changed public lane {lane}"
        );
        changed_statement[offset + index] = witness.outputs[lane];
    }

    let mut changed_preimage = preimage.clone();
    let (index, _) = witness.lane_public_input_indices[0];
    changed_preimage.public_transcript_inputs[index] =
        changed_preimage.public_transcript_inputs[index] + Fr::from(1u64);
    assert!(
        changed_preimage.check(&ir).is_err(),
        "ZKIR check accepted changed lane"
    );
}

#[test]
#[ignore = "requires fresh Lean 3.3 compiler exports and official K6-K8 parameters"]
fn exact_lean_authored_exports_prove_and_reject_changed_public_lanes() {
    block_on(async {
        prove_exact_file(
            "NOCTIUM_AUTHORED_STANDALONE_ZKIR",
            "NOCTIUM_AUTHORED_STANDALONE_ZKIR_SHA256",
            "64b7b59bf594dfb2e97fe9fa3661b34cc22a86f7584ef8d3033baf737304647b",
        )
        .await;
        prove_exact_file(
            "NOCTIUM_AUTHORED_LEDGER_ZKIR",
            "NOCTIUM_AUTHORED_LEDGER_ZKIR_SHA256",
            "4a7abb1e29dbb471e300720cd180239b47187b95f8346fe21dc5dfc78791fb19",
        )
        .await;
    });
}
