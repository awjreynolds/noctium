//! Generates keys and proofs for grouped ZKIR operations and shows that the circuit
//! constraints refuse altered witnesses and altered public values. The altered proofs skip the
//! executor, which would refuse them first.

mod zkir_cases;

use futures::executor::block_on;
use midnight_circuits::instructions::{
    AssignmentInstructions, PublicInputInstructions, RangeCheckInstructions,
};
use midnight_circuits::types::AssignedNative;
use midnight_curves::Fq;
use midnight_proofs::{
    circuit::{Layouter, Value},
    plonk,
};
use midnight_zk_stdlib::{KZG, Relation, ZkStdLib, optimal_k, setup_pk, setup_vk};
use noctium_runtime::zkir::{
    Identifier, IrSource, Preprocessed, ir_instructions::encode::decode_offcircuit,
    ir_types::IrType,
};
use num_bigint::BigUint;
use rand::rngs::OsRng;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeSet,
    env, fs, io,
    panic::{AssertUnwindSafe, catch_unwind},
    sync::Arc,
};
use transient_crypto::{
    curve::Fr,
    proofs::{
        ParamsProver, ParamsProverProvider, ParamsVerifier, Proof, ProverKey, TranscriptHash, Zkir,
    },
};
use zkir_cases::{
    Case, NATIVE, TYPES, load, offered, overloads, pack, replaced, sample, sample_bytes,
};

const MATRIX: &str = include_str!("../../docs/compatibility/zkir-feature-matrix.json");
const K14_SRS_SHA256: &str = "fc253016885ec830e97808c9ec920bb5cab5c21af590380a6cb5eb0538e2b244";
const K9_SRS_SHA256: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";

/// The pinned K14 parameters, reduced to the size of each circuit.
struct Parameters(ParamsProver);

impl Parameters {
    fn read() -> (Self, ParamsVerifier) {
        let path = env::var_os("NOCTIUM_NATIVE_K14_SRS")
            .expect("set NOCTIUM_NATIVE_K14_SRS to the pinned K14 parameters");
        let bytes = fs::read(path).unwrap();
        assert_eq!(hex::encode(Sha256::digest(&bytes)), K14_SRS_SHA256);
        let prover = ParamsProver::read(bytes.as_slice()).unwrap();
        (
            Self(prover),
            ParamsVerifier::read(bytes.as_slice()).unwrap(),
        )
    }
}

impl ParamsProverProvider for Parameters {
    async fn get_params(&self, k: u8) -> io::Result<ParamsProver> {
        let mut parameters = (*self.0.0).clone();
        parameters.downsize(k.into());
        Ok(ParamsProver(Arc::new(parameters)))
    }
}

struct Group {
    test: &'static str,
    k: u8,
    rows: &'static [(&'static str, &'static str)],
}

fn case_for(op: &str, signature: &str) -> (String, Case, Case) {
    let (ty, case, rejected) = TYPES
        .iter()
        .flat_map(|ty| {
            overloads(op, ty)
                .into_iter()
                .map(|(found, case, rejected)| (found, ((*ty).to_owned(), case, rejected)))
                .collect::<Vec<_>>()
        })
        .find_map(|(found, row)| (found == signature).then_some(row))
        .unwrap_or_else(|| panic!("no case for {op} {signature}"));
    if op == "constrain_bits" {
        // The altered value stays inside the bound.
        let case = published(case.expect("%i0", sample(&ty, 3)));
        let altered = replaced(case.clone(), |case| case.inputs[0].1 = sample(&ty, 2));
        return (ty, case, altered);
    }
    if case.results.is_empty() && case.public_inputs.is_empty() && case.returned.is_none() {
        return (ty, case, rejected[0].clone());
    }
    let case = match op {
        "load_constant" => compared_constant(&case, &ty),
        _ => published(case),
    };
    let altered = altered(op, &ty, &case);
    (ty, case, altered)
}

/// Binds a loaded constant to a private input of the same value.
fn compared_constant(case: &Case, ty: &str) -> Case {
    let mut body = case.body.clone();
    body.push(json!({"op":"constrain_eq","a":"%r","b":"%i0"}));
    Case::new(&[(ty, 3)], body)
}

/// Replaces the comparisons with known answers by public outputs.
fn published(mut case: Case) -> Case {
    for (index, (id, encoding)) in std::mem::take(&mut case.results).into_iter().enumerate() {
        let limbs: Vec<_> = (0..encoding.len())
            .map(|limb| format!("%limb_{index}_{limb}"))
            .collect();
        case.body
            .push(json!({"op":"encode","input":id,"outputs":limbs}));
        case.body
            .push(json!({"op":"impact","guard":"0x01","inputs":limbs}));
        case.public_inputs.extend(encoding);
    }
    case
}

/// Another valid value for the first witness, with the original public values.
fn altered(op: &str, ty: &str, case: &Case) -> Case {
    let other = |ty: &str, current: &[Fr]| {
        [4, 5]
            .map(|number| sample(ty, number))
            .into_iter()
            .find(|raw| raw != current)
            .unwrap()
    };
    replaced(case.clone(), |case| match op {
        "public_input" => case.public_outputs = other(ty, &case.public_outputs),
        "private_input" => case.private = other(ty, &case.private),
        "from_bytes" | "from_bytes32" => case.inputs[0].1 = pack(&sample_bytes(ty, 4)),
        _ => {
            let (ty, raw) = &mut case.inputs[0];
            *raw = other(ty, raw);
        }
    })
}

fn rename(value: &mut Json, name: &impl Fn(&str) -> String) {
    match value {
        Json::String(text) if text.starts_with('%') => *text = name(text),
        Json::Array(items) => items.iter_mut().for_each(|item| rename(item, name)),
        Json::Object(fields) => fields.values_mut().for_each(|field| rename(field, name)),
        _ => {}
    }
}

/// Joins cases into one relation with separate identifiers.
fn combine(cases: &[Case]) -> Case {
    let mut joined = Case::default();
    for (part, case) in cases.iter().cloned().enumerate() {
        let first = joined.inputs.len();
        let name = |id: &str| match id.strip_prefix("%i").and_then(|index| index.parse().ok()) {
            Some(index) => format!("%i{}", first + index),
            None::<usize> => format!("%p{part}_{}", &id[1..]),
        };
        joined.body.extend(case.body.into_iter().map(|mut step| {
            rename(&mut step, &name);
            step
        }));
        joined.inputs.extend(case.inputs);
        joined.outputs.extend(case.outputs);
        joined.public_inputs.extend(case.public_inputs);
        joined.public_outputs.extend(case.public_outputs);
        joined.private.extend(case.private);
        assert!(case.returned.is_none() || cases.len() == 1);
        joined.returned = case.returned;
    }
    joined
}

/// The witness a prover supplies: inputs and transcript reads. The circuit computes the rest.
fn witness(case: &Case, honest: &Case) -> Preprocessed {
    let read = |op: &str, transcript: &[Fr]| {
        let mut rest = transcript;
        let mut values = vec![];
        for step in case.body.iter().filter(|step| step["op"] == op) {
            let ty: IrType = serde_json::from_value(step["type"].clone()).unwrap();
            let (raw, tail) = rest.split_at(ty.encoded_len());
            values.push((step["output"].clone(), decode_offcircuit(raw, &ty).unwrap()));
            rest = tail;
        }
        assert!(rest.is_empty());
        values
    };
    let inputs = case.inputs.iter().enumerate().map(|(index, (ty, raw))| {
        let ty: IrType = serde_json::from_value(json!(ty)).unwrap();
        (
            json!(format!("%i{index}")),
            decode_offcircuit(raw, &ty).unwrap(),
        )
    });
    let preimage = honest.preimage();
    Preprocessed {
        memory: inputs
            .chain(read("public_input", &case.public_outputs))
            .chain(read("private_input", &case.private))
            .map(|(id, value)| (serde_json::from_value::<Identifier>(id).unwrap(), value))
            .collect(),
        pis: vec![],
        pi_skips: vec![],
        binding_input: preimage.binding_input.0,
        inner_proofs: vec![],
        comm_comm: preimage
            .communications_commitment
            .map(|(commitment, opening)| (commitment.0, opening.0)),
    }
}

const ONE_CELL_CONFLICT: &str = "error_if_known_and";

struct Keys {
    parameters: ParamsProver,
    verifier_parameters: ParamsVerifier,
    circuit: noctium_runtime::CheckedCircuit,
    prover: ProverKey<IrSource>,
    verifier: transient_crypto::proofs::VerifierKey,
}

impl Keys {
    /// Generates keys and an ordinary proof of the case with its public statement.
    fn generate(case: &Case, k: u8) -> (Self, Proof, Vec<Fr>) {
        let (parameters, verifier_parameters) = Parameters::read();
        let circuit = load(&case.relation());
        assert_eq!(circuit.k(), k);
        let (prover, verifier) = block_on(circuit.keygen(&parameters)).unwrap();
        let preimage = case.preimage();
        let proving = circuit.prove(OsRng, &parameters, prover.clone(), &preimage);
        let (proof, statement, _) = block_on(proving).unwrap();
        let keys = Self {
            parameters: block_on(parameters.get_params(k)).unwrap(),
            verifier_parameters,
            circuit,
            prover,
            verifier,
        };
        (keys, proof, statement)
    }

    fn verifies(&self, proof: &Proof, statement: &[Fr]) -> bool {
        self.verifier
            .verify(&self.verifier_parameters, proof, statement.iter().copied())
            .is_ok()
    }

    /// Proves without the executor. The prover may fail only on unsatisfied constraints, or when
    /// two values that the circuit keeps in one cell differ.
    fn accepts(&self, witness: Preprocessed, statement: &[Fr]) -> bool {
        let instance = statement.iter().map(|value| value.0).collect();
        let proof = midnight_zk_stdlib::prove::<_, TranscriptHash, midnight_zk_stdlib::KZG>(
            self.parameters.as_ref(),
            &*self.prover.init().unwrap(),
            self.circuit.as_ir(),
            &instance,
            witness,
            OsRng,
        );
        match proof {
            Ok(proof) => self.verifies(&Proof::from_bytes(proof), statement),
            Err(midnight_proofs::plonk::Error::ConstraintSystemFailure) => false,
            Err(midnight_proofs::plonk::Error::Synthesis(reason))
                if reason == ONE_CELL_CONFLICT =>
            {
                false
            }
            Err(error) => panic!("the proof failed for another reason: {error:?}"),
        }
    }
}

fn changed(statement: &[Fr], index: usize) -> Vec<Fr> {
    let mut statement = statement.to_vec();
    statement[index] = statement[index] + Fr::from(1u64);
    statement
}

fn constraints_refuse_alterations(group: &Group) {
    let cases: Vec<_> = group
        .rows
        .iter()
        .map(|(op, signature)| case_for(op, signature))
        .collect();
    let accepted: Vec<_> = cases.iter().map(|(_, case, _)| case.clone()).collect();
    let honest = combine(&accepted);
    let (keys, proof, statement) = Keys::generate(&honest, group.k);
    assert!(keys.verifies(&proof, &statement));
    for index in 0..statement.len() {
        assert!(
            !keys.verifies(&proof, &changed(&statement, index)),
            "public value {index} is unbound"
        );
    }
    let supplied = witness(&honest, &honest);
    assert!(keys.accepts(supplied.clone(), &statement));
    assert!(!keys.accepts(supplied, &changed(&statement, statement.len() - 1)));
    for (index, (ty, _, altered)) in cases.iter().enumerate() {
        let (op, signature) = group.rows[index];
        let mut parts = accepted.clone();
        parts[index] = altered.clone();
        let altered = combine(&parts);
        assert!(
            !altered.executes(),
            "the executor accepted {op} {signature}"
        );
        assert!(
            !keys.accepts(witness(&altered, &honest), &statement),
            "the constraints accepted an altered {op} {signature} ({ty})"
        );
    }
}

const GROUPS: [Group; 11] = [
    Group {
        test: "native_constraints",
        k: 9,
        rows: &[
            ("add", "Scalar<BLS12-381>"),
            ("mul", "Scalar<BLS12-381>"),
            ("neg", "Scalar<BLS12-381>"),
            ("inv", "Scalar<BLS12-381>"),
            ("not", "Scalar<BLS12-381>"),
            ("and", "Bool"),
            ("or", "Bool"),
            ("xor", "Bool"),
            ("copy", "Scalar<BLS12-381>"),
            ("encode", "Point<Jubjub>"),
            ("cond_select", "Scalar<BLS12-381>"),
            ("test_eq", "Scalar<BLS12-381>"),
            ("assert", "Scalar<BLS12-381>"),
            ("constrain_bits", "Scalar<BLS12-381>"),
            ("constrain_to_boolean", "Scalar<BLS12-381>"),
            ("constrain_eq", "Scalar<BLS12-381>"),
            ("impact", "Scalar<BLS12-381>"),
            ("impact", "Scalar<BLS12-381> if guard"),
            ("input", "Scalar<BLS12-381>"),
            ("input", "Bool"),
            ("input", "Point<Jubjub>"),
            ("load_constant", "Scalar<BLS12-381>"),
            ("public_input", "Scalar<BLS12-381>"),
            ("public_input", "Scalar<BLS12-381> if guard"),
            ("private_input", "Scalar<BLS12-381>"),
            ("private_input", "Scalar<BLS12-381> if guard"),
            ("transient_hash", "Scalar<BLS12-381>"),
            ("into_coordinates", "Point<Jubjub>"),
            ("from_coordinates", "Scalar<BLS12-381>"),
            ("add", "Point<Jubjub>"),
            ("neg", "Point<Jubjub>"),
            ("cond_select", "Point<Jubjub>"),
        ],
    },
    Group {
        test: "output_constraints",
        k: 9,
        rows: &[("output", "Scalar<BLS12-381>")],
    },
    Group {
        test: "byte_constraints",
        k: 10,
        rows: &[
            ("less_than", "Scalar<BLS12-381>"),
            ("div_mod_power_of_two", "Scalar<BLS12-381>"),
            ("reconstitute_field", "Scalar<BLS12-381>"),
            ("to_bytes", "Scalar<BLS12-381>"),
            ("from_bytes", "Scalar<BLS12-381>"),
            ("into_bytes32", "Scalar<BLS12-381>"),
            ("from_bytes32", "Scalar<BLS12-381>"),
            ("reverse", "Bytes<n>"),
            ("reverse_bytes", "Bytes<n>"),
            ("slice", "Bytes<n>"),
            ("nth", "Bytes<n>"),
            ("concat", "Bytes<n>"),
            ("bytes_into_natives", "Bytes<n>"),
            ("bytes_from_natives", "Scalar<BLS12-381>"),
            ("bytes32_into_low_high", "Bytes<n>"),
            ("bytes32_from_low_high", "Scalar<BLS12-381>"),
            ("input", "Bytes<n>"),
            ("input", "Byte"),
        ],
    },
    Group {
        test: "jubjub_scalar_constraints",
        k: 13,
        rows: &[
            ("jubjub_scalar_from_native", "Scalar<BLS12-381>"),
            ("ec_mul", "Point<Jubjub>"),
            ("ec_mul_generator", "Scalar<Jubjub>"),
            ("hash_to_curve", "Scalar<BLS12-381>"),
            ("input", "Scalar<Jubjub>"),
            ("add", "Scalar<Jubjub>"),
            ("mul", "Scalar<Jubjub>"),
            ("neg", "Scalar<Jubjub>"),
            ("inv", "Scalar<Jubjub>"),
            ("cond_select", "Scalar<Jubjub>"),
        ],
    },
    Group {
        test: "secp256k1_constraints",
        k: 12,
        rows: &[
            ("input", "Point<Secp256k1>"),
            ("add", "Point<Secp256k1>"),
            ("neg", "Point<Secp256k1>"),
            ("cond_select", "Point<Secp256k1>"),
            ("into_coordinates", "Point<Secp256k1>"),
            ("from_coordinates", "Base<Secp256k1>"),
            ("to_bytes", "Point<Secp256k1>"),
            ("from_bytes", "Point<Secp256k1>"),
            ("add", "Scalar<Secp256k1>"),
            ("mul", "Scalar<Secp256k1>"),
            ("inv", "Scalar<Secp256k1>"),
            ("mul", "Base<Secp256k1>"),
            ("inv", "Base<Secp256k1>"),
        ],
    },
    Group {
        test: "secp256r1_constraints",
        k: 13,
        rows: &[
            ("input", "Point<Secp256r1>"),
            ("add", "Point<Secp256r1>"),
            ("neg", "Point<Secp256r1>"),
            ("cond_select", "Point<Secp256r1>"),
            ("into_coordinates", "Point<Secp256r1>"),
            ("from_coordinates", "Base<Secp256r1>"),
            ("to_bytes", "Point<Secp256r1>"),
            ("from_bytes", "Point<Secp256r1>"),
            ("add", "Scalar<Secp256r1>"),
            ("mul", "Scalar<Secp256r1>"),
            ("inv", "Scalar<Secp256r1>"),
            ("mul", "Base<Secp256r1>"),
            ("inv", "Base<Secp256r1>"),
        ],
    },
    Group {
        test: "curve25519_constraints",
        k: 14,
        rows: &[
            ("input", "Point<Curve25519>"),
            ("add", "Point<Curve25519>"),
            ("neg", "Point<Curve25519>"),
            ("cond_select", "Point<Curve25519>"),
            ("into_coordinates", "Point<Curve25519>"),
            ("from_coordinates", "Base<Curve25519>"),
            ("to_bytes", "Point<Curve25519>"),
            ("from_bytes", "Point<Curve25519>"),
            ("add", "Scalar<Curve25519>"),
            ("mul", "Scalar<Curve25519>"),
            ("inv", "Scalar<Curve25519>"),
            ("mul", "Base<Curve25519>"),
            ("inv", "Base<Curve25519>"),
        ],
    },
    Group {
        test: "secp256k1_multiplication_constraints",
        k: 14,
        rows: &[("ec_mul", "Point<Secp256k1>")],
    },
    Group {
        test: "persistent_hash_constraints",
        k: 13,
        rows: &[("persistent_hash", "field atom")],
    },
    Group {
        test: "keccak256_constraints",
        k: 14,
        rows: &[("keccak256", "field atom")],
    },
    Group {
        test: "sha512_constraints",
        k: 14,
        rows: &[("sha512", "field atom")],
    },
];

macro_rules! group_tests {
    ($($name:ident: $index:literal),* $(,)?) => {
        $(#[test]
        #[ignore = "requires the pinned K14 parameters in NOCTIUM_NATIVE_K14_SRS"]
        fn $name() {
            assert_eq!(GROUPS[$index].test, stringify!($name));
            constraints_refuse_alterations(&GROUPS[$index]);
        })*
    };
}

group_tests! {
    native_constraints: 0,
    output_constraints: 1,
    byte_constraints: 2,
    jubjub_scalar_constraints: 3,
    secp256k1_constraints: 4,
    secp256r1_constraints: 5,
    curve25519_constraints: 6,
    secp256k1_multiplication_constraints: 7,
    persistent_hash_constraints: 8,
    keccak256_constraints: 9,
    sha512_constraints: 10,
}

#[test]
#[ignore = "requires the pinned K14 parameters in NOCTIUM_NATIVE_K14_SRS"]
fn reduced_parameters_equal_the_official_k9_file() {
    let (parameters, _) = Parameters::read();
    let reduced = block_on(parameters.get_params(9)).unwrap();
    let mut bytes = vec![];
    reduced
        .0
        .write(&mut bytes, midnight_proofs::utils::SerdeFormat::RawBytes)
        .unwrap();
    assert_eq!(hex::encode(Sha256::digest(&bytes)), K9_SRS_SHA256);
}

/// Every operation has a proved row, and the matrix names the proving test of each.
#[test]
fn proved_rows_match_the_matrix() {
    let matrix: Json = serde_json::from_str(MATRIX).unwrap();
    let mut operations = BTreeSet::from(["input"]);
    let mut recorded = BTreeSet::new();
    for entry in matrix["entries"].as_array().unwrap() {
        let op = entry["jsonOpcode"].as_str().unwrap_or("input");
        if offered(entry) {
            operations.insert(op);
        }
        for row in entry["overloads"].as_array().unwrap() {
            if let Some(proof) = row["proof"].as_str() {
                recorded.insert((op, row["signature"].as_str().unwrap(), proof));
            }
        }
    }
    let proved: BTreeSet<_> = GROUPS
        .iter()
        .flat_map(|group| group.rows.iter().map(|(op, ty)| (*op, *ty, group.test)))
        .collect();
    assert_eq!(proved, recorded);
    let covered: BTreeSet<_> = proved.iter().map(|(op, _, _)| *op).collect();
    assert_eq!(covered, operations);
}

struct Looser {
    honest: Case,
    supplied: Case,
    executor: &'static str,
    closing: Json,
}

fn native(values: &[u64]) -> Vec<Fr> {
    values.iter().copied().map(Fr::from).collect()
}

fn natives(values: &[u64], body: Vec<Json>) -> Case {
    Case {
        inputs: values
            .iter()
            .map(|value| (NATIVE.into(), native(&[*value])))
            .collect(),
        body,
        ..Case::default()
    }
}

fn skipped_input(op: &str) -> Looser {
    let body = vec![
        json!({"op": op, "guard": "%i0", "type": NATIVE, "output": "%x"}),
        json!({"op": "impact", "guard": "0x01", "inputs": ["%x"]}),
    ];
    let honest = replaced(natives(&[0], body), |case| {
        case.public_inputs = native(&[0])
    });
    let supplied = replaced(honest.clone(), |case| {
        case.public_inputs = native(&[7]);
        match op {
            "private_input" => case.private = native(&[7]),
            _ => case.public_outputs = native(&[7]),
        }
    });
    Looser {
        honest,
        supplied,
        executor: "Public transcript input mismatch for input 0",
        closing: json!({"op": "constrain_eq", "a": "%x", "b": "0x00"}),
    }
}

fn asserted_two() -> Looser {
    let body = vec![json!({"op": "assert", "cond": "%i0"})];
    Looser {
        honest: natives(&[1], body.clone()),
        supplied: natives(&[2], body),
        executor: "Expected boolean, found",
        closing: json!({"op": "constrain_to_boolean", "val": "%i0"}),
    }
}

fn compared(bits: u32, left: u64) -> Looser {
    let body = vec![
        json!({"op": "less_than", "a": "%i0", "b": "%i1", "bits": bits, "output": "%less"}),
        json!({"op": "constrain_eq", "a": "%less", "b": "0x01"}),
    ];
    Looser {
        honest: natives(&[0, 1], body.clone()),
        supplied: natives(&[left, left + 1], body),
        executor: "-bit",
        closing: json!({"op": "constrain_bits", "val": "%i0", "bits": bits}),
    }
}

fn proves(honest: &Case, supplied: &Case) -> bool {
    let k = load(&honest.relation()).k();
    let (keys, proof, statement) = Keys::generate(honest, k);
    assert!(keys.verifies(&proof, &statement));
    let claimed = [native(&[42]), supplied.public_inputs.clone()].concat();
    keys.accepts(witness(supplied, honest), &claimed)
}

fn looser_than_the_executor(name: &str, case: &Looser) {
    let relation = load(&case.honest.relation());
    let refused = case
        .supplied
        .preimage()
        .check(relation.as_ir())
        .unwrap_err();
    let refused = format!("{refused:#}");
    assert!(refused.contains(case.executor), "{name}: {refused}");
    assert!(proves(&case.honest, &case.supplied), "{name}: no proof");
    let closed = |case: &Case, closing: &Json| {
        replaced(case.clone(), |case| case.body.push(closing.clone()))
    };
    assert!(
        !proves(
            &closed(&case.honest, &case.closing),
            &closed(&case.supplied, &case.closing)
        ),
        "{name}: the added constraint does not refuse the value"
    );
}

#[test]
#[ignore = "requires the pinned K14 parameters in NOCTIUM_NATIVE_K14_SRS"]
fn a_proof_accepts_values_that_the_executor_refuses() {
    for (name, case) in [
        ("skipped private input", skipped_input("private_input")),
        ("skipped public input", skipped_input("public_input")),
        ("assertion of two", asserted_two()),
        ("three-bit comparison", compared(3, 8)),
        ("one-bit comparison", compared(1, 2)),
        ("odd comparison", compared(5, 32)),
    ] {
        looser_than_the_executor(name, &case);
    }
    let case = asserted_two();
    let zero = replaced(case.supplied, |case| case.inputs[0].1 = native(&[0]));
    assert!(!proves(&case.honest, &zero), "assertion of zero");
}

fn ordered(bits: u32, left: u64, right: u64) -> Case {
    let less = if left < right { "0x01" } else { "0x00" };
    natives(
        &[left, right],
        vec![
            json!({"op": "less_than", "a": "%i0", "b": "%i1", "bits": bits, "output": "%less"}),
            json!({"op": "constrain_eq", "a": "%less", "b": less}),
        ],
    )
}

const COMPARISON_BOUNDS: [(u32, u32); 5] = [(1, 4), (3, 4), (4, 4), (5, 6), (8, 8)];

#[test]
#[ignore = "requires the pinned K14 parameters in NOCTIUM_NATIVE_K14_SRS"]
fn the_prover_of_a_comparison_stops_at_the_circuit_bound() {
    for (bits, bound) in COMPARISON_BOUNDS {
        let limit = 1u64 << bound;
        let attempt = |left: u64, right: u64| {
            let honest = ordered(bits, u64::from(left > right), u64::from(left < right));
            let supplied = ordered(bits, left, right);
            catch_unwind(AssertUnwindSafe(|| proves(&honest, &supplied)))
        };
        for (left, right) in [(limit - 1, 0), (0, limit - 1)] {
            assert!(
                attempt(left, right).unwrap(),
                "{bits} bits: {left} and {right}"
            );
        }
        for (left, right) in [(limit, 0), (0, limit)] {
            let stopped = attempt(left, right).unwrap_err();
            let stopped = stopped.downcast_ref::<String>().unwrap();
            let expected = format!("to an AssignedBounded less than 2^{bound}!");
            assert!(stopped.ends_with(&expected), "{bits} bits: {stopped}");
        }
    }
}

#[derive(Clone)]
struct ComparisonOperandBound(u32);

impl Relation for ComparisonOperandBound {
    type Instance = Fq;
    type Witness = ();
    type Error = plonk::Error;

    fn format_instance(value: &Fq) -> Result<Vec<Fq>, plonk::Error> {
        Ok(vec![*value])
    }

    fn circuit(
        &self,
        library: &ZkStdLib,
        layouter: &mut impl Layouter<Fq>,
        value: Value<Fq>,
        _: Value<()>,
    ) -> Result<(), plonk::Error> {
        let value: AssignedNative<Fq> = library.assign(layouter, value)?;
        library.constrain_as_public_input(layouter, &value)?;
        library.assert_lower_than_fixed(layouter, &value, &(BigUint::from(1u32) << self.0))
    }

    fn write_relation<W: io::Write>(&self, output: &mut W) -> io::Result<()> {
        output.write_all(&self.0.to_le_bytes())
    }

    fn read_relation<R: io::Read>(input: &mut R) -> io::Result<Self> {
        let mut bits = [0; 4];
        input.read_exact(&mut bits)?;
        Ok(Self(u32::from_le_bytes(bits)))
    }
}

#[test]
#[ignore = "requires the pinned K14 parameters in NOCTIUM_NATIVE_K14_SRS"]
fn the_constraint_on_a_comparison_operand_refuses_the_bound() {
    let (parameters, _) = Parameters::read();
    for bound in COMPARISON_BOUNDS
        .map(|(_, bound)| bound)
        .into_iter()
        .collect::<BTreeSet<_>>()
    {
        let relation = ComparisonOperandBound(bound);
        let k = u8::try_from(optimal_k(&relation)).unwrap();
        let parameters = block_on(parameters.get_params(k)).unwrap();
        let verifier = setup_vk::<_, KZG>(parameters.as_ref(), &relation);
        let prover = setup_pk(&relation, &verifier);
        let limit = 1u64 << bound;
        for (value, accepted) in [
            (0, true),
            (limit - 1, true),
            (limit, false),
            (limit + 1, false),
        ] {
            let value = Fr::from(value).0;
            let attempt = catch_unwind(AssertUnwindSafe(|| {
                midnight_zk_stdlib::prove::<_, TranscriptHash, KZG>(
                    parameters.as_ref(),
                    &prover,
                    &relation,
                    &value,
                    (),
                    OsRng,
                )
            }));
            let proof = match attempt {
                Ok(proof) => proof,
                Err(stopped) => {
                    let stopped = stopped.downcast_ref::<String>().unwrap();
                    assert!(stopped.ends_with("not found in lookup table"), "{stopped}");
                    assert!(!accepted, "{bound} bits: {value:?}");
                    continue;
                }
            };
            match proof {
                Ok(proof) => {
                    assert!(accepted, "{bound} bits: {value:?}");
                    midnight_zk_stdlib::verify::<ComparisonOperandBound, TranscriptHash, KZG>(
                        &parameters.as_ref().verifier_params(),
                        &verifier,
                        &value,
                        None,
                        &proof,
                    )
                    .unwrap();
                }
                Err(plonk::Error::ConstraintSystemFailure) => {
                    assert!(!accepted, "{bound} bits: {value:?}");
                }
                Err(error) => panic!("the proof failed for another reason: {error:?}"),
            }
        }
    }
}
