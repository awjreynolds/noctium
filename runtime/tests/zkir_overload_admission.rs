//! Runs every ZKIR operation on every value type through the pinned executor and circuit
//! synthesis. The admitted set must equal the overload rows of the ZKIR feature matrix that
//! Noctium offers.

mod zkir_cases;

use serde_json::{Value as Json, json};
use std::{
    collections::BTreeSet,
    panic::{AssertUnwindSafe, catch_unwind},
};
use transient_crypto::{curve::Fr, proofs::Zkir};
use zkir_cases::{Case, NATIVE, TYPES, hex_field, load, offered, overloads};

const MATRIX: &str = include_str!("../../docs/compatibility/zkir-feature-matrix.json");

fn synthesizes(case: &Case) -> bool {
    let relation = load(&case.relation());
    catch_unwind(AssertUnwindSafe(|| relation.k())).is_ok()
}

fn recorded(op: &str) -> BTreeSet<String> {
    let matrix: Json = serde_json::from_str(MATRIX).unwrap();
    let rows = matrix["entries"].as_array().unwrap().iter();
    rows.filter(|row| row["jsonOpcode"] == op || (op == "input" && row["kind"] == "value-type"))
        .flat_map(|row| row["overloads"].as_array().unwrap())
        .filter(|row| row["status"] != "later")
        .map(|row| row["signature"].as_str().unwrap().to_owned())
        .collect()
}

fn admitted_overloads_match_the_matrix(operations: &[&str]) {
    for op in operations {
        let mut admitted = BTreeSet::new();
        for (signature, case, rejected) in TYPES.iter().flat_map(|ty| overloads(op, ty)) {
            if !case.executes() || !synthesizes(&case) {
                continue;
            }
            for (index, wrong) in rejected.iter().enumerate() {
                assert!(
                    !wrong.executes(),
                    "{op} {signature} accepted wrong case {index}"
                );
            }
            admitted.insert(signature);
        }
        assert_eq!(admitted, recorded(op), "{op} overload rows");
    }
}

const GROUPS: [&[&str]; 8] = [
    &["add", "mul", "not", "and", "or", "xor"],
    &["neg", "inv"],
    &["copy", "encode", "cond_select", "test_eq", "less_than"],
    &[
        "ec_mul",
        "ec_mul_generator",
        "into_coordinates",
        "from_coordinates",
        "hash_to_curve",
    ],
    &[
        "to_bytes",
        "from_bytes",
        "into_bytes32",
        "from_bytes32",
        "reverse",
        "reverse_bytes",
        "slice",
        "nth",
        "concat",
    ],
    &[
        "bytes_into_natives",
        "bytes_from_natives",
        "bytes32_into_low_high",
        "bytes32_from_low_high",
        "jubjub_scalar_from_native",
        "transient_hash",
        "div_mod_power_of_two",
        "reconstitute_field",
        "assert",
        "constrain_bits",
        "constrain_to_boolean",
        "constrain_eq",
        "persistent_hash",
        "keccak256",
        "sha512",
    ],
    &["input", "output", "load_constant", "impact"],
    &["public_input", "private_input"],
];

macro_rules! group_tests {
    ($($name:ident: $index:literal),* $(,)?) => {
        $(#[test]
        fn $name() {
            admitted_overloads_match_the_matrix(GROUPS[$index]);
        })*
    };
}

group_tests! {
    arithmetic_overloads: 0,
    inverse_overloads: 1,
    comparison_overloads: 2,
    curve_overloads: 3,
    byte_overloads: 4,
    native_overloads: 5,
    boundary_overloads: 6,
    transcript_overloads: 7,
}

/// Splits 6 * 2^8 + 5 with private parts and compares the parts with the deprecated operations.
fn split(quotient: u64, remainder: u64) -> Case {
    let mut case = Case::new(
        &[(NATIVE, 6 * 256 + 5)],
        vec![
            json!({"op":"private_input","guard":null,"type":NATIVE,"output":"%q"}),
            json!({"op":"private_input","guard":null,"type":NATIVE,"output":"%r"}),
            json!({"op":"constrain_bits","val":"%q","bits":246}),
            json!({"op":"constrain_bits","val":"%r","bits":8}),
            json!({"op":"mul","a":"%q","b":hex_field(Fr::from(256u64)),"output":"%scaled"}),
            json!({"op":"add","a":"%scaled","b":"%r","output":"%whole"}),
            json!({"op":"constrain_eq","a":"%whole","b":"%i0"}),
            json!({"op":"div_mod_power_of_two","val":"%i0","bits":8,"outputs":["%high","%low"]}),
            json!({"op":"constrain_eq","a":"%q","b":"%high"}),
            json!({"op":"constrain_eq","a":"%r","b":"%low"}),
            json!({"op":"reconstitute_field","divisor":"%q","modulus":"%r","bits":8,"output":"%joined"}),
            json!({"op":"constrain_eq","a":"%whole","b":"%joined"}),
        ],
    );
    case.private = vec![Fr::from(quotient), Fr::from(remainder)];
    case
}

#[test]
fn bit_splits_agree_with_current_operations() {
    let accepted = split(6, 5);
    assert!(accepted.executes() && synthesizes(&accepted));
    let current = |mut case: Case| {
        case.body.truncate(7);
        case.executes()
    };
    assert!(current(split(6, 5)));
    assert!(!current(split(5, 5 + 256)), "oversized remainder");
    assert!(!current(split(6, 4)), "changed remainder");
    assert!(!split(5, 5 + 256).executes());
}

#[test]
fn hash_alignments_without_a_circuit_are_refused() {
    let segments = [
        (json!({"tag":"atom","value":{"tag":"field"}}), true),
        (json!({"tag":"atom","value":{"tag":"compress"}}), false),
        (json!({"tag":"option","value":[]}), false),
    ];
    for op in ["persistent_hash", "keccak256", "sha512"] {
        for (segment, admitted) in &segments {
            let hash = json!({"op":op,"alignment":[segment],"inputs":["%i0"],"output":"%r"});
            let case = Case::new(&[(NATIVE, 3)], vec![hash]);
            assert_eq!(synthesizes(&case), *admitted, "{op} {segment}");
        }
    }
}

#[test]
fn every_matrix_instruction_belongs_to_a_group() {
    let matrix: Json = serde_json::from_str(MATRIX).unwrap();
    let mut expected: Vec<_> = matrix["entries"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|row| offered(row))
        .filter_map(|row| row["jsonOpcode"].as_str())
        .chain(["input"])
        .collect();
    let mut grouped = GROUPS.concat();
    expected.sort_unstable();
    grouped.sort_unstable();
    assert_eq!(grouped, expected);
}
