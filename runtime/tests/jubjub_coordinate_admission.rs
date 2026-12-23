#![cfg(feature = "zkir-321")]

//! Compare Jubjub coordinate admission at each native boundary with the Lean
//! predicate `Noctium.Jubjub.pointValid`, on ZKIR revision 7a51b33.

use base_crypto::fab::AlignedValue;
use noctium_runtime::{
    Db, Environment, Execution, Expr, Plan, canonical_field,
    constructor::construct_state,
    evaluate, field_decimal, field_value, prepare,
    zkir::{IrSource, ir_instructions::from_bytes::from_bytes_offcircuit, ir_types::IrType},
};
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::{Value as Json, json};
use serialize::Deserializable;
use std::collections::BTreeMap;
use storage::arena::Sp;
use transient_crypto::{
    curve::{EmbeddedGroupAffine, Fr},
    proofs::{KeyLocation, ProofPreimage},
};

type Pair = [Fr; 2];

const OFFICIAL_K6_SRS_SHA256: &str =
    "cf2ad6be7d0fedf5bec2aaa35f6be4aca33053d74268fdf5aa54fcb2891ea6df";

/// What `from_coordinates` stores when `check` runs it outside the circuit.
#[derive(Clone, Copy)]
enum OffCircuit {
    /// The point has the supplied coordinates.
    Exact,
    /// The pair is accepted, but the stored point has these coordinates.
    Replaced(Pair),
    Rejected,
}
use OffCircuit::{Exact, Rejected, Replaced};

struct Case {
    label: &'static str,
    pair: Pair,
    off_circuit: OffCircuit,
}

fn pair(x: &str, y: &str) -> Pair {
    [x, y].map(|text| canonical_field(text).unwrap())
}

fn generator() -> Pair {
    pair(
        "28336281903124990867587793011069573392383982287722241916350956173377953689573",
        "39385640392217313770878525135509063452020585410343666726093009378539878503883",
    )
}

/// `Noctium.Jubjub.pointValid` returns true exactly for the `Exact` rows.
/// The small-order points were computed separately from the curve equation.
fn cases() -> Vec<Case> {
    let [zero, one, two] = [0u64, 1, 2].map(Fr::from);
    let [x, y] = generator();
    let negated = [zero - x, y];
    let order_eight = pair(
        "51487464086487745867707624970564403863932192230710361188278096157071779040579",
        "33175629719884006543435607313513638533300198751199617432860030069151083304669",
    );
    let order_four = pair(
        "52435875175126190475982595682112313518914282969839895044333406231173219221505",
        "0",
    );
    let case = |label, pair, off_circuit| Case {
        label,
        pair,
        off_circuit,
    };
    vec![
        case("generator", [x, y], Exact),
        case("negated generator", negated, Exact),
        case("identity", [zero, one], Exact),
        // Only the low bit of x reaches the decompression step. Subgroup
        // membership is then checked for the recovered point.
        case("changed x, same parity", [x + two, y], Replaced([x, y])),
        case("changed x, other parity", [x + one, y], Replaced(negated)),
        case(
            "changed identity x, even",
            [two, one],
            Replaced([zero, one]),
        ),
        case("changed identity x, odd", [one, one], Rejected),
        case("origin", [zero, zero], Rejected),
        case("y without a curve point", [zero, two], Rejected),
        case("changed y", [x, y + one], Rejected),
        case("order two", [zero, zero - one], Rejected),
        case("order four", order_four, Rejected),
        case("order eight", order_eight, Rejected),
        case("generator plus order two", [zero - x, zero - y], Rejected),
    ]
}

fn relation(input_type: &str) -> IrSource {
    let mut instructions = if input_type == "Point<Jubjub>" {
        vec![json!({"op":"public_input", "guard":null, "type":input_type, "output":"%p"})]
    } else {
        vec![
            json!({"op":"public_input", "guard":null, "type":input_type, "output":"%x"}),
            json!({"op":"public_input", "guard":null, "type":input_type, "output":"%y"}),
            json!({"op":"impact", "guard":"0x01", "inputs":["%x", "%y"]}),
            json!({"op":"from_coordinates", "inputs":["%x", "%y"], "output":"%p"}),
        ]
    };
    instructions.extend([
        json!({"op":"into_coordinates", "point":"%p", "outputs":["%px", "%py"]}),
        json!({"op":"impact", "guard":"0x01", "inputs":["%px", "%py"]}),
        // The hash raises the relation to degree six, the smallest pinned SRS.
        json!({"op":"transient_hash", "inputs":["%px", "%py"], "output":"%hash"}),
        json!({"op":"output", "vals":[]}),
    ]);
    load(instructions)
}

fn load(instructions: Vec<Json>) -> IrSource {
    let source = json!({
        "version": {"major": 3, "minor": 2}, "inputs": [], "outputs": [],
        "do_communications_commitment": false, "instructions": instructions,
    });
    IrSource::load(source.to_string().as_bytes()).unwrap()
}

fn preimage(outputs: Pair, statement: &[Pair]) -> ProofPreimage {
    ProofPreimage {
        inputs: vec![],
        private_transcript: vec![],
        public_transcript_inputs: statement.concat(),
        public_transcript_outputs: outputs.to_vec(),
        binding_input: Fr::from(0u64),
        communications_commitment: None,
        key_location: KeyLocation("jubjub-coordinate-admission".into()),
    }
}

#[test]
fn off_circuit_construction_uses_y_and_the_parity_of_x() {
    let read = |name| {
        json!({
            "op":"public_input", "guard":null, "type":"Scalar<BLS12-381>", "output":name
        })
    };
    // Without comparisons, only point construction can reject a pair.
    let admission = load(vec![
        read("%x"),
        read("%y"),
        json!({"op":"from_coordinates", "inputs":["%x", "%y"], "output":"%p"}),
        json!({"op":"output", "vals":[]}),
    ]);
    let ir = relation("Scalar<BLS12-381>");
    for Case {
        label,
        pair,
        off_circuit,
    } in cases()
    {
        let admitted = preimage(pair, &[]).check(&admission).is_ok();
        assert_eq!(admitted, !matches!(off_circuit, Rejected), "{label}");
        let accepts = |stored| preimage(pair, &[pair, stored]).check(&ir).is_ok();
        match off_circuit {
            Exact => assert!(accepts(pair), "{label}"),
            Replaced(stored) => {
                assert_ne!(stored, pair, "{label}");
                assert!(accepts(stored), "{label}: canonical point");
                assert!(!accepts(pair), "{label}: supplied pair");
            }
            Rejected => {}
        }
    }
}

#[test]
fn typed_inputs_and_noctium_construction_admit_only_exact_points() {
    let ir = relation("Point<Jubjub>");
    for Case {
        label,
        pair,
        off_circuit,
    } in cases()
    {
        let exact = matches!(off_circuit, Exact);
        let stored = if let Replaced(stored) = off_circuit {
            stored
        } else {
            pair
        };
        for statement in [pair, stored] {
            assert_eq!(
                preimage(pair, &[statement]).check(&ir).is_ok(),
                exact,
                "{label}: typed"
            );
        }
        let [x, y] = pair.map(|field| {
            Box::new(Expr::Constant {
                value: field_decimal(field),
            })
        });
        let built = evaluate(&Expr::JubjubFromCoordinates { x, y }, &Environment::new());
        assert_eq!(built.is_ok(), exact, "{label}: Noctium host");
    }
}

fn storage_inputs() -> BTreeMap<String, Json> {
    let [x, y] = generator().map(field_decimal);
    BTreeMap::from([
        ("owner".into(), json!("7")),
        (
            "domain".into(),
            json!({"kind":"bytes", "values":vec![0xa1; 32]}),
        ),
        ("scalar".into(), json!({"kind":"jubjubScalar", "value":"3"})),
        ("point".into(), json!({"kind":"jubjubPoint", "x":x, "y":y})),
    ])
}

fn storage_plan() -> Plan {
    serde_json::from_str(include_str!(
        "fixtures/jubjub-storage/321/JubjubStorage.update.impact.json"
    ))
    .unwrap()
}

fn prepare_storage(state: &ChargedState<Db>) -> anyhow::Result<Execution> {
    prepare(
        &storage_plan(),
        &storage_inputs(),
        state,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
}

/// Remove the comparisons between constructed coordinates and their inputs.
/// Every Jubjub construction must have one comparison for each coordinate.
fn without_coordinate_comparisons(source: &[u8]) -> (IrSource, usize) {
    let mut source: Json = serde_json::from_slice(source).unwrap();
    let rows = source["instructions"].as_array().unwrap().clone();
    let mut compared = Vec::new();
    for built in rows.iter().filter(|row| row["op"] == "from_coordinates") {
        let read = rows
            .iter()
            .find(|row| row["op"] == "into_coordinates" && row["point"] == built["output"])
            .expect("coordinates are read back");
        for index in 0..2 {
            let row = json!({
                "op":"constrain_eq", "a":built["inputs"][index], "b":read["outputs"][index]
            });
            assert!(rows.contains(&row), "missing comparison {row}");
            compared.push(row);
        }
    }
    source["instructions"] = rows
        .into_iter()
        .filter(|row| !compared.contains(row))
        .collect::<Vec<_>>()
        .into();
    (
        IrSource::load(source.to_string().as_bytes()).unwrap(),
        compared.len(),
    )
}

/// Noctium's compiler reads each constructed point back and compares it with
/// the supplied pair, so its circuits reject the changed pairs in `check`.
#[test]
fn compiled_contracts_compare_constructed_points_with_their_inputs() {
    const CIRCUIT: &[u8] = include_bytes!("fixtures/jubjub-storage/321/JubjubStorage.update.zkir");
    let initial = construct_state(&storage_plan(), &BTreeMap::new()).unwrap();
    let execution = prepare_storage(&initial).unwrap();
    let compiled = IrSource::load(CIRCUIT).unwrap();
    let (weakened, removed) = without_coordinate_comparisons(CIRCUIT);
    assert!(removed > 0);
    let supplied = &execution.preimage.public_transcript_outputs;
    let index = supplied
        .windows(2)
        .position(|fields| fields == generator())
        .unwrap();
    assert!(execution.preimage.check(&compiled).is_ok());
    let mut changed = execution.preimage.clone();
    changed.public_transcript_outputs[index] = generator()[0] + Fr::from(2u64);
    assert!(changed.check(&compiled).is_err());
    assert!(
        changed.check(&weakened).is_ok(),
        "the comparison is what rejects the pair"
    );

    let directory = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/confidential-token/321"
    );
    let mut comparisons = 0;
    for entry in std::fs::read_dir(directory).unwrap() {
        let path = entry.unwrap().path();
        if path
            .extension()
            .is_some_and(|extension| extension == "zkir")
        {
            comparisons += without_coordinate_comparisons(&std::fs::read(path).unwrap()).1;
        }
    }
    assert!(comparisons > 0);
}

/// The upstream ledger value decoder shares the coordinate lookup above. It
/// returns a different point instead of an error when x was changed. The
/// tests above cover pairs that the lookup rejects.
#[test]
fn upstream_value_decoding_replaces_a_changed_x() {
    for Case {
        label,
        pair,
        off_circuit,
    } in cases()
    {
        let expected = match off_circuit {
            Exact => pair,
            Replaced(stored) => stored,
            Rejected => continue,
        };
        let encoded = AlignedValue::concat(pair.map(field_value).iter());
        let point = EmbeddedGroupAffine::try_from(&*encoded.value).unwrap();
        assert_eq!(
            [point.x().unwrap(), point.y().unwrap()],
            expected,
            "{label}"
        );
    }
}

#[test]
fn noctium_rejects_a_stored_point_with_changed_coordinates() {
    let plan = storage_plan();
    let initial = construct_state(&plan, &BTreeMap::new()).unwrap();
    let slot = plan
        .state
        .iter()
        .position(|field| field.name == "pointCell")
        .unwrap();
    for Case {
        label,
        pair,
        off_circuit,
    } in cases()
    {
        let StateValue::Array(array) = initial.get_ref() else {
            panic!("state array")
        };
        let encoded = AlignedValue::concat(pair.map(field_value).iter());
        let cell = StateValue::Cell(Sp::new(encoded));
        let state = ChargedState::new(StateValue::Array(array.insert(slot, cell).unwrap()));
        let result = prepare_storage(&state);
        match off_circuit {
            Exact => {
                let returned: Json = result.unwrap().returns_json()["oldPointCell"].clone();
                let [x, y] = pair.map(field_decimal);
                assert_eq!(
                    returned,
                    json!({"kind":"jubjubPoint", "x":x, "y":y}),
                    "{label}"
                );
            }
            Replaced(_) | Rejected => {
                let error = result.err().expect(label);
                assert!(
                    error.root_cause().to_string().contains("Jubjub"),
                    "{label}: {error:#}"
                );
            }
        }
    }
}

#[test]
fn compressed_points_reject_noncanonical_encodings() {
    let encoded = |field: Fr| <[u8; 32]>::try_from(field.as_le_bytes()).unwrap();
    let identity = encoded(Fr::from(1u64));
    let mut signed_identity = identity;
    signed_identity[31] |= 0x80;
    // Adding the modulus to one keeps the encoding below 255 bits.
    let mut unreduced_identity = encoded(Fr::from(0u64) - Fr::from(1u64));
    unreduced_identity[0] += 2;
    assert!(Fr::from_le_bytes(&unreduced_identity).is_none());
    let order_two = encoded(Fr::from(0u64) - Fr::from(1u64));
    for (label, bytes, valid) in [
        ("identity", identity, true),
        ("identity with a sign bit", signed_identity, false),
        ("unreduced y", unreduced_identity, false),
        ("order two", order_two, false),
        ("order four", [0; 32], false),
    ] {
        let host = EmbeddedGroupAffine::deserialize(&mut &bytes[..], 0);
        assert_eq!(host.is_ok(), valid, "{label}: ledger bytes");
        let instruction = from_bytes_offcircuit(&IrType::JubjubPoint, &bytes);
        assert_eq!(instruction.is_ok(), valid, "{label}: from_bytes");
    }
}

/// `check` accepts the changed pairs above, so a real proof must decide them.
#[test]
#[ignore = "requires the official k6 SRS in NOCTIUM_JUBJUB_CONSTRUCTION_PROOF_PARAMETERS"]
fn verified_proofs_require_exact_coordinates() -> anyhow::Result<()> {
    use futures::executor::block_on;
    use noctium_runtime::proof::TrustedParameters;
    use rand::rngs::OsRng;
    use transient_crypto::proofs::{ParamsVerifier, Zkir};

    let ir = relation("Scalar<BLS12-381>");
    assert_eq!(ir.k(), 6);
    let path = std::env::var("NOCTIUM_JUBJUB_CONSTRUCTION_PROOF_PARAMETERS")?;
    let bytes = std::fs::read(path)?;
    let parameters = TrustedParameters::from_bytes(&bytes, 6, OFFICIAL_K6_SRS_SHA256)?;
    let verifier_parameters = ParamsVerifier::read(bytes.as_slice())?;
    let (prover_key, verifier_key) = block_on(ir.keygen(&parameters))?;
    for Case {
        label,
        pair,
        off_circuit,
    } in cases()
    {
        let (stored, valid) = match off_circuit {
            Exact => (pair, true),
            Replaced(stored) => (stored, false),
            Rejected => (pair, false),
        };
        let candidate = preimage(pair, &[pair, stored]);
        let proved = block_on(ir.prove(OsRng, &parameters, prover_key.clone(), &candidate));
        let outcome = match (off_circuit, proved) {
            (Rejected, Err(_)) => "no proof",
            (Exact | Replaced(_), Ok((proof, statement, _))) => {
                let verified = verifier_key
                    .verify(&verifier_parameters, &proof, statement.iter().copied())
                    .is_ok();
                assert_eq!(verified, valid, "{label}");
                if verified {
                    "verified"
                } else {
                    "proof rejected"
                }
            }
            (_, Ok(_)) => panic!("{label}: built a proof"),
            (_, Err(error)) => panic!("{label}: {error}"),
        };
        println!("{label}: {outcome}");
    }
    Ok(())
}
