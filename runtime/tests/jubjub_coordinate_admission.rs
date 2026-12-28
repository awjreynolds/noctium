//! Compare Jubjub coordinate admission at each native boundary with the Lean
//! predicate `Noctium.Jubjub.pointValid`, on ZKIR 4.0.0-rc.2.

#[path = "common/exact.rs"]
pub mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use noctium_runtime::{
    CheckedCircuit, Db, Environment, Execution, Expr, Plan, canonical_field,
    constructor::construct_state,
    evaluate, field_decimal, field_value, prepare,
    zkir::{ir_instructions::from_bytes::from_bytes_offcircuit, ir_types::IrType},
};
use onchain_runtime::state::{ChargedState, StateValue};
use refusal::refused;
use serde_json::{Value as Json, json};
use serialize::Deserializable;
use std::collections::BTreeMap;
use storage::arena::Sp;
use transient_crypto::{
    curve::{EmbeddedGroupAffine, Fr},
    proofs::{KeyLocation, ProofPreimage},
};

type Pair = [Fr; 2];

const K9_SRS_SHA256: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";

struct Case {
    label: &'static str,
    pair: Pair,
    exact: bool,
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

/// `Noctium.Jubjub.pointValid` returns true exactly for the first three rows. The next three keep y
/// and change only x. ZKIR 3 replaced such a pair by the point with that y; ZKIR 4 refuses it.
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
    let valid = [
        ("generator", [x, y]),
        ("negated generator", negated),
        ("identity", [zero, one]),
    ];
    let refused = [
        ("changed x, same parity", [x + two, y]),
        ("changed x, other parity", [x + one, y]),
        ("changed identity x, even", [two, one]),
        ("changed identity x, odd", [one, one]),
        ("origin", [zero, zero]),
        ("y without a curve point", [zero, two]),
        ("changed y", [x, y + one]),
        ("order two", [zero, zero - one]),
        ("order four", order_four),
        ("order eight", order_eight),
        ("generator plus order two", [zero - x, zero - y]),
    ];
    let case = |exact| move |(label, pair)| Case { label, pair, exact };
    valid
        .map(case(true))
        .into_iter()
        .chain(refused.map(case(false)))
        .collect()
}

fn relation(input_type: &str) -> CheckedCircuit {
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
        json!({"op":"transient_hash", "inputs":["%px", "%py"], "output":"%hash"}),
        json!({"op":"output", "vals":[]}),
    ]);
    load(instructions)
}

fn load(instructions: Vec<Json>) -> CheckedCircuit {
    let source = json!({
        "version": {"major":4,"minor":0}, "inputs": [], "outputs": [],
        "do_communications_commitment": false, "instructions": instructions,
    });
    noctium_runtime::load_circuit(source.to_string().as_bytes()).unwrap()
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
        inner_proofs: vec![],
    }
}

#[test]
fn off_circuit_construction_refuses_changed_coordinates() {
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
    for Case { label, pair, exact } in cases() {
        let admitted = preimage(pair, &[]).check(admission.as_ir());
        let accepted = preimage(pair, &[pair, pair]).check(ir.as_ir());
        if exact {
            admitted.unwrap();
            accepted.unwrap();
        } else {
            refusal::refused_in(label, admitted, "Cannot build a Jubjub point from");
            refusal::refused_in(label, accepted, "Cannot build a Jubjub point from");
        }
    }
}

#[test]
fn typed_inputs_and_noctium_construction_admit_only_exact_points() {
    let ir = relation("Point<Jubjub>");
    for Case { label, pair, exact } in cases() {
        let typed = preimage(pair, &[pair]).check(ir.as_ir());
        let [x, y] = pair.map(|field| {
            Box::new(Expr::Constant {
                value: field_decimal(field),
            })
        });
        let built = evaluate(&Expr::JubjubFromCoordinates { x, y }, &Environment::new());
        if exact {
            typed.unwrap();
            built.unwrap();
        } else {
            refusal::refused_in(label, typed, "] as JubjubPoint");
            let reason = match label {
                "changed x, same parity"
                | "changed x, other parity"
                | "changed identity x, even" => "Jubjub coordinates do not round trip",
                _ => "invalid Jubjub point",
            };
            refusal::refused_in(label, built, reason);
        }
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
fn without_coordinate_comparisons(source: &[u8]) -> (CheckedCircuit, usize) {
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
        noctium_runtime::load_circuit(source.to_string().as_bytes()).unwrap(),
        compared.len(),
    )
}

/// Noctium's compiler reads each constructed point back and compares it with the supplied pair.
/// ZKIR 4 refuses a changed pair without these comparisons too.
#[test]
fn compiled_contracts_compare_constructed_points_with_their_inputs() {
    const CIRCUIT: &[u8] = include_bytes!("fixtures/jubjub-storage/321/JubjubStorage.update.zkir");
    let initial = construct_state(&storage_plan(), &BTreeMap::new()).unwrap();
    let execution = prepare_storage(&initial).unwrap();
    let compiled = noctium_runtime::load_circuit(CIRCUIT).unwrap();
    let (weakened, removed) = without_coordinate_comparisons(CIRCUIT);
    assert!(removed > 0);
    let supplied = &execution.preimage.public_transcript_outputs;
    let index = supplied
        .windows(2)
        .position(|fields| fields == generator())
        .unwrap();
    assert!(execution.preimage.check(compiled.as_ir()).is_ok());
    let mut changed = execution.preimage.clone();
    changed.public_transcript_outputs[index] = generator()[0] + Fr::from(2u64);
    refused(
        changed.check(compiled.as_ir()),
        "Cannot build a Jubjub point from",
    );
    refused(
        changed.check(weakened.as_ir()),
        "Cannot build a Jubjub point from",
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

#[test]
fn noctium_rejects_a_stored_point_with_changed_coordinates() {
    let plan = storage_plan();
    let initial = construct_state(&plan, &BTreeMap::new()).unwrap();
    let slot = plan
        .state
        .iter()
        .position(|field| field.name == "pointCell")
        .unwrap();
    for Case { label, pair, exact } in cases() {
        let StateValue::Array(array) = initial.get_ref() else {
            panic!("state array")
        };
        let encoded = AlignedValue::concat(pair.map(field_value).iter());
        let cell = StateValue::Cell(Sp::new(encoded));
        let state = ChargedState::new(StateValue::Array(array.insert(slot, cell).unwrap()));
        let result = prepare_storage(&state);
        if exact {
            let returned: Json = result.unwrap().returns_json()["oldPointCell"].clone();
            let [x, y] = pair.map(field_decimal);
            assert_eq!(
                returned,
                json!({"kind":"jubjubPoint", "x":x, "y":y}),
                "{label}"
            );
        } else {
            let error = result.err().expect(label);
            assert!(
                error.root_cause().to_string().contains("Jubjub"),
                "{label}: {error:#}"
            );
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
        let instruction = from_bytes_offcircuit(&IrType::JubjubPoint, &bytes);
        if valid {
            host.unwrap();
            instruction.unwrap();
        } else {
            refusal::refused_in(label, host, "invalid group element encoding");
            refusal::refused_in(label, instruction, "Invalid JubjubPoint encoding");
        }
    }
}

#[test]
#[ignore = "requires the official k9 SRS in NOCTIUM_JUBJUB_CONSTRUCTION_PROOF_PARAMETERS"]
fn verified_proofs_require_exact_coordinates() -> anyhow::Result<()> {
    use futures::executor::block_on;
    use noctium_runtime::proof::TrustedParameters;
    use rand::rngs::OsRng;
    use transient_crypto::proofs::{ParamsVerifier, Zkir};

    let ir = relation("Scalar<BLS12-381>");
    assert_eq!(ir.k(), 9);
    let path = std::env::var("NOCTIUM_JUBJUB_CONSTRUCTION_PROOF_PARAMETERS")?;
    let bytes = std::fs::read(path)?;
    let parameters = TrustedParameters::from_bytes(&bytes, 9, K9_SRS_SHA256)?;
    let verifier_parameters = ParamsVerifier::read(bytes.as_slice())?;
    let (prover_key, verifier_key) = block_on(ir.keygen(&parameters))?;
    for Case { label, pair, exact } in cases() {
        let candidate = preimage(pair, &[pair, pair]);
        let proved = block_on(ir.prove(OsRng, &parameters, prover_key.clone(), &candidate));
        if exact {
            let (proof, statement, _) = proved?;
            verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
        } else {
            let [x, y] = pair;
            exact::refused_in(
                label,
                proved,
                &format!("Cannot build a Jubjub point from ({x}, {y})"),
            );
        }
    }
    Ok(())
}
