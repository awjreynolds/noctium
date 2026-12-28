#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Context;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Expr, MODULUS, Plan, canonical_field, check, create_state, field_decimal, load_circuit, prepare,
};
use num_bigint::BigUint;
use refusal::{refused, refused_in};
use serde::Deserialize;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

fn bytes(value: &[u8]) -> Json {
    json!({"kind":"bytes", "values":value})
}

fn inputs(
    lanes: [u32; 2],
    persistent_opening: &[u8],
    transient_opening: u64,
) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("first".into(), json!(lanes[0].to_string())),
        ("second".into(), json!(lanes[1].to_string())),
        ("persistentOpening".into(), bytes(persistent_opening)),
        (
            "transientOpening".into(),
            json!(transient_opening.to_string()),
        ),
    ])
}

#[derive(Deserialize)]
struct CompactReplay {
    outputs: BTreeMap<String, CompactDigests>,
    boundary: CompactBoundary,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct CompactBoundary {
    modulus: String,
    largest: String,
    payload: [String; 2],
    persistent_opening: Vec<u8>,
    largest_opening: CompactDigests,
    zero_opening: CompactDigests,
    modulus_diagnostic: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct CompactDigests {
    persistent_hash: String,
    persistent_commit: String,
    transient_hash: String,
    transient_commit: String,
}

impl CompactDigests {
    fn returns_json(&self) -> anyhow::Result<BTreeMap<String, Json>> {
        Ok(BTreeMap::from([
            (
                "persistentHash".into(),
                bytes(&hex::decode(&self.persistent_hash)?),
            ),
            (
                "persistentCommit".into(),
                bytes(&hex::decode(&self.persistent_commit)?),
            ),
            ("transientHash".into(), json!(self.transient_hash)),
            ("transientCommit".into(), json!(self.transient_commit)),
        ]))
    }
}

#[test]
#[ignore = "requires fresh Noctium artifacts and Compact replay in NOCTIUM_ROOT_FAB_VECTOR_HASH_COMMIT_DIR"]
fn root_fab_vector_hash_commit_matches_compact_and_native_relation() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_ROOT_FAB_VECTOR_HASH_COMMIT_DIR")
            .context("NOCTIUM_ROOT_FAB_VECTOR_HASH_COMMIT_DIR")?,
    );
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("RootFabVectorHashCommit.digest.impact.json"),
    )?)?;
    let circuit = load_circuit(File::open(
        directory.join("RootFabVectorHashCommit.digest.zkir"),
    )?)?;
    let compact: CompactReplay = serde_json::from_reader(
        File::open(directory.join("compact.json")).context("open Compact replay")?,
    )?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let opening: Vec<u8> = (1..=32).collect();
    let reversed_opening: Vec<u8> = opening.iter().copied().rev().collect();
    let forward = [258, 772];
    let reverse = [772, 258];

    let forward_inputs = inputs(forward, &opening, 17);
    for (case, supplied) in [
        ("forward", forward_inputs.clone()),
        ("reverse", inputs(reverse, &opening, 17)),
        ("changedPersistent", inputs(forward, &reversed_opening, 17)),
        ("changedTransient", inputs(forward, &opening, 18)),
    ] {
        let expected = compact
            .outputs
            .get(case)
            .with_context(|| format!("missing Compact outputs for {case}"))?
            .returns_json()?;
        let execution = prepare(&plan, &supplied, &initial, parameters, address)
            .with_context(|| format!("prepare root FAB vector with {case}"))?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.returns_json(), expected, "{case}");
    }

    let mut short_inputs = forward_inputs.clone();
    short_inputs
        .remove("second")
        .expect("second root vector lane");
    for (supplied, expected_error) in [
        (
            short_inputs,
            "complete preparation is missing circuit inputs: second",
        ),
        (
            inputs([258, 65536], &opening, 17),
            "unsigned value outside declared type",
        ),
        (
            inputs(forward, &opening[..31], 17),
            "byte input length mismatch",
        ),
    ] {
        let error = prepare(&plan, &supplied, &initial, parameters, address)
            .err()
            .context("accepted malformed root FAB vector inputs")?;
        assert!(format!("{error:#}").contains(expected_error), "{error:#}");
    }

    // Prepare a consistent call commitment for each altered result and check it against the
    // original relation so the rejection comes from the native checker.
    for (index, output) in plan.returns.iter().enumerate() {
        let mut altered_plan = plan.clone();
        altered_plan.returns[index].expression = if output.ty == "Bytes<32>" {
            Expr::BytesLiteral {
                length: 32,
                values: vec![0; 32],
            }
        } else {
            Expr::Constant { value: "0".into() }
        };
        let altered = prepare(
            &altered_plan,
            &forward_inputs,
            &initial,
            parameters,
            address,
        )
        .with_context(|| format!("prepare altered result '{}'", output.name))?;
        refused_in(
            format_args!("native relation accepted altered result '{}'", output.name),
            altered.preimage.check(circuit.as_ir()),
            "Communications commitment mismatch",
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh Noctium artifacts and pinned Compact boundary replay"]
fn root_fab_vector_transient_commit_binds_largest_field_opening() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_ROOT_FAB_VECTOR_HASH_COMMIT_DIR")
            .context("NOCTIUM_ROOT_FAB_VECTOR_HASH_COMMIT_DIR")?,
    );
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("RootFabVectorHashCommit.digest.impact.json"),
    )?)?;
    let circuit = load_circuit(File::open(
        directory.join("RootFabVectorHashCommit.digest.zkir"),
    )?)?;
    let compact: CompactReplay =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    let boundary = compact.boundary;
    let largest = (MODULUS.parse::<BigUint>()? - 1u8).to_string();
    assert_eq!(boundary.modulus, MODULUS);
    assert_eq!(boundary.largest, largest);
    assert_eq!(boundary.payload, ["0", "65535"]);
    assert!(boundary.modulus_diagnostic.contains("digest argument 3"));
    refused(canonical_field(MODULUS), "Native input out of range");
    let largest_field = canonical_field(&largest)?;
    assert_eq!(field_decimal(largest_field), largest);
    assert_ne!(largest_field, Fr::from(0u64));

    let opening: Vec<u8> = (1..=32).collect();
    assert_eq!(boundary.persistent_opening, opening);
    let initial = create_state(&plan, &BTreeMap::new())?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let mut largest_inputs = inputs([0, 65535], &opening, 0);
    largest_inputs.insert("transientOpening".into(), json!(largest));
    let mut largest_execution = prepare(&plan, &largest_inputs, &initial, parameters, address)?;
    assert_eq!(
        check(&largest_execution, &circuit)?,
        largest_execution.activity_schedule
    );
    assert_eq!(
        largest_execution.returns_json(),
        boundary.largest_opening.returns_json()?
    );

    let zero_inputs = inputs([0, 65535], &opening, 0);
    let zero_execution = prepare(&plan, &zero_inputs, &initial, parameters, address)?;
    assert_eq!(
        check(&zero_execution, &circuit)?,
        zero_execution.activity_schedule
    );
    assert_eq!(
        zero_execution.returns_json(),
        boundary.zero_opening.returns_json()?
    );
    for name in ["persistentHash", "persistentCommit", "transientHash"] {
        assert_eq!(
            largest_execution.returns_json()[name],
            zero_execution.returns_json()[name],
            "{name}"
        );
    }
    assert_ne!(
        largest_execution.returns_json()["transientCommit"],
        zero_execution.returns_json()["transientCommit"]
    );

    let mut invalid_inputs = largest_inputs.clone();
    invalid_inputs.insert("transientOpening".into(), json!(MODULUS));
    let error = prepare(&plan, &invalid_inputs, &initial, parameters, address)
        .err()
        .context("noncanonical Field modulus passed native admission")?;
    assert_eq!(
        format!("{error:#}"),
        "invalid input 'transientOpening': Native input out of range"
    );

    let opening_index = largest_execution
        .preimage
        .private_transcript
        .iter()
        .position(|value| *value == largest_field)
        .context("accepted private opening witness")?;
    largest_execution.preimage.private_transcript[opening_index] = Fr::from(0u64);
    refused(
        largest_execution.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
