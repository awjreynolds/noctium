#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Context;
use noctium_runtime::{
    Expr, FabHashInput, Plan, check, create_state, evaluate, load_circuit, prepare,
};
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

fn artifacts() -> PathBuf {
    std::env::var_os("NOCTIUM_MIXED_FAB_PERSISTENT_HASH_DIR")
        .map(PathBuf::from)
        .expect("NOCTIUM_MIXED_FAB_PERSISTENT_HASH_DIR")
}

fn bytes(value: &[u8]) -> Json {
    json!({"kind":"bytes", "values":value})
}

fn inputs(counter: u16) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("octets".into(), bytes(&(1u8..=32).collect::<Vec<_>>())),
        ("flag".into(), json!(true)),
        ("counterInput".into(), json!(counter.to_string())),
        ("anchor".into(), json!("42")),
    ])
}

#[test]
#[ignore = "requires fresh compiler outputs in NOCTIUM_MIXED_FAB_PERSISTENT_HASH_DIR"]
fn mixed_fab_persistent_hash_matches_compact_and_native_relation() -> anyhow::Result<()> {
    let directory = artifacts();
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("MixedFabPersistentHash.hash.impact.json"),
    )?)?;
    let circuit = load_circuit(File::open(
        directory.join("MixedFabPersistentHash.hash.zkir"),
    )?)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let vectors = [
        (
            257,
            "05743c725c44c8d77bf1b9601385ef901ec4040ecb770014a535ddcb5e2840d9",
        ),
        (
            258,
            "4376a00dd2129c85219a8aecd9a8209cad4fdc8d333ed7e127f71220697490c2",
        ),
    ];

    let output_expression = plan
        .circuit
        .outputs
        .iter()
        .find(|output| output.name == "digest")
        .expect("digest circuit output")
        .expression
        .clone();
    let Expr::PersistentHashFab { schema, mut values } = output_expression else {
        anyhow::bail!("digest output is not a FAB persistent hash")
    };
    let FabHashInput::Bytes { length, .. } = &mut values[0] else {
        anyhow::bail!("first FAB value is not Bytes")
    };
    *length = 31;
    let malformed = Expr::PersistentHashFab { schema, values };
    let error = evaluate(&malformed, &noctium_runtime::Environment::new()).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("FAB byte field length differs from schema")
    );

    for (counter, expected) in vectors {
        let execution = prepare(&plan, &inputs(counter), &initial, parameters, address)
            .with_context(|| format!("prepare FAB hash with counter {counter}"))?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        let expected = hex::decode(expected)?;
        assert_eq!(
            execution.returns_json().get("resultHash"),
            Some(&bytes(&expected))
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh compiler outputs in NOCTIUM_EMPTY_FAB_BYTES_DIR"]
fn empty_fab_bytes_preserve_hashes_and_assertions() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_EMPTY_FAB_BYTES_DIR").context("NOCTIUM_EMPTY_FAB_BYTES_DIR")?,
    );
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("EmptyFabBytes.hash.impact.json"),
    )?)?;
    let circuit = load_circuit(File::open(directory.join("EmptyFabBytes.hash.zkir"))?)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let mut inputs = BTreeMap::from([
        ("mustPass".into(), json!(true)),
        ("value".into(), json!(false)),
        ("emptyBytes".into(), bytes(&[])),
    ]);

    let empty_digest =
        hex::decode("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")?;
    for (value, digest) in [
        (
            false,
            "6e340b9cffb37a989ca544e6bb780a2c78901d3fb33738768511a30617afa01d",
        ),
        (
            true,
            "4bf5122f344554c53bde2ebb8cd2b7e3d1600ad631c385a5d7cce23c7785459a",
        ),
    ] {
        inputs.insert("value".into(), json!(value));
        let mut execution = prepare(&plan, &inputs, &initial, parameters, address)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([
                ("mixedDigestResult".into(), bytes(&hex::decode(digest)?)),
                ("emptyOnlyDigestResult".into(), bytes(&empty_digest)),
            ])
        );
        assert_eq!(
            execution.preimage.private_transcript,
            [Fr::from(1u64), Fr::from(u64::from(value))]
        );
        execution.preimage.private_transcript[0] = Fr::from(0u64);
        refused(
            execution.preimage.check(circuit.as_ir()),
            "Failed direct assertion",
        );
    }

    inputs.insert("mustPass".into(), json!(false));
    exact::refused(
        prepare(&plan, &inputs, &initial, parameters, address),
        "helper assertion failed",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh compiler outputs in NOCTIUM_WIDE_FAB_BYTES_DIR"]
fn wide_fab_bytes_match_compact_and_bind_native_chunks() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_WIDE_FAB_BYTES_DIR").context("NOCTIUM_WIDE_FAB_BYTES_DIR")?,
    );
    let payload: Vec<u8> = (0u8..63)
        .map(|index| index.wrapping_mul(17).wrapping_add(3))
        .collect();
    let count = 197u8;
    let mixed_63 = [payload.as_slice(), &[count]].concat();
    let cases = [
        (
            "hash33",
            33,
            Some(count),
            "mixedDigestResult",
            hex::decode("8a68445487c692c11aa5e8fe2f236683ef50eef0cd89643eacaa395733a1e045")?,
        ),
        (
            "hash63",
            63,
            Some(count),
            "threeChunkDigestResult",
            Sha256::digest(&mixed_63).to_vec(),
        ),
        (
            "hash63Only",
            63,
            None,
            "singletonDigestResult",
            Sha256::digest(&payload).to_vec(),
        ),
    ];

    for (entry, length, value, result_name, digest) in cases {
        let stem = format!("WideFabBytes.{entry}");
        let plan: Plan =
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
        let circuit = load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?;
        let initial = create_state(&plan, &BTreeMap::new())?;
        let mut supplied = BTreeMap::from([("payload".into(), bytes(&payload[..length]))]);
        if let Some(value) = value {
            supplied.insert("value".into(), json!(value.to_string()));
        }
        let mut execution = prepare(
            &plan,
            &supplied,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
        .with_context(|| format!("prepare {entry}"))?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json().get(result_name),
            Some(&bytes(&digest)),
            "digest for {entry}"
        );
        if entry == "hash63Only" {
            assert_eq!(execution.preimage.private_transcript.len(), length);
            let high_octet = &mut execution.preimage.private_transcript[length - 1];
            assert_eq!(*high_octet, Fr::from(u64::from(payload[length - 1])));
            *high_octet = *high_octet + Fr::from(256u64);
            refused(
                execution.preimage.check(circuit.as_ir()),
                "Bit bound failed",
            );
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh compiler outputs in NOCTIUM_ROOT_FAB_VECTOR_DIR"]
fn root_fab_vectors_match_compact_digests() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_ROOT_FAB_VECTOR_DIR").context("NOCTIUM_ROOT_FAB_VECTOR_DIR")?,
    );
    let cases = [
        (
            "hashValues",
            BTreeMap::from([
                ("first".into(), json!("258")),
                ("second".into(), json!("772")),
            ]),
            "d46e520a777bdd374ce8f8e6d650f1270169dd7eb97361846aac9e20c850d724",
        ),
        (
            "hashEmpty",
            BTreeMap::new(),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        ),
    ];
    for (entry, inputs, digest) in cases {
        let stem = format!("RootFabVector.{entry}");
        let plan: Plan =
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
        let circuit = load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?;
        let initial = create_state(&plan, &BTreeMap::new())?;
        let execution = prepare(
            &plan,
            &inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
        .with_context(|| format!("prepare {entry}"))?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json().get("digestResult"),
            Some(&bytes(&hex::decode(digest)?)),
            "digest for {entry}"
        );

        if entry == "hashValues" {
            let Expr::PersistentHashFab { schema, mut values } =
                plan.circuit.outputs[0].expression.clone()
            else {
                anyhow::bail!("expected a checked vector hash");
            };
            values.pop().expect("root vector field");
            let malformed = Expr::PersistentHashFab { schema, values };
            let error = evaluate(&malformed, &noctium_runtime::Environment::new()).unwrap_err();
            assert!(error.to_string().contains("FAB hash value count differs"));
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh compiler outputs in NOCTIUM_WIDE_FAB_VECTOR_DIR"]
fn wide_fab_vectors_match_compact_digests() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_WIDE_FAB_VECTOR_DIR").context("NOCTIUM_WIDE_FAB_VECTOR_DIR")?,
    );
    for (length, digest) in [
        (
            33,
            "eaa4e04a3b174594a50aadaa01338f6934790a85f6be3d54587937c916d32d89",
        ),
        (
            64,
            "d9f3c8064105485f0821fb42ba0846faef768a4d1987c65cdb7dfdba1e4a5656",
        ),
    ] {
        let stem = format!("WideFabVectors.hash{length}");
        let plan: Plan =
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
        let circuit = load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?;
        let mut inputs = (0..length)
            .map(|index| (format!("lane{index}"), json!(index.to_string())))
            .collect::<BTreeMap<_, _>>();
        let initial = create_state(&plan, &BTreeMap::new())?;
        let parameters = &ledger::structure::INITIAL_PARAMETERS;
        let address = coin_structure::contract::ContractAddress::default();
        let execution = prepare(&plan, &inputs, &initial, parameters, address)
            .with_context(|| format!("prepare {stem}"))?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        let outputs = execution.returns_json();
        assert_eq!(
            outputs.get("digestResult"),
            Some(&bytes(&hex::decode(digest)?)),
            "digest for {stem}"
        );
        if length == 33 {
            let preimage: Vec<u8> = (0..length as u16).flat_map(u16::to_le_bytes).collect();
            assert_eq!(
                outputs.get("shaDigestResult"),
                Some(&bytes(&sha2::Sha512::digest(&preimage)))
            );
            assert_eq!(
                outputs.get("keccakDigestResult"),
                Some(&bytes(&sha3::Keccak256::digest(&preimage)))
            );
        }
        inputs.insert(format!("lane{}", length - 1), json!("65536"));
        refused(
            prepare(&plan, &inputs, &initial, parameters, address),
            "unsigned value outside declared type",
        );
    }
    Ok(())
}
