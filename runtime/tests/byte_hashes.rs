#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use noctium_runtime::load_circuit;
use noctium_runtime::{Expr, Plan, check, create_state, prepare};
use onchain_runtime::state::StateValue;
use refusal::refused;
use serde_json::{Value, json};
use sha2::{Digest, Sha512};
use sha3::Keccak256;
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::{fs, path::PathBuf};
use transient_crypto::{
    curve::Fr,
    proofs::{KeyLocation, ProofPreimage, Zkir},
};

#[test]
fn native_hashes_accept_empty_fab_preimages() {
    for (opcode, digest) in [
        ("sha512", Sha512::digest([]).to_vec()),
        ("keccak256", Keccak256::digest([]).to_vec()),
    ] {
        for alignment in [
            json!([]),
            json!([{"tag":"atom","value":{"tag":"bytes","length":0}}]),
        ] {
            let names: Vec<_> = (0..digest.len().div_ceil(31))
                .map(|index| format!("%chunk{index}"))
                .collect();
            let mut instructions = vec![
                json!({"op":opcode,"alignment":alignment,"inputs":[],"output":"%digest"}),
                json!({"op":"encode","input":"%digest","outputs":names}),
            ];
            for (name, bytes) in names.iter().zip(digest.chunks(31)) {
                instructions.push(
                    json!({"op":"constrain_eq","a":name,"b":format!("0x{}",hex::encode(bytes))}),
                );
            }
            instructions.push(json!({"op":"output","vals":[]}));
            let source = json!({"version":{"major":4,"minor":0},"inputs":[],"outputs":[],"do_communications_commitment":false,"instructions":instructions});
            let source = serde_json::to_vec(&source).unwrap();
            let circuit = load_circuit(source.as_slice()).unwrap();
            if alignment.as_array().unwrap().is_empty() {
                assert!(circuit.k() > 0);
            }
            let preimage = ProofPreimage {
                inputs: vec![],
                private_transcript: vec![],
                public_transcript_inputs: vec![],
                public_transcript_outputs: vec![],
                binding_input: Fr::from(0u64),
                communications_commitment: None,
                key_location: KeyLocation(Cow::Borrowed("noctium/empty-byte-hash")),
                inner_proofs: vec![],
            };
            preimage.check(circuit.as_ir()).unwrap();
        }
    }
}

#[test]
fn source_hashes_bind_full_preimages_and_typed_digest_results() {
    let plan: Plan = serde_json::from_str(include_str!(
        "fixtures/byte-hashes/321/ByteHashes.inspect.impact.json"
    ))
    .unwrap();
    let circuit =
        load_circuit(include_bytes!("fixtures/byte-hashes/321/ByteHashes.inspect.zkir").as_slice())
            .unwrap();
    let names = [
        "sha31First",
        "sha31Last",
        "sha32First",
        "sha32Last",
        "sha33First",
        "sha33Last",
        "keccak31First",
        "keccak31Last",
        "keccak32First",
        "keccak32Last",
        "keccak33First",
        "keccak33Last",
        "shaWindowFirst",
        "shaWindowLast",
    ];
    let initial = create_state(
        &plan,
        &names
            .iter()
            .map(|name| ((*name).into(), json!("0")))
            .collect(),
    )
    .unwrap();
    let payload: Vec<u8> = (0..64).collect();
    let inputs = BTreeMap::from([
        ("payload".into(), json!({"kind":"bytes","values":payload})),
        ("enabled".into(), json!(true)),
    ]);
    let mut execution = prepare(
        &plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
    .unwrap();
    check(&execution, &circuit).unwrap();
    let value = |digest: Vec<u8>| json!({"kind":"bytes","values":digest});
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([
            ("shaEmpty".into(), value(Sha512::digest([]).to_vec())),
            ("keccakEmpty".into(), value(Keccak256::digest([]).to_vec())),
            ("shaAbc".into(), value(Sha512::digest(b"abc").to_vec())),
            (
                "keccakAbc".into(),
                value(Keccak256::digest(b"abc").to_vec())
            ),
            (
                "shaPayload".into(),
                value(Sha512::digest(&payload).to_vec())
            ),
            (
                "keccakPayload".into(),
                value(Keccak256::digest(&payload).to_vec())
            ),
        ])
    );
    let mut expected = Vec::new();
    for length in [31, 32, 33] {
        let digest = Sha512::digest(&payload[..length]);
        expected.extend([digest[0], digest[63]]);
    }
    for length in [31, 32, 33] {
        let digest = Keccak256::digest(&payload[..length]);
        expected.extend([digest[0], digest[31]]);
    }
    let sha = Sha512::digest(&payload);
    expected.extend([sha[31], sha[63]]);
    let StateValue::Array(state) = execution.after.state.get_ref() else {
        panic!("expected state array");
    };
    for (index, byte) in expected.into_iter().enumerate() {
        let StateValue::Cell(cell) = state.get(index).unwrap() else {
            panic!("expected byte cell");
        };
        assert_eq!(**cell, AlignedValue::from(byte));
    }
    execution.preimage.private_transcript[63] = Fr::from(62u64);
    refused(
        execution.preimage.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );
    execution.preimage.private_transcript[63] = Fr::from(63u64);
    execution.preimage.private_transcript[64] = Fr::from(0u64);
    refused(
        execution.preimage.check(circuit.as_ir()),
        "Failed direct assertion",
    );
    let mut forged = plan.clone();
    forged.returns[3].expression = Expr::BytesLiteral {
        length: 32,
        values: sha3::Sha3_256::digest(b"abc").to_vec(),
    };
    let forged = prepare(
        &forged,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
    .unwrap();
    refused(
        forged.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );
    assert_eq!(
        hex::encode(Keccak256::digest([])),
        "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
    );
}

#[test]
#[ignore = "requires fresh ByteHashesFixedWidths artifacts and the pinned Compact oracle"]
fn fixed_width_hashes_match_complete_compact_digests() -> anyhow::Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_FIXED_BYTE_HASHES_DIR")?);
    let oracle: Value = serde_json::from_slice(&fs::read(std::env::var(
        "NOCTIUM_FIXED_BYTE_HASHES_COMPACT",
    )?)?)?;
    assert!(
        oracle["compactVersion"]
            .as_str()
            .is_some_and(|pin| pin.starts_with("0.38.0 (d542da7d7"))
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    let rows = oracle["results"].as_array().expect("Compact results");
    let entries = [
        ("hashEmpty", 0),
        ("hash31", 31),
        ("hash32", 32),
        ("hash33", 33),
        ("hash33", 33),
    ];
    assert_eq!(rows.len(), entries.len());
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let bytes = |values: &[u8]| json!({"kind":"bytes","values":values});
    let input = |payload: &[u8]| BTreeMap::from([("payload".into(), bytes(payload))]);
    let mut original_33 = None;
    for (index, ((entry, width), row)) in entries.into_iter().zip(rows).enumerate() {
        let mut payload: Vec<u8> = (0..width).collect();
        if index == 4 {
            payload[32] ^= 128;
        }
        assert_eq!(row["entry"], entry);
        assert_eq!(row["input"], json!(payload));
        let stem = format!("ByteHashesFixedWidths.{entry}");
        let plan: Plan =
            serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
        let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
        let state = create_state(&plan, &BTreeMap::new())?;
        let inputs = if payload.is_empty() {
            BTreeMap::new()
        } else {
            input(&payload)
        };
        let execution = prepare(&plan, &inputs, &state, params, address)?;
        check(&execution, &circuit)?;
        let sha = hex::decode(row["sha"].as_str().expect("Compact SHA-512 digest"))?;
        let keccak = hex::decode(row["keccak"].as_str().expect("Compact Keccak-256 digest"))?;
        assert_eq!(sha.as_slice(), Sha512::digest(&payload).as_slice());
        assert_eq!(keccak.as_slice(), Keccak256::digest(&payload).as_slice());
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([
                ("sha".into(), bytes(&sha)),
                ("keccak".into(), bytes(&keccak)),
            ])
        );
        assert_eq!(execution.after.state, state);
        if index == 3 {
            original_33 = Some((sha, keccak));
        } else if index == 4 {
            let (original_sha, original_keccak) =
                original_33.take().expect("original 33-byte digests");
            assert_ne!(sha, original_sha);
            assert_ne!(keccak, original_keccak);
            assert_eq!(oracle["wrongWidthRejected"], true);
            refused(
                prepare(&plan, &input(&payload[..32]), &state, params, address),
                "invalid input 'payload': byte input length mismatch",
            );

            let mut changed = plan.clone();
            let output = changed
                .returns
                .iter_mut()
                .find(|output| output.name == "keccak")
                .unwrap();
            output.expression = Expr::BytesLiteral {
                length: 32,
                values: original_keccak,
            };
            let altered = prepare(&changed, &inputs, &state, params, address)?;
            assert_ne!(
                altered.returns_json()["keccak"],
                execution.returns_json()["keccak"]
            );
            refused(
                altered.preimage.check(circuit.as_ir()),
                "Communications commitment mismatch",
            );
        }
    }
    Ok(())
}
