#[path = "common/input.rs"]
mod input;
#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use input::input_path;
use noctium_runtime::{
    CheckedCircuit, Expr, Plan, ScalarType, Value, check, create_state, load_circuit, prepare,
    witness::Registry,
};
use onchain_runtime::state::StateValue;
use refusal::refused;
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use transient_crypto::curve::Fr;

fn bytes(value: &[u8]) -> Json {
    json!({"kind":"bytes", "values":value})
}

fn wide_fixture(
    directory: &std::path::Path,
    entry: &str,
) -> anyhow::Result<(Plan, CheckedCircuit, Json)> {
    let stem = format!("WidePublicBytes.{entry}");
    let plan: Plan = serde_json::from_slice(&std::fs::read(
        directory.join(format!("{stem}.impact.json")),
    )?)?;
    let relation = std::fs::read(directory.join(format!("{stem}.zkir")))?;
    let circuit = load_circuit(relation.as_slice())?;
    let relation = serde_json::from_slice(&relation)?;
    Ok((plan, circuit, relation))
}

fn patterned_bytes(length: usize) -> Vec<u8> {
    let mut payload: Vec<u8> = (0..length).map(|index| (index % 251) as u8).collect();
    payload[length - 2..].copy_from_slice(&[0xa5, 0x5a]);
    payload
}

fn little_endian_limb(bytes: &[u8]) -> Fr {
    let mut encoded = [0; 32];
    encoded[..bytes.len()].copy_from_slice(bytes);
    Fr::from_le_bytes(&encoded).expect("31-byte limb fits in the field")
}

fn expected_limbs(payload: &[u8]) -> Vec<Fr> {
    let first_width = payload.len() % 31;
    let mut limbs = Vec::with_capacity(payload.len().div_ceil(31));
    if first_width != 0 {
        limbs.push(little_endian_limb(&payload[payload.len() - first_width..]));
    }
    let full_length = payload.len() - first_width;
    limbs.extend(
        payload[..full_length]
            .as_chunks::<31>()
            .0
            .iter()
            .rev()
            .map(|chunk| little_endian_limb(chunk)),
    );
    limbs
}

fn assert_wide_public_round_trip(
    output: &std::path::Path,
    entry: &str,
    length: usize,
) -> anyhow::Result<()> {
    let (plan, circuit, relation) = wide_fixture(output, entry)?;
    let instructions = relation["instructions"]
        .as_array()
        .expect("ZKIR instructions array");
    let input_count = length.div_ceil(31);
    let input_fields: Vec<_> = instructions
        .iter()
        .filter(|item| item["op"] == "public_input")
        .map(|item| {
            item["output"]
                .as_str()
                .expect("public input name")
                .to_owned()
        })
        .collect();
    assert_eq!(
        input_fields,
        (0..input_count)
            .map(|index| format!("%input__noctium_bytes_payload_{index}"))
            .collect::<Vec<_>>()
    );
    let first_width = length % 31;
    assert_ne!(
        first_width, 0,
        "fixture should exercise a partial first limb"
    );
    assert!(instructions.iter().any(|item| {
        item["op"] == "constrain_bits"
            && item["val"] == "%input__noctium_bytes_payload_0"
            && item["bits"] == first_width * 8
    }));

    let initial = create_state(&plan, &BTreeMap::new())?;
    let payload = patterned_bytes(length);
    let mut inputs = BTreeMap::from([("payload".into(), bytes(&payload))]);
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let mut execution = prepare(&plan, &inputs, &initial, params, address)?;
    check(&execution, &circuit)?;
    assert_eq!(
        execution.preimage.public_transcript_outputs,
        expected_limbs(&payload)
    );
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([("result".into(), bytes(&payload))])
    );

    inputs.insert("payload".into(), bytes(&payload[..length - 1]));
    refusal::refused_in(
        entry,
        prepare(&plan, &inputs, &initial, params, address),
        "invalid input 'payload': byte input length mismatch",
    );

    let (commitment, randomness) = execution
        .preimage
        .communications_commitment
        .expect("prepared communication commitment");
    execution.preimage.communications_commitment = Some((commitment + Fr::from(1), randomness));
    refused(
        execution.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh WidePublicBytes artifacts in NOCTIUM_WIDE_PUBLIC_BYTES_ARTIFACTS"]
fn public_bytes_1025_1055_and_4096_preserve_limb_order_and_tail() -> anyhow::Result<()> {
    let output = std::path::PathBuf::from(
        std::env::var_os("NOCTIUM_WIDE_PUBLIC_BYTES_ARTIFACTS")
            .expect("set NOCTIUM_WIDE_PUBLIC_BYTES_ARTIFACTS"),
    );
    for (entry, length) in [
        ("roundTrip", 1025),
        ("roundTrip1055", 1055),
        ("roundTrip4096", 4096),
        ("roundTrip4097", 4097),
    ] {
        assert_wide_public_round_trip(&output, entry, length)?;
    }
    for (entry, length) in [("private1055", 1055), ("private4097", 4097)] {
        let (plan, circuit, _) = wide_fixture(&output, entry)?;
        let state = create_state(&plan, &BTreeMap::new())?;
        let params = &ledger::structure::INITIAL_PARAMETERS;
        let address = coin_structure::contract::ContractAddress::default();
        let payload = patterned_bytes(length);
        let mut inputs = BTreeMap::from([("payload".into(), bytes(&payload))]);
        let mut prepared = prepare(&plan, &inputs, &state, params, address)?;
        check(&prepared, &circuit)?;
        assert_eq!(prepared.returns_json()["result"], bytes(&payload));
        assert_eq!(
            prepared.preimage.private_transcript,
            expected_limbs(&payload)
        );
        prepared.preimage.private_transcript[0] =
            prepared.preimage.private_transcript[0] + Fr::from(1u64);
        refused(
            prepared.preimage.check(circuit.as_ir()),
            "Communications commitment mismatch",
        );
        inputs.insert("payload".into(), bytes(&payload[1..]));
        refusal::refused_in(
            entry,
            prepare(&plan, &inputs, &state, params, address),
            "invalid input 'payload': byte input length mismatch",
        );
    }

    let (plan, circuit, _) = wide_fixture(&output, "split4097")?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let payload = patterned_bytes(4097);
    let execution = prepare(
        &plan,
        &BTreeMap::from([("payload".into(), bytes(&payload))]),
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    check(&execution, &circuit)?;
    assert_eq!(execution.returns_json()["result"], bytes(&payload));
    assert_eq!(execution.returns_json()["lastByte"], json!("90"));
    assert_eq!(execution.returns_json()["empty"], bytes(&[]));

    let literal = Expr::BytesLiteral {
        length: 1055,
        values: vec![0; 1055],
    };
    assert!(noctium_runtime::evaluate(&literal, &noctium_runtime::Environment::new()).is_ok());
    let oversized_literal = Expr::BytesLiteral {
        length: 16_777_217,
        values: vec![],
    };
    refused(
        noctium_runtime::evaluate(&oversized_literal, &noctium_runtime::Environment::new()),
        "byte length exceeds compiler limit",
    );
    Ok(())
}

#[test]
fn general_bytes_preserve_chunk_boundaries_types_and_committed_returns() {
    let (plan, circuit): (Plan, CheckedCircuit) =
        if let Some(output) = std::env::var_os("NOCTIUM_NATIVE_BYTES_ARTIFACTS") {
            let output = std::path::PathBuf::from(output);
            (
                serde_json::from_slice(
                    &std::fs::read(output.join("NativeBytes.inspect.impact.json")).unwrap(),
                )
                .unwrap(),
                load_circuit(std::fs::File::open(output.join("NativeBytes.inspect.zkir")).unwrap())
                    .unwrap(),
            )
        } else {
            (
                serde_json::from_str(include_str!(
                    "fixtures/native-bytes/321/NativeBytes.inspect.impact.json"
                ))
                .unwrap(),
                load_circuit(
                    include_bytes!("fixtures/native-bytes/321/NativeBytes.inspect.zkir").as_slice(),
                )
                .unwrap(),
            )
        };
    let names = [
        "payload31",
        "payload32",
        "payload62",
        "payload63",
        "selectedFirst",
        "selectedLast",
        "joined31",
        "joined32",
        "joined62",
        "joined63",
        "sliceFirst",
        "sliceLast",
        "literalLast",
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
    let other: Vec<u8> = (100..131).collect();
    let wide: Vec<u8> = (200..233).collect();
    let joined: Vec<_> = other.iter().chain(&wide).copied().collect();
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let mut last_inputs = BTreeMap::new();
    for choose_reverse in [false, true] {
        let inputs = BTreeMap::from([
            ("payload".into(), bytes(&payload)),
            ("other31".into(), bytes(&other)),
            ("wide33".into(), bytes(&wide)),
            ("empty0".into(), bytes(&[])),
            ("chooseReverse".into(), json!(choose_reverse)),
        ]);
        let execution = prepare(&plan, &inputs, &initial, params, address).unwrap();
        check(&execution, &circuit).unwrap();
        let mut selected = payload.clone();
        if choose_reverse {
            selected.reverse();
        }
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([
                ("selectedBytes".into(), bytes(&selected)),
                ("joinedBytes".into(), bytes(&joined)),
                ("sliceBytes".into(), bytes(&payload[31..63])),
                ("otherBytes".into(), bytes(&other)),
                ("wideBytes".into(), bytes(&wide)),
                ("emptyBytes".into(), bytes(&[])),
            ])
        );
        let StateValue::Array(state) = execution.after.state.get_ref() else {
            panic!("expected state array");
        };
        let expected = [
            31,
            32,
            62,
            63,
            selected[0],
            selected[63],
            200,
            201,
            231,
            232,
            31,
            62,
            68,
        ];
        for (index, byte) in expected.into_iter().enumerate() {
            let StateValue::Cell(cell) = state.get(index).unwrap() else {
                panic!("expected byte cell");
            };
            assert_eq!(**cell, AlignedValue::from(byte));
        }
        last_inputs = inputs;
    }
    let mut forged = plan.clone();
    let mut changed = payload.clone();
    changed.reverse();
    changed[62] ^= 1;
    forged.returns[0].expression = Expr::BytesLiteral {
        length: 64,
        values: changed,
    };
    let forged = prepare(&forged, &last_inputs, &initial, params, address).unwrap();
    refused(
        forged.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );
    last_inputs.insert("payload".into(), bytes(&payload[..63]));
    refused(
        prepare(&plan, &last_inputs, &initial, params, address),
        "invalid input 'payload': byte input length mismatch",
    );

    let registry = Registry::default();
    for length in [
        0, 1, 31, 32, 33, 62, 63, 64, 1024, 1025, 1054, 1055, 4096, 4097,
    ] {
        let token = format!("Bytes<{length}>");
        let value = vec![255; length];
        assert_eq!(
            ScalarType::parse(&token).unwrap().bytes_length(),
            Some(length)
        );
        Value::Bytes(value.clone()).validate().unwrap();
        registry.validate(&token, &bytes(&value)).unwrap();
        refused(
            registry.validate(&token, &bytes(&vec![0; length + 1])),
            "byte input length mismatch",
        );
    }
    assert_eq!(ScalarType::parse("Bytes<32>").unwrap(), ScalarType::Bytes32);
    assert_eq!(
        ScalarType::parse("Bytes<16777216>").unwrap(),
        ScalarType::Bytes(1 << 24)
    );
    for token in ["Bytes<16777217>", "Bytes<01>", "Bytes<-1>", "Bytes<>"] {
        refusal::refused_in(
            token,
            ScalarType::parse(token),
            if token == "Bytes<16777217>" {
                "byte length exceeds compiler limit"
            } else {
                "expected canonical byte length"
            },
        );
    }

    let empty_plan: Plan = serde_json::from_str(include_str!(
        "fixtures/native-bytes/321/NativeEmptyBytes.inspect.impact.json"
    ))
    .unwrap();
    let empty_circuit = load_circuit(
        include_bytes!("fixtures/native-bytes/321/NativeEmptyBytes.inspect.zkir").as_slice(),
    )
    .unwrap();
    let empty_state = create_state(&empty_plan, &BTreeMap::new()).unwrap();
    let mut empty_execution = prepare(
        &empty_plan,
        &BTreeMap::from([
            ("enabled".into(), json!(true)),
            ("empty0".into(), bytes(&[])),
        ]),
        &empty_state,
        params,
        address,
    )
    .unwrap();
    check(&empty_execution, &empty_circuit).unwrap();
    assert_eq!(empty_execution.preimage.private_transcript.len(), 1);
    empty_execution.preimage.private_transcript[0] = Fr::from(0u64);
    refused(
        empty_execution.preimage.check(empty_circuit.as_ir()),
        "Failed direct assertion",
    );
}

#[test]
#[ignore = "needs fresh NativeBytes output and the output of tests/compact/native-bytes-concat.mjs"]
fn zero_width_concat_matches_compact_and_binds_nonempty_return() -> anyhow::Result<()> {
    let directory = input_path(
        "NOCTIUM_ZERO_WIDTH_CONCAT_DIR",
        "the ledger output of tests/NativeBytes.lean with the Compact output in compact.json",
    );
    let oracle: Json = serde_json::from_slice(&std::fs::read(directory.join("compact.json"))?)?;
    assert_eq!(oracle["compiler"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["resultTypes"], json!([3, 3, 0]));
    assert_eq!(
        oracle["accepted"],
        json!([[0, 128, 255], [0, 128, 255], []])
    );
    assert_eq!(oracle["nonemptyBytes0Rejected"], true);
    let stem = "NativeZeroWidthConcat.concatenate";
    check_zero_width_concat(
        &std::fs::read(directory.join(format!("{stem}.impact.json")))?,
        &std::fs::read(directory.join(format!("{stem}.zkir")))?,
    )
}

#[test]
fn zero_width_concat_binds_nonempty_return() -> anyhow::Result<()> {
    check_zero_width_concat(
        include_bytes!("fixtures/native-bytes/321/NativeZeroWidthConcat.concatenate.impact.json"),
        include_bytes!("fixtures/native-bytes/321/NativeZeroWidthConcat.concatenate.zkir"),
    )
}

fn check_zero_width_concat(impact: &[u8], zkir: &[u8]) -> anyhow::Result<()> {
    let plan: Plan = serde_json::from_slice(impact)?;
    let relation = load_circuit(zkir)?;
    assert_eq!(plan.circuit.inputs.len(), 2);
    assert_eq!(plan.circuit.inputs[0].name, "empty0");
    assert_eq!(plan.circuit.inputs[0].ty, "Bytes<0>");
    assert_eq!(plan.circuit.inputs[1].name, "payload3");
    assert_eq!(plan.circuit.inputs[1].ty, "Bytes<3>");
    assert_eq!(
        plan.returns
            .iter()
            .map(|value| value.ty.as_str())
            .collect::<Vec<_>>(),
        ["Bytes<3>", "Bytes<3>", "Bytes<0>"]
    );

    let state = create_state(&plan, &BTreeMap::new())?;
    let inputs = BTreeMap::from([
        ("empty0".into(), bytes(&[])),
        ("payload3".into(), bytes(&[0, 128, 255])),
    ]);
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let execute = |plan: &Plan, inputs: &BTreeMap<String, Json>| {
        prepare(plan, inputs, &state, params, address)
    };
    let execution = execute(&plan, &inputs)?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([
            ("leftResult".into(), bytes(&[0, 128, 255])),
            ("rightResult".into(), bytes(&[0, 128, 255])),
            ("emptyResult".into(), bytes(&[])),
        ])
    );

    let mut wrong_width = inputs.clone();
    wrong_width.insert("empty0".into(), bytes(&[1]));
    refused(
        execute(&plan, &wrong_width),
        "invalid input 'empty0': byte input length mismatch",
    );

    let mut changed = plan.clone();
    changed.returns[0].expression = Expr::BytesLiteral {
        length: 3,
        values: vec![1, 128, 255],
    };
    refused(
        execute(&changed, &inputs)?.preimage.check(relation.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
