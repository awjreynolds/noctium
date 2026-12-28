use crate::ScalarType;
use crate::refusal::refused;
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;

#[test]
fn typed_record_ledger_inputs_follow_fab_field_order() {
    let plan = serde_json::json!({
        "circuit": {"inputs": []},
        "reads": [{
            "name": "memo", "type": "Composite",
            "components": [
                {"name": "memo_amount", "type": "Native"},
                {"name": "memo_payload", "type": "Bytes<32>"},
                {"name": "memo_recipient", "type": "JubjubPoint"}
            ]
        }]
    });
    let inputs = super::expected_ledger_inputs(&plan).unwrap();
    let names: Vec<_> = inputs
        .iter()
        .map(|input| input["name"].as_str().unwrap())
        .collect();
    assert_eq!(
        names,
        [
            "memo_amount",
            "_noctium_bytes_memo_payload_0",
            "_noctium_bytes_memo_payload_1",
            "_noctium_jubjub_read_memo_recipient_0",
            "_noctium_jubjub_read_memo_recipient_1"
        ]
    );
}

#[test]
fn typed_public_prologue_uses_packed_bytes_and_curve_projection_reads() {
    let mut plan: serde_json::Value = serde_json::from_str(include_str!(
        "../../../tests/fixtures/confidential-token/321/OpenZeppelinPort.ConfidentialToken.registerWithKey.impact.json"
    )).unwrap();
    let control: serde_json::Value = serde_json::from_str(include_str!(
        "../../../tests/fixtures/confidential-token/321/OpenZeppelinPort.ConfidentialToken.registerWithKey.witness.control.json"
    )).unwrap();
    let binding: serde_json::Value =
        serde_json::from_str(control["binding"].as_str().unwrap()).unwrap();
    let expected = super::expected_ledger_inputs(&plan).unwrap();
    assert_eq!(
        expected,
        binding["ledgerInputs"].as_array().unwrap().clone()
    );
    plan["reads"][0]["name"] = serde_json::json!("changed_packed_input");
    refused(
        super::expected_ledger_inputs(&plan),
        "Impact plan public input prologue mismatch",
    );
}

#[test]
fn typed_public_bytes_prologue_uses_bounded_native_chunks() {
    for (length, high, low, high_bits) in [
        (
            32,
            "_noctium_bytes32_probe_high",
            "_noctium_bytes32_probe_low31",
            8,
        ),
        (33, "_noctium_bytes_probe_0", "_noctium_bytes_probe_1", 16),
    ] {
        let source_type = format!("Bytes<{length}>");
        let circuit_inputs = json!([
            {"name":"empty","type":"Bytes<0>","visibility":"public"},
            {"name":"probe","type":source_type,"visibility":"public"}
        ]);
        let mut plan = json!({
            "circuit":{"inputs":circuit_inputs},
            "reads":[{"name":"probe","type":source_type}]
        });
        assert!(super::expected_ledger_inputs(&plan).unwrap().is_empty());
        plan["reads"] = (0..length)
            .map(|index| {
                json!({"name":format!("_noctium_bytes_probe_{index}"),"type":"UIntRange<256>"})
            })
            .collect();
        refused(
            super::expected_ledger_inputs(&plan),
            "Impact plan public input prologue mismatch",
        );

        let high = format!("%input_{high}");
        let low = format!("%input_{low}");
        let mut relation = json!({
            "version":crate::profile::zkir_version(),
            "instructions":[
                {"op":"public_input","output":high,"type":"Scalar<BLS12-381>"},
                {"op":"constrain_bits","val":high,"bits":high_bits},
                {"op":"public_input","output":low,"type":"Scalar<BLS12-381>"},
                {"op":"constrain_bits","val":low,"bits":248}
            ]
        });
        let inputs = std::collections::BTreeMap::from([
            (
                "empty".to_owned(),
                ("Bytes<0>".to_owned(), "public".to_owned()),
            ),
            ("probe".to_owned(), (source_type, "public".to_owned())),
        ]);
        let order = vec![
            ("empty".to_owned(), "public".to_owned()),
            ("probe".to_owned(), "public".to_owned()),
        ];
        super::validate_relation_inputs(&relation, &inputs, &order, &[]).unwrap();

        relation["instructions"][1]["bits"] = json!(high_bits + 1);
        refused(
            super::validate_relation_inputs(&relation, &inputs, &order, &[]),
            "native byte input lacks its exact chunk range constraint",
        );

        relation["instructions"] = (0..length)
            .flat_map(|index| {
                let byte = format!("%input_probe_byte_{index}");
                [
                    json!({"op":"public_input","output":byte,"type":"Scalar<BLS12-381>"}),
                    json!({"op":"constrain_bits","val":byte,"bits":8}),
                ]
            })
            .collect();
        refused(
            super::validate_relation_inputs(&relation, &inputs, &order, &[]),
            "unknown native relation input",
        );
    }
}

// Recorded byte-storage inputs target the 3.2.1 profile.
#[test]
fn byte_storage_reads_bind_ordered_bounded_chunks_and_empty_defaults() {
    let impact: Json = serde_json::from_str(include_str!(
        "../../../tests/fixtures/byte-storage/321/BytesStorage.update.impact.json"
    ))
    .unwrap();
    let reads = impact["reads"].as_array().unwrap();
    let expected = super::expected_ledger_inputs(&impact).unwrap();
    let byte_reads: Vec<_> = reads
        .iter()
        .filter(|read| read.get("projections").is_some())
        .collect();
    assert!(byte_reads.iter().any(|read| {
        read["type"] == "Bytes<0>" && read["projections"].as_array().unwrap().is_empty()
    }));
    for read in byte_reads.iter().filter(|read| read["type"] == "Bytes<0>") {
        let prefix = format!("_noctium_bytes_{}_", read["name"].as_str().unwrap());
        assert!(expected.iter().all(|input| {
            !input["name"]
                .as_str()
                .is_some_and(|name| name.starts_with(&prefix))
        }));
    }
    let expected_byte_bindings: Vec<_> = byte_reads
        .iter()
        .flat_map(|read| read["projections"].as_array().unwrap())
        .map(|input| {
            json!({
                "name":input["name"],
                "type":input["type"],
                "visibility":"public"
            })
        })
        .collect();
    let actual_byte_bindings: Vec<_> = expected
        .iter()
        .filter(|input| {
            input["name"]
                .as_str()
                .is_some_and(|name| name.starts_with("_noctium_bytes_"))
        })
        .cloned()
        .collect();
    assert_eq!(actual_byte_bindings, expected_byte_bindings);

    let mut relation_inputs = BTreeMap::new();
    let mut input_order = Vec::new();
    let mut instructions = Vec::new();
    for input in &expected {
        let name = input["name"].as_str().unwrap().to_owned();
        let ty = input["type"].as_str().unwrap().to_owned();
        let visibility = input["visibility"].as_str().unwrap().to_owned();
        relation_inputs.insert(name.clone(), (ty.clone(), visibility.clone()));
        input_order.push((name.clone(), visibility));
        instructions.push(json!({
            "op":"public_input",
            "output":format!("%input_{name}"),
            "type":"Scalar<BLS12-381>"
        }));
        match ScalarType::parse(&ty).unwrap() {
            ScalarType::UInt(maximum) => instructions.push(json!({
                "op":"constrain_bits",
                "val":format!("%input_{name}"),
                "bits":maximum.bits().max(1)
            })),
            ScalarType::Bool => instructions.push(json!({
                "op":"constrain_to_boolean",
                "val":format!("%input_{name}")
            })),
            _ => {}
        }
    }
    let relation = json!({
        "version":crate::profile::zkir_version(),
        "instructions":instructions
    });
    super::validate_relation_inputs(&relation, &relation_inputs, &input_order, &[]).unwrap();

    let wrong_width = input_order
        .iter()
        .find_map(|(name, _)| {
            let ty = &relation_inputs[name].0;
            let ScalarType::UInt(maximum) = ScalarType::parse(ty).ok()? else {
                return None;
            };
            Some((name, maximum.bits().max(1)))
        })
        .unwrap();
    let mut bad_relation = relation.clone();
    for instruction in bad_relation["instructions"].as_array_mut().unwrap() {
        if instruction["op"] == "constrain_bits"
            && instruction["val"] == format!("%input_{}", wrong_width.0)
        {
            instruction["bits"] = json!(wrong_width.1 - 1);
            break;
        }
    }
    refused(
        super::validate_relation_inputs(&bad_relation, &relation_inputs, &input_order, &[]),
        "native relation does not constrain the declared witness input width",
    );

    let read_index = reads
        .iter()
        .position(|read| {
            read["type"] == "Bytes<33>"
                && read["projections"]
                    .as_array()
                    .is_some_and(|items| items.len() == 2)
        })
        .unwrap();
    let mut wrong_order = impact.clone();
    wrong_order["reads"][read_index]["projections"]
        .as_array_mut()
        .unwrap()
        .swap(0, 1);
    refused(
        super::expected_ledger_inputs(&wrong_order),
        "Impact read projection order or type mismatch",
    );

    let mut wrong_range = impact.clone();
    let first_type = wrong_range["reads"][read_index]["projections"][0]["type"]
        .as_str()
        .unwrap()
        .to_owned();
    wrong_range["reads"][read_index]["projections"][0]["type"] =
        json!(if first_type == "UIntRange<65536>" {
            "UIntRange<256>"
        } else {
            "UIntRange<65536>"
        });
    refused(
        super::expected_ledger_inputs(&wrong_range),
        "Impact read projection order or type mismatch",
    );

    let mut wrong_length = impact;
    wrong_length["reads"][read_index]["type"] = json!("Bytes<0>");
    refused(
        super::expected_ledger_inputs(&wrong_length),
        "Impact read projection count mismatch",
    );
}
use sha2::Digest;

#[test]
fn native_binding_accepts_authenticated_source_and_refuses_wrong_export() {
    let mut control: Json = serde_json::from_str(include_str!(
        "../../../tests/fixtures/witness/321/TypedWitness.ScalarWitness.claim.witness.control.json"
    ))
    .unwrap();
    let binding_text = control["binding"].as_str().unwrap();
    let digest = hex::encode(sha2::Sha256::digest(binding_text.as_bytes()));
    let parsed = crate::control::plan::Plan::parse(&control, Some(&digest)).unwrap();
    assert_eq!(parsed.mode.as_deref(), Some("native"));
    assert!(parsed.binding.is_some());

    let mut binding: Json = serde_json::from_str(binding_text).unwrap();
    binding["sourceExport"] = json!("wrong_export");
    control["binding"] = json!(serde_json::to_string(&binding).unwrap());
    let invalid_text = control["binding"].as_str().unwrap();
    let invalid_digest = hex::encode(sha2::Sha256::digest(invalid_text.as_bytes()));
    refused(
        crate::control::plan::Plan::parse(&control, Some(&invalid_digest)),
        "invalid native witness binding identity",
    );
}

#[test]
fn native_ledger_call_order_accepts_reads_and_write_and_refuses_wrong_authority() {
    let mut control: Json = serde_json::from_str(include_str!(
        "../../../tests/fixtures/structured-ledger-witness/321/StructuredLedgerWitness.advance.witness.control.json"
    ))
    .unwrap();
    let binding_text = control["binding"].as_str().unwrap();
    let digest = hex::encode(sha2::Sha256::digest(binding_text.as_bytes()));
    let parsed = crate::control::plan::Plan::parse(&control, Some(&digest)).unwrap();
    assert_eq!(parsed.ledger_calls.len(), 3);
    assert_eq!(parsed.ledger_calls[&0].read.as_deref(), Some("$helper3"));
    assert_eq!(parsed.ledger_calls[&2].read, None);
    assert_eq!(parsed.ledger_calls[&3].read.as_deref(), Some("$helper12"));

    let mut binding: Json = serde_json::from_str(binding_text).unwrap();
    binding["ledgerCalls"][0]["ordinal"] = json!("1");
    control["binding"] = json!(serde_json::to_string(&binding).unwrap());
    let invalid_text = control["binding"].as_str().unwrap();
    let invalid_digest = hex::encode(sha2::Sha256::digest(invalid_text.as_bytes()));
    refused(
        crate::control::plan::Plan::parse(&control, Some(&invalid_digest)),
        "invalid native ledger witness authority",
    );
}

#[test]
fn native_ledger_boundaries_match_selected_impact_operations_and_reads() {
    let control: Json = serde_json::from_str(include_str!(
        "../../../tests/fixtures/structured-ledger-witness/321/StructuredLedgerWitness.advance.witness.control.json"
    ))
    .unwrap();
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap()).unwrap();
    let mut impact: Json = serde_json::from_str(include_str!(
        "../../../tests/fixtures/structured-ledger-witness/321/StructuredLedgerWitness.advance.impact.json"
    ))
    .unwrap();
    super::validate_native_ledger_boundaries(&binding, &impact).unwrap();

    impact["operations"][4] =
        json!({"op":"popeq","expression":{"tag":"reference","name":"missing_read"}});
    refused(
        super::validate_native_ledger_boundaries(&binding, &impact),
        "native ledger read does not match its selected typed state read",
    );
}
