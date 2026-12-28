use crate::ledger_schema::record_values::{aligned_record_value, decode_record_value};
use crate::ledger_schema::records::checked_typed_record_schema;
use crate::ledger_schema::writes::validate_root_cell_write;
use crate::refusal::{refused, refused_in};
use crate::value::encoding::{aligned, aligned_number};
use crate::{Plan, Value};
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use base_crypto::hash::HashOutput;
use coin_structure::coin::{Info as ShieldedCoinInfo, Nonce, ShieldedTokenType};
use serialize::{Deserializable, Serializable};
use transient_crypto::curve::Fr;

fn number(value: u32) -> Value {
    Value::Native(Fr::from(u64::from(value)))
}

fn one_byte(value: &[u8]) -> (FabValue, Alignment) {
    (
        FabValue(vec![ValueAtom(value.to_vec())]),
        Alignment::singleton(AlignmentAtom::Bytes { length: 1 }),
    )
}

fn ledger_decodes(value: &FabValue, alignment: &Alignment) -> bool {
    let mut bytes = Vec::new();
    Serializable::serialize(value, &mut bytes).unwrap();
    Serializable::serialize(alignment, &mut bytes).unwrap();
    <AlignedValue as Deserializable>::deserialize(&mut &bytes[..], 0).is_ok()
}

/// The Lean model's `Cell.Fits`, the runtime and the ledger refuse the same one-byte cell.
#[test]
fn one_byte_cell_holds_255_and_refuses_256() {
    let (value, alignment) = one_byte(&[255]);
    let expected = AlignedValue::new(value.clone(), alignment.clone()).unwrap();
    assert_eq!(aligned(&number(255), "bytes:1").unwrap(), expected);
    assert!(ledger_decodes(&value, &alignment));

    let (value, alignment) = one_byte(&[0, 1]);
    refused(
        aligned(&number(256), "bytes:1"),
        "value does not fit its byte width",
    );
    assert!(AlignedValue::new(value.clone(), alignment.clone()).is_none());
    assert!(!ledger_decodes(&value, &alignment));
}

const UINT64: &str = "UIntRange<18446744073709551616>";
const UINT128: &str = "UIntRange<340282366920938463463374607431768211456>";

/// No rule for a coin is needed: the widths of its field types give the ledger's coin bytes.
#[test]
fn coin_record_has_the_bytes_of_the_ledger_coin() {
    let schema = checked_typed_record_schema(&serde_json::json!({
        "id": "Example.Coin",
        "fields": [
            {"name": "nonce", "type": "Bytes<32>"},
            {"name": "color", "type": "Bytes<32>"},
            {"name": "value", "type": UINT128},
        ]
    }))
    .unwrap();
    let mut nonce = [7; 32];
    nonce[31] = 0;
    let coin = ShieldedCoinInfo {
        nonce: Nonce(HashOutput(nonce)),
        type_: ShieldedTokenType(HashOutput([9; 32])),
        value: 1 << 72,
    };
    let expected = AlignedValue::from(coin);
    let values = [
        Value::Bytes(nonce.to_vec()),
        Value::Bytes(vec![9; 32]),
        Value::UInt {
            number: (1u128 << 72).into(),
            maximum: u128::MAX.into(),
        },
    ];
    assert_eq!(aligned_record_value(&schema, &values).unwrap(), expected);
    assert_eq!(decode_record_value(&schema, &expected).unwrap(), values);

    let mut trailing_zero = expected.clone();
    trailing_zero.value.0[0].0.push(0);
    refused(
        decode_record_value(&schema, &trailing_zero),
        "record cell encoding mismatch",
    );
    let mut narrower = expected;
    narrower.alignment = AlignedValue::concat(
        [
            AlignedValue::from([0u8; 32]),
            AlignedValue::from([0u8; 32]),
            AlignedValue::from(0u64),
        ]
        .iter(),
    )
    .alignment;
    refused(
        decode_record_value(&schema, &narrower),
        "record cell alignment mismatch",
    );
}

#[test]
fn root_cell_write_must_use_the_declared_width() {
    let plan = |alignment: &str| -> Plan {
        serde_json::from_value(serde_json::json!({
            "schemaVersion": 2,
            "entrypoint": "set",
            "circuit": {"name": "set", "sharedBindings": [], "inputs": [], "outputs": [], "constraints": []},
            "reads": [], "state": [{"name": "total", "kind": {"cell": UINT64}}],
            "operations": [
                {"op": "push", "storage": false, "alignment": "bytes:1",
                 "expression": {"tag": "constant", "value": "0"}},
                {"op": "push", "storage": true, "alignment": alignment,
                 "expression": {"tag": "constant", "value": "5"}},
                {"op": "insert", "n": 1}
            ]
        }))
        .unwrap()
    };
    assert!(validate_root_cell_write(&plan("bytes:8"), 1, None, "bytes:8").is_ok());
    for wrong in ["field", "bytes:1", "bytes:16"] {
        refused_in(
            wrong,
            validate_root_cell_write(&plan(wrong), 1, None, wrong),
            "Cell write alignment differs from the declared type",
        );
    }
}

#[test]
fn numbers_have_no_zero_width_alignment() {
    refused(
        aligned(&number(0), "bytes:0"),
        "value does not fit its byte width",
    );
    refused(
        aligned_number(&number(0), 0),
        "value does not fit its byte width",
    );
}
