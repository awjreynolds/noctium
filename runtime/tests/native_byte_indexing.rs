#[path = "common/constraints.rs"]
mod constraints;

use base_crypto::fab::AlignedValue;
use constraints::{Classes, HASH, Relation, SELECTION, alias_byte};
use noctium_runtime::{Execution, Plan, check, create_state, prepare, zkir::IrSource};
use onchain_runtime::state::StateValue;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use transient_crypto::curve::Fr;

const PLAN: &str =
    include_str!("fixtures/native-byte-indexing/321/NativeByteIndexing.inspect.impact.json");
const CIRCUIT: &[u8] =
    include_bytes!("fixtures/native-byte-indexing/321/NativeByteIndexing.inspect.zkir");
const NAMES: [&str; 5] = [
    "rawFirst",
    "digestFirst",
    "digestLast",
    "serializedSecond",
    "selectedByte",
];

fn execute(payload: &[u8; 32], choose_hash: bool) -> Execution {
    let plan: Plan = serde_json::from_str(PLAN).unwrap();
    let zeros = NAMES.iter().map(|name| ((*name).into(), json!("0")));
    let initial = create_state(&plan, &zeros.collect()).unwrap();
    let inputs = BTreeMap::from([
        (
            "payload".into(),
            json!({"kind":"bytes","values":payload.as_slice()}),
        ),
        ("field".into(), json!("259")),
        ("chooseHash".into(), json!(choose_hash)),
    ]);
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    prepare(&plan, &inputs, &initial, params, address).unwrap()
}

#[test]
fn computed_bytes_index_through_hash_serialization_and_selection() {
    let circuit = IrSource::load(CIRCUIT).unwrap();
    let payload: [u8; 32] = std::array::from_fn(|index| index as u8 + 1);
    let digest = Sha256::digest(payload);
    for choose_hash in [false, true] {
        let execution = execute(&payload, choose_hash);
        check(&execution, &circuit).unwrap();
        let StateValue::Array(state) = execution.after.state.get_ref() else {
            panic!("expected state array")
        };
        let expected = [
            payload[0],
            digest[0],
            digest[31],
            1,
            if choose_hash { digest[7] } else { 0 },
        ];
        for (index, byte) in expected.into_iter().enumerate() {
            let StateValue::Cell(cell) = state.get(index).unwrap() else {
                panic!("expected byte cell")
            };
            assert_eq!(**cell, AlignedValue::from(byte));
        }
    }
}

#[test]
fn each_byte_indexing_constraint_is_noticed_or_repeated_by_another_instruction() {
    let relation = Relation::new(CIRCUIT);
    let mut claim = execute(&std::array::from_fn(|index| index as u8 + 1), true);
    check(&claim, &relation.without(&[])).unwrap();
    let width =
        |byte: usize| relation.find(&format!("constrain_bits %input_payload_byte_{byte} 8"));
    let start = relation.offset("private_input", "%input_payload_byte_0");
    // The ledger stores byte 0, so its alias also publishes a value outside a byte.
    let first = "%input_payload_byte_0";
    let mut altered = claim.preimage.clone();
    alias_byte(&mut altered.private_transcript[start..start + 31], 0);
    let stored = altered.private_transcript[start];
    for place in relation.published(&claim, first) {
        altered.public_transcript_inputs[place] = stored;
    }
    relation.refused_only_by(width(0), &mut claim, &altered, first);
    for byte in 1..31 {
        let mut altered = claim.preimage.clone();
        let packed = start + 1..start + 31;
        alias_byte(&mut altered.private_transcript[packed], byte - 1);
        relation.refused_only_by(width(byte), &mut claim, &altered, &format!("byte {byte}"));
    }
    // persistent_hash checks the width of byte 31, which fills a field element of its own.
    let last = "%input_payload_byte_31";
    let altered = relation.with_input(&claim.preimage, "private_input", last, &[Fr::from(256u64)]);
    relation.refused_again(&[width(31)], HASH, &altered, last);
    // cond_select also needs a boolean.
    let chosen = "%input_chooseHash";
    let boolean = relation.find(&format!("constrain_to_boolean {chosen}"));
    let altered = relation.with_public(&claim, chosen, Fr::from(2u64));
    relation.refused_again(&[boolean], SELECTION, &altered, chosen);
    relation.assert_classes(&Classes {
        noticed: 31,
        repeated: 2,
        ..Classes::default()
    });
}
