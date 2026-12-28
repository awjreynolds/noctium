#[path = "common/refusal.rs"]
mod refusal;
use refusal::refused;
#[path = "common/constraints.rs"]
mod constraints;

use base_crypto::{fab::AlignedValue, hash::persistent_hash};
use constraints::{ASSERTION, Classes, HASH, Relation, alias_byte};
use noctium_runtime::{Db, Plan, check, create_state, load_circuit, prepare};
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use transient_crypto::{curve::Fr, fab::AlignedValueExt};

const PLAN: &str = include_str!(
    "fixtures/generic-state/issue70-persistent-hash/321/Issue70PersistentHash.register.impact.json"
);
const CIRCUIT: &[u8] = include_bytes!(
    "fixtures/generic-state/issue70-persistent-hash/321/Issue70PersistentHash.register.zkir"
);

fn inputs(secret: &[u8; 32], expected: &[u8; 32]) -> BTreeMap<String, Json> {
    BTreeMap::from([
        (
            "secret".into(),
            json!({"kind":"bytes","values":secret.as_slice()}),
        ),
        (
            "expected".into(),
            json!({"kind":"bytes","values":expected.as_slice()}),
        ),
    ])
}

fn assert_registered(state: &ChargedState<Db>, expected: &[u8; 32], count: usize) {
    let StateValue::Array(array) = state.get_ref() else {
        panic!("expected state array")
    };
    let StateValue::Map(registered) = array.get(0).unwrap() else {
        panic!("expected account map")
    };
    assert_eq!(registered.size(), count);
    let key: AlignedValue = (*expected).into();
    let marker = registered
        .get(&key)
        .expect("exact SHA256 account key exists");
    let StateValue::Cell(marker) = &*marker else {
        panic!("expected registration cell")
    };
    let mut fields = Vec::new();
    marker.value_only_field_repr(&mut fields);
    assert_eq!(fields, vec![Fr::from(1u64)]);
}

#[test]
fn source_persistent_hash_matches_known_account_vectors_and_binds_ledger_keys() {
    let plan: Plan = serde_json::from_str(PLAN).unwrap();
    let circuit = load_circuit(CIRCUIT).unwrap();
    let initial = create_state(&plan, &BTreeMap::from([("registered".into(), json!([]))])).unwrap();
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    // Independent SHA256 vectors over the exact 32 raw bytes, without a domain tag.
    let zero = [0u8; 32];
    let zero_id: [u8; 32] =
        hex::decode("66687aadf862bd776c8fc18b8e9f8e20089714856ee233b3902a591d0d5f2925")
            .unwrap()
            .try_into()
            .unwrap();
    let ascending = std::array::from_fn(|index| index as u8);
    let ascending_id: [u8; 32] =
        hex::decode("630dcd2966c4336691125448bbb25b4ff412a49c732db2c8abc1b8581bd710dd")
            .unwrap()
            .try_into()
            .unwrap();

    let first = prepare(&plan, &inputs(&zero, &zero_id), &initial, params, address).unwrap();
    assert_eq!(check(&first, &circuit).unwrap(), first.activity_schedule);
    assert_registered(&first.after.state, &zero_id, 1);

    let repeated = prepare(
        &plan,
        &inputs(&zero, &zero_id),
        &first.after.state,
        params,
        address,
    )
    .unwrap();
    assert_eq!(
        check(&repeated, &circuit).unwrap(),
        repeated.activity_schedule
    );
    assert_registered(&repeated.after.state, &zero_id, 1);

    let mut second = prepare(
        &plan,
        &inputs(&ascending, &ascending_id),
        &repeated.after.state,
        params,
        address,
    )
    .unwrap();
    assert_eq!(check(&second, &circuit).unwrap(), second.activity_schedule);
    assert_registered(&second.after.state, &zero_id, 2);
    assert_registered(&second.after.state, &ascending_id, 2);

    let wrong_expected = prepare(
        &plan,
        &inputs(&zero, &ascending_id),
        &initial,
        params,
        address,
    )
    .unwrap();
    refused(
        wrong_expected.preimage.check(circuit.as_ir()),
        "Failed direct assertion",
    );

    // Keep the published key and native transcript fixed while changing the private secret.
    second.preimage.private_transcript[0] = Fr::from(255u64);
    refused(
        second.preimage.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );
}

#[test]
fn each_persistent_hash_constraint_is_noticed_or_repeated_by_another_instruction() {
    let relation = Relation::new(CIRCUIT);
    let plan: Plan = serde_json::from_str(PLAN).unwrap();
    let initial = create_state(&plan, &BTreeMap::from([("registered".into(), json!([]))])).unwrap();
    let secret: [u8; 32] = std::array::from_fn(|index| index as u8 + 1);
    let expected = persistent_hash(&secret).0;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let mut claim = prepare(
        &plan,
        &inputs(&secret, &expected),
        &initial,
        params,
        address,
    )
    .unwrap();
    check(&claim, &relation.without(&[])).unwrap();
    let width = |name: &str, bits: u32| relation.find(&format!("constrain_bits {name} {bits}"));
    let start = relation.offset("private_input", "%input_secret_byte_0");
    for byte in 0..31 {
        let mut altered = claim.preimage.clone();
        alias_byte(&mut altered.private_transcript[start..start + 31], byte);
        let name = format!("%input_secret_byte_{byte}");
        relation.refused_only_by(width(&name, 8), &mut claim, &altered, &name);
    }
    // persistent_hash checks the width of this byte, which fills a field element of its own.
    let last = "%input_secret_byte_31";
    let altered = relation.with_input(&claim.preimage, "private_input", last, &[Fr::from(256u64)]);
    relation.refused_again(&[width(last, 8)], HASH, &altered, last);

    let mut wide = [0; 32];
    wide[31] = 1;
    for (name, bits, value) in [
        ("%input__noctium_bytes32_expected_high", 8, Fr::from(256u64)),
        (
            "%input__noctium_bytes32_expected_low31",
            248,
            Fr::from_le_bytes(&wide).unwrap(),
        ),
    ] {
        let altered = relation.with_public(&claim, name, value);
        relation.refused_only_by(width(name, bits), &mut claim, &altered, name);
    }

    let found = "%input_found";
    let member = relation.find("assert %input_found == 0x01");
    let mut absent = relation.with_input(&claim.preimage, "public_input", found, &[Fr::from(0u64)]);
    for place in relation.published(&claim, "%v65") {
        absent.public_transcript_inputs[place] = Fr::from(0u64);
    }
    relation.refused_only_by(member, &mut claim, &absent, found);
    // The assertion and cond_select also need the membership result to be one or a boolean.
    let boolean = relation.find(&format!("constrain_to_boolean {found}"));
    let two = relation.with_input(&claim.preimage, "public_input", found, &[Fr::from(2u64)]);
    relation.refused_again(&[boolean], ASSERTION, &two, found);
    relation.assert_classes(&Classes {
        noticed: 31 + 2 + 1,
        repeated: 2,
        ..Classes::default()
    });
}
