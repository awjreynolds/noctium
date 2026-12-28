#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use noctium_runtime::{
    Db, Expr, Instruction, MODULUS, Plan, check, create_state, environment, evaluate, field_value,
    load_circuit, prepare,
};
use num_bigint::BigUint;
use onchain_runtime::state::{ChargedState, StateValue};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use transient_crypto::{curve::Fr, fab::AlignedValueExt};

const PLAN: &str =
    include_str!("fixtures/public-bytes32/321/Issue69Bytes32Map.register.impact.json");
const CIRCUIT: &[u8] =
    include_bytes!("fixtures/public-bytes32/321/Issue69Bytes32Map.register.zkir");

fn inputs(key: &[u8; 32]) -> BTreeMap<String, Json> {
    let bytes = json!({"kind":"bytes", "values":key.as_slice()});
    BTreeMap::from([("probe".into(), bytes.clone()), ("account".into(), bytes)])
}

fn assert_marker(state: &ChargedState<Db>, key: &[u8; 32], count: usize) {
    let StateValue::Array(array) = state.get_ref() else {
        panic!("expected state array")
    };
    let StateValue::Map(map) = &*array.get(0).expect("map slot exists") else {
        panic!("expected native map")
    };
    assert_eq!(map.size(), count);
    let key: AlignedValue = (*key).into();
    let value = map.get(&key).expect("full bytes key exists");
    let StateValue::Cell(marker) = &*value else {
        panic!("expected marker cell")
    };
    let mut fields = Vec::new();
    marker.value_only_field_repr(&mut fields);
    assert_eq!(fields, vec![Fr::from(1u64)]);
    assert!(map.get(&field_value(Fr::from(0u64))).is_none());
}

fn guarded_lookup_index(plan: &Plan) -> usize {
    plan.operations
        .iter()
        .position(|operation| match operation {
            Instruction::Guarded { operation, .. } => {
                matches!(operation.as_ref(), Instruction::Index { key: Some(_), .. })
            }
            _ => false,
        })
        .expect("source has a guarded byte-key lookup")
}

fn field(bigint: &BigUint) -> Fr {
    Fr::from_le_bytes(&bigint.to_bytes_le()).expect("chunk fits native field")
}

#[test]
fn full_public_bytes32_keys_stay_distinct_and_altered_forms_are_refused() {
    let plan: Plan = serde_json::from_str(PLAN).unwrap();
    let circuit = load_circuit(CIRCUIT).unwrap();
    assert!(matches!(
        plan.operations.first(),
        Some(Instruction::Push {
            storage: false,
            alignment,
            ..
        }) if alignment == "bytes32"
    ));
    assert!(matches!(
        plan.operations.get(1),
        Some(Instruction::Popeq { alignment, .. }) if alignment == "bytes32"
    ));

    let state_config = BTreeMap::from([("registered".into(), json!([]))]);
    let mut state = create_state(&plan, &state_config).unwrap();
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let zero = [0u8; 32];
    let modulus: [u8; 32] = BigUint::parse_bytes(MODULUS.as_bytes(), 10)
        .unwrap()
        .to_bytes_le()
        .try_into()
        .unwrap();
    let full = [u8::MAX; 32];
    let mut inserted: Vec<&[u8; 32]> = Vec::new();
    let guard = guarded_lookup_index(&plan);

    for (key, expected_count) in [(&zero, 1), (&modulus, 2), (&full, 3), (&modulus, 3)] {
        let call = prepare(&plan, &inputs(key), &state, parameters, address).unwrap();
        assert_eq!(check(&call, &circuit).unwrap(), call.activity_schedule);
        assert_eq!(call.preimage.private_transcript.len(), 32);
        assert_eq!(
            call.activity_schedule[guard].is_none(),
            inserted.contains(&key)
        );
        state = call.after.state;
        if !inserted.contains(&key) {
            inserted.push(key);
        }
        for inserted_key in &inserted {
            assert_marker(&state, inserted_key, expected_count);
        }
    }

    let mut malformed = inputs(&zero);
    malformed.insert("probe".into(), json!({"kind":"bytes","values":vec![0; 31]}));
    refused(
        prepare(&plan, &malformed, &state, parameters, address),
        "invalid input 'probe': byte input length mismatch",
    );
    malformed.insert(
        "probe".into(),
        json!({"kind":"bytes","values":vec![256; 32]}),
    );
    refused(
        prepare(&plan, &malformed, &state, parameters, address),
        "invalid input 'probe': expected canonical byte integer",
    );

    refused(
        evaluate(
            &Expr::Cast {
                ty: "Native".into(),
                value: Box::new(Expr::Reference {
                    name: "account".into(),
                }),
            },
            &environment(&plan, &inputs(&zero)).unwrap(),
        ),
        "opaque values require an explicit typed conversion",
    );

    // The prologue carries FAB fields in high-byte, then low-31-byte order.
    let mut full_key = prepare(&plan, &inputs(&full), &state, parameters, address).unwrap();
    check(&full_key, &circuit).unwrap();
    let low = (BigUint::from(1u8) << 248) - BigUint::from(1u8);
    let high_value = Fr::from(u8::MAX as u64);
    let low_value = field(&low);
    let high_index = full_key
        .preimage
        .public_transcript_inputs
        .iter()
        .position(|value| *value == high_value)
        .expect("public Bytes32 high-byte field is present");
    let low_index = full_key
        .preimage
        .public_transcript_inputs
        .iter()
        .position(|value| *value == low_value)
        .expect("public Bytes32 low-31-byte field is present");
    assert!(high_index < low_index);

    full_key.preimage.public_transcript_inputs[high_index] = Fr::from(256u64);
    refused(
        full_key.preimage.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );
    full_key.preimage.public_transcript_inputs[high_index] = high_value;
    full_key.preimage.public_transcript_inputs[low_index] = field(&(BigUint::from(1u8) << 248));
    refused(
        full_key.preimage.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );
    full_key.preimage.public_transcript_inputs[low_index] = low_value;
    full_key.preimage.public_transcript_inputs[high_index] = Fr::from(254u64);
    refused(
        full_key.preimage.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );
    full_key.preimage.public_transcript_inputs[high_index] = high_value;
    full_key
        .preimage
        .public_transcript_inputs
        .swap(high_index, low_index);
    refused(
        full_key.preimage.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );

    // Change both sides of the transcript alike. Only the range checks can refuse these.
    let mut distinct = inputs(&full);
    distinct.insert(
        "account".into(),
        json!({"kind":"bytes","values":zero.as_slice()}),
    );
    let accepted = |from: Fr, to: Fr| {
        let mut call = prepare(&plan, &distinct, &state, parameters, address).unwrap();
        let preimage = &mut call.preimage;
        for value in preimage
            .public_transcript_inputs
            .iter_mut()
            .chain(&mut preimage.public_transcript_outputs)
            .filter(|value| **value == from)
        {
            *value = to;
        }
        check(&call, &circuit).is_ok()
    };
    assert!(accepted(high_value, Fr::from(254u64)));
    assert!(!accepted(high_value, Fr::from(256u64)));
    assert!(!accepted(low_value, field(&(BigUint::from(1u8) << 248))));
}
