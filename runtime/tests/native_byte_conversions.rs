#[path = "common/constraints.rs"]
mod constraints;
#[path = "common/refusal.rs"]
mod refusal;
use constraints::Relation;
use noctium_runtime::{
    CheckedCircuit, Db, MODULUS, Plan, check, create_state, field_decimal, field_value,
    load_circuit, prepare,
};
use num_bigint::BigUint;
use onchain_runtime::state::{ChargedState, StateValue};
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use transient_crypto::curve::{EmbeddedFr, EmbeddedGroupAffine, Fr};

fn artifacts(operation: &str) -> (&'static str, &'static [u8]) {
    match operation {
        "convert" => (
            include_str!(
                "fixtures/native-byte-conversions/321/NativeByteConversions.convert.impact.json"
            ),
            include_bytes!(
                "fixtures/native-byte-conversions/321/NativeByteConversions.convert.zkir"
            ),
        ),
        "discard" => (
            include_str!(
                "fixtures/native-byte-conversions/321/NativeByteConversions.discard.impact.json"
            ),
            include_bytes!(
                "fixtures/native-byte-conversions/321/NativeByteConversions.discard.zkir"
            ),
        ),
        "guarded" => (
            include_str!(
                "fixtures/native-byte-conversions/321/NativeByteConversions.guarded.impact.json"
            ),
            include_bytes!(
                "fixtures/native-byte-conversions/321/NativeByteConversions.guarded.zkir"
            ),
        ),
        _ => unreachable!(),
    }
}
fn fixture(operation: &str) -> (Plan, CheckedCircuit) {
    let (plan, circuit) = artifacts(operation);
    (
        serde_json::from_str(plan).unwrap(),
        load_circuit(circuit).unwrap(),
    )
}
fn encoded(point: EmbeddedGroupAffine) -> [u8; 32] {
    let mut bytes: [u8; 32] = point.y().unwrap().as_le_bytes().try_into().unwrap();
    bytes[31] |= (point.x().unwrap().as_le_bytes()[0] & 1) << 7;
    bytes
}
fn bytes(value: &[u8; 32]) -> Json {
    json!({"kind":"bytes","values":value.as_slice()})
}
fn inputs(
    operation: &str,
    point_raw: &[u8; 32],
    [native_raw, scalar_raw]: [&[u8; 32]; 2],
    enabled: bool,
) -> BTreeMap<String, Json> {
    let mut inputs = BTreeMap::from([("pointRaw".into(), bytes(point_raw))]);
    if operation == "guarded" {
        inputs.insert("enabled".into(), json!(enabled));
    }
    if operation == "convert" {
        let native = Fr::from(0u64) - Fr::from(1u64);
        let scalar = EmbeddedFr::from(0u64) - EmbeddedFr::from(1u64);
        let point = EmbeddedGroupAffine::generator() * EmbeddedFr::from(7u64);
        inputs.insert("native".into(), json!(field_decimal(native)));
        inputs.insert("scalar".into(),json!({"kind":"jubjubScalar","value":BigUint::from_bytes_le(&scalar.as_le_bytes()).to_str_radix(10)}));
        inputs.insert("point".into(),json!({"kind":"jubjubPoint","x":field_decimal(point.x().unwrap()),"y":field_decimal(point.y().unwrap())}));
        inputs.insert("nativeRaw".into(), bytes(native_raw));
        inputs.insert("scalarRaw".into(), bytes(scalar_raw));
    }
    inputs
}
fn results(state: &ChargedState<Db>, expected: &[Fr; 4]) {
    let StateValue::Array(state) = state.get_ref() else {
        panic!("expected state array")
    };
    for (index, expected) in expected.iter().enumerate() {
        let StateValue::Cell(actual) = state.get(index).unwrap() else {
            panic!("expected field cell")
        };
        assert_eq!(**actual, field_value(*expected));
    }
}

#[test]
fn typed_byte_conversions_refuse_every_encoding_but_the_canonical_one() {
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let point = EmbeddedGroupAffine::generator() * EmbeddedFr::from(9u64);
    let point_raw = encoded(point);
    let little_endian = |value: &BigUint| -> [u8; 32] {
        let mut bytes = value.to_bytes_le();
        bytes.resize(32, 0);
        bytes.try_into().unwrap()
    };
    let native = Fr::from(0u64) - Fr::from(1u64);
    let scalar = Fr::try_from(EmbeddedFr::from(0u64) - EmbeddedFr::from(1u64)).unwrap();
    let modulus = MODULUS.parse::<BigUint>().unwrap();
    let scalar_order = field_decimal(scalar).parse::<BigUint>().unwrap() + 1u8;
    let native_raw = little_endian(&(&modulus - 1u8));
    let scalar_raw = little_endian(&(&scalar_order - 1u8));
    let field_raw = [&native_raw, &scalar_raw];
    let mut negative_zero = [0; 32];
    negative_zero[0] = 1;
    negative_zero[31] = 128;
    for operation in ["convert", "discard", "guarded"] {
        let (plan, circuit) = fixture(operation);
        let initial = create_state(
            &plan,
            &BTreeMap::from([
                ("nativeResult".into(), json!("0")),
                ("scalarResult".into(), json!("0")),
                ("xResult".into(), json!("0")),
                ("yResult".into(), json!("0")),
            ]),
        )
        .unwrap();
        let valid = prepare(
            &plan,
            &inputs(operation, &point_raw, field_raw, true),
            &initial,
            params,
            address,
        )
        .unwrap();
        check(&valid, &circuit).unwrap();
        match operation {
            "convert" => results(
                &valid.after.state,
                &[native, scalar, point.x().unwrap(), point.y().unwrap()],
            ),
            "discard" => results(&valid.after.state, &[Fr::from(0u64); 4]),
            _ => results(
                &valid.after.state,
                &[
                    Fr::from(0u64),
                    Fr::from(0u64),
                    point.x().unwrap(),
                    point.y().unwrap(),
                ],
            ),
        }
        for invalid in [[255; 32], negative_zero, [0; 32]] {
            let prepared = prepare(
                &plan,
                &inputs(operation, &invalid, field_raw, true),
                &initial,
                params,
                address,
            );
            if operation == "discard" {
                refused(
                    prepared.unwrap().preimage.check(circuit.as_ir()),
                    "Invalid JubjubPoint encoding",
                );
            } else {
                refused(prepared, "invalid Jubjub point");
            }
            let mut replaced = valid.preimage.clone();
            let point = replaced.private_transcript.len() - invalid.len();
            for (input, byte) in replaced.private_transcript[point..].iter_mut().zip(invalid) {
                *input = Fr::from(u64::from(byte));
            }
            refused_in(
                operation,
                replaced.check(circuit.as_ir()),
                "Invalid JubjubPoint encoding",
            );
        }
        if operation == "guarded" {
            let inactive = prepare(
                &plan,
                &inputs(operation, &[255; 32], field_raw, false),
                &initial,
                params,
                address,
            )
            .unwrap();
            check(&inactive, &circuit).unwrap();
            results(&inactive.after.state, &[Fr::from(0u64); 4]);
        }
        if operation == "convert" {
            for (order, position) in [(&modulus, 0), (&scalar_order, 1)] {
                for value in [
                    order.clone(),
                    order + 7u8,
                    (BigUint::from(1u8) << 256) - 1u8,
                ] {
                    let refused = little_endian(&value);
                    let mut raw = field_raw;
                    raw[position] = &refused;
                    let inputs = inputs(operation, &point_raw, raw, true);
                    refused_in(
                        format_args!("field {position}, value {value}"),
                        prepare(&plan, &inputs, &initial, params, address),
                        "helper assertion failed",
                    );
                }
            }
            let identity = encoded(EmbeddedGroupAffine::identity());
            let canonical = prepare(
                &plan,
                &inputs(operation, &identity, [&[0; 32]; 2], true),
                &initial,
                params,
                address,
            )
            .unwrap();
            check(&canonical, &circuit).unwrap();
            results(
                &canonical.after.state,
                &[
                    Fr::from(0u64),
                    Fr::from(0u64),
                    Fr::from(0u64),
                    Fr::from(1u64),
                ],
            );
        }
    }
}

#[test]
fn the_circuit_refuses_every_second_encoding_of_a_jubjub_scalar() {
    let (mut plan, circuit) = fixture("convert");
    let relation = Relation::new(artifacts("convert").1);
    let output = &mut plan.circuit.outputs[1];
    assert_eq!(output.name, "scalarValue");
    output.expression = serde_json::from_value(json!({
        "tag": "jubjubScalarToNative", "value": {"tag": "fromBytes32", "type": "JubjubScalar",
        "value": {"tag": "reference", "name": "scalarRaw"}}
    }))
    .unwrap();
    let names = ["nativeResult", "scalarResult", "xResult", "yResult"];
    let initial = create_state(&plan, &names.map(|name| (name.into(), json!("0"))).into()).unwrap();
    let point = encoded(EmbeddedGroupAffine::generator());
    let reduced = |value: &BigUint| {
        let mut raw = value.to_bytes_le();
        raw.resize(32, 0);
        let fields = [&[0; 32], &raw.try_into().unwrap()];
        let inputs = inputs("convert", &point, fields, true);
        let params = &ledger::structure::INITIAL_PARAMETERS;
        prepare(&plan, &inputs, &initial, params, Default::default()).unwrap()
    };
    let largest = Fr::try_from(EmbeddedFr::from(0u64) - EmbeddedFr::from(1u64)).unwrap();
    let order = field_decimal(largest).parse::<BigUint>().unwrap() + 1u8;
    let seven = BigUint::from(7u8);
    let claim = reduced(&seven);
    check(&claim, &circuit).unwrap();
    assert!(relation.satisfied(&[], &claim, &claim.preimage, &[]));

    let mut encoding = &seven + &order;
    let mut refusals = 0;
    while encoding.bits() <= 256 {
        let second = reduced(&encoding);
        assert_eq!(second.after.state, claim.after.state);
        refused(
            second.preimage.check(circuit.as_ir()),
            "Failed direct assertion",
        );
        let name = format!("7 as {encoding}");
        let refusing = relation.constraints_refuse(&claim, &second.preimage, &name);
        assert_eq!(refusing, 2, "{name}");
        encoding += &order;
        refusals += 1;
    }
    assert_eq!(refusals, 17);
}
