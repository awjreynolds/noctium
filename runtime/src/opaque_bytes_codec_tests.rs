use crate::ledger_schema::key_codec::validate_opaque_bytes_state;
use crate::refusal::refused;
use crate::value::encoding::aligned_opaque_bytes;
use crate::{
    Db, Plan, PreparationCursor, Value, construct_state, create_state, field_value, profile,
};
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::Value as Json;
use serde_json::json;
use std::collections::BTreeMap;
use storage::arena::Sp;
use transient_crypto::curve::Fr;

fn plan() -> Plan {
    let plan = json!({
        "schemaVersion":2,
        "target":profile::NAME,
        "targetProfile":profile::target_json(),
        "opaqueBytesCodec":"suffix-01-v1",
        "entrypoint":"read",
        "circuit":{"inputs":[],"outputs":[],"sharedBindings":[]},
        "state":[{"name":"bytes","kind":{"cell":"OpaqueBytes"}}],
        "operations":[],"reads":[],
        "constructor":{"parameters":[],"initializers":[]}
    });
    serde_json::from_value(plan).unwrap()
}

fn input() -> BTreeMap<String, Json> {
    BTreeMap::from([(
        "bytes".into(),
        json!({"kind":"opaqueBytes","values":[0,255,0]}),
    )])
}

fn state_with_marker(marker: bool) -> ChargedState<Db> {
    let cell = StateValue::Cell(Sp::new(
        aligned_opaque_bytes(&Value::OpaqueBytes(vec![0, 255, 0])).unwrap(),
    ));
    let mut slots = vec![cell];
    if marker {
        slots.push(StateValue::Cell(Sp::new(field_value(Fr::from(2u64)))));
    }
    ChargedState::new(StateValue::Array(slots.into_iter().collect()))
}

#[test]
fn codec_marker_rejects_old_plan_and_old_or_wrong_state() {
    let plan = plan();
    let state = create_state(&plan, &input()).unwrap();
    validate_opaque_bytes_state(plan.opaque_bytes_codec.as_deref(), true, 1, &state).unwrap();
    let constructed = construct_state(&plan, &BTreeMap::new()).unwrap();
    validate_opaque_bytes_state(plan.opaque_bytes_codec.as_deref(), true, 1, &constructed).unwrap();
    let mut old_plan = plan.clone();
    old_plan.opaque_bytes_codec = None;
    refused(
        create_state(&old_plan, &input()),
        "opaque byte plan lacks codec marker",
    );
    refused(
        construct_state(&old_plan, &BTreeMap::new()),
        "opaque byte plan lacks codec marker",
    );
    let mut wrong_plan = plan.clone();
    wrong_plan.opaque_bytes_codec = Some("suffix-00-v0".into());
    refused(
        create_state(&wrong_plan, &input()),
        "unsupported opaque byte codec",
    );
    for (marker, reason) in [
        (false, "opaque byte state lacks codec marker"),
        (true, "opaque byte state codec marker mismatch"),
    ] {
        let old_state = state_with_marker(marker);
        refused(
            PreparationCursor::new(
                &plan,
                &BTreeMap::new(),
                &old_state,
                &INITIAL_PARAMETERS,
                ContractAddress::default(),
            ),
            reason,
        );
    }
    PreparationCursor::new(
        &plan,
        &BTreeMap::new(),
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .unwrap();
}

#[test]
fn input_only_opaque_entrypoint_shares_ordinary_sibling_state() {
    let ordinary_json = json!({
        "schemaVersion":2,
        "target":profile::NAME,
        "targetProfile":profile::target_json(),
        "entrypoint":"ordinary",
        "circuit":{"inputs":[],"outputs":[],"sharedBindings":[]},
        "state":[{"name":"counter","kind":{"cell":"Native"}}],
        "operations":[],"reads":[]
    });
    let ordinary: Plan = serde_json::from_value(ordinary_json.clone()).unwrap();
    let mut typed_json = ordinary_json;
    typed_json["entrypoint"] = json!("typed");
    typed_json["opaqueBytesCodec"] = json!("suffix-01-v1");
    typed_json["circuit"]["inputs"] = json!([{
        "name":"bytes", "type":"OpaqueBytes", "visibility":"private"
    }]);
    let typed: Plan = serde_json::from_value(typed_json).unwrap();
    let config = BTreeMap::from([("counter".into(), json!("0"))]);
    let state = create_state(&ordinary, &config).unwrap();
    assert_eq!(create_state(&typed, &config).unwrap(), state);
    let StateValue::Array(root) = state.get_ref() else {
        panic!("root array")
    };
    assert_eq!(root.len(), 1);
    PreparationCursor::new(
        &ordinary,
        &BTreeMap::new(),
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .unwrap();
    PreparationCursor::new(
        &typed,
        &BTreeMap::from([(
            "bytes".into(),
            json!({"kind":"opaqueBytes","values":[0,255,0]}),
        )]),
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .unwrap();
}
