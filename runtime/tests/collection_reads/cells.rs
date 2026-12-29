use super::*;

pub(super) fn flat_record_set_schema() -> Value {
    json!({
        "id":"RecordSetCollections.Memo",
        "fields":[
            {"name":"active","type":"Bool"},
            {"name":"amount","type":"UIntRange<65536>"}
        ]
    })
}

pub(super) fn flat_record_set_key(active: bool, amount: u16) -> AlignedValue {
    AlignedValue::concat([AlignedValue::from(active), AlignedValue::from(amount)].iter())
}

#[test]
fn pinned_cell_get_checks_each_stored_cell_alignment() {
    let _guard = one_page_test_at_a_time();
    for kind in [
        json!({"cell":"Native"}),
        json!({"cell":"UIntRange<340282366920938463463374607431768211456>"}),
        json!({"opaqueString":true}),
        json!({"tree":{"scalar":"Native"}}),
        json!({"tree":{"composite":flat_record_set_schema()}}),
    ] {
        let snapshot = Snapshot::new(
            plan(vec![json!({"name":"value","kind":kind})]),
            ChargedState::new(StateValue::Array(
                vec![StateValue::Cell(Sp::new(AlignedValue::from([1u8; 3])))].into(),
            )),
        );
        assert_eq!(
            snapshot.cell_get_with_request(json!({
                "abiVersion":1,
                "planSha256":artifacts::digest(&snapshot.plan),
                "stateSha256":artifacts::digest(&snapshot.state),
                "name":"value",
                "keys":[]
            })),
            Err(INVALID_ARGUMENT),
            "{kind}"
        );
    }
    let tree = Snapshot::new(
        plan(vec![
            json!({"name":"value","kind":{"tree":{"scalar":"Native"}}}),
        ]),
        ChargedState::new(StateValue::Array(
            vec![StateValue::Cell(Sp::new(field_value(Fr::from(42u64))))].into(),
        )),
    );
    assert_eq!(
        tree.cell_get("value"),
        json!({"abiVersion":1,"kind":"cell","value":"42"})
    );
}
