use crate::ScalarType;
use crate::ledger_schema::{
    operations::validate_record_operation_schemas,
    records::{
        checked_list_record_schema, checked_root_cell_record_schema, checked_typed_record_schema,
    },
    trees::validate_tree_schema,
};
use crate::plan::Plan;
use serde_json::{Value as Json, json};

const RECORD_MAP_PLAN: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/record-key-map-constructor/321/RecordKeyMapConstructor.inspectReceipt.impact.json"
));
const RECORD_LIST_PLAN: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/snapshots/RecordList/plan.impact.json"
));

#[test]
fn ledger_schema_split_characterization_keeps_record_operation_order_and_errors() {
    let baseline: Plan = serde_json::from_str(RECORD_MAP_PLAN).unwrap();
    validate_record_operation_schemas(&baseline).unwrap();

    let mut missing_read = baseline.clone();
    let index = missing_read
        .operations
        .iter()
        .position(|operation| matches!(operation, crate::plan::Instruction::IndexRecordPath { .. }))
        .unwrap();
    missing_read.operations.remove(index + 1);
    let error = validate_record_operation_schemas(&missing_read).unwrap_err();
    assert_eq!(error.to_string(), "record Map index is missing its read");

    let mut wrong_schema = baseline;
    let schema = wrong_schema
        .operations
        .iter_mut()
        .find_map(|operation| match operation {
            crate::plan::Instruction::IndexRecordPath { schema, .. } => Some(schema),
            _ => None,
        })
        .unwrap();
    *schema = json!({"id":"Other.Key","fields":[{"name":"tag","type":"Bytes<1>"}]});
    wrong_schema.operations.remove(
        wrong_schema
            .operations
            .iter()
            .position(|operation| {
                matches!(operation, crate::plan::Instruction::IndexRecordPath { .. })
            })
            .unwrap()
            + 1,
    );
    let error = validate_record_operation_schemas(&wrong_schema).unwrap_err();
    assert_eq!(
        error.to_string(),
        "record Map index differs from state schema"
    );
}

#[test]
fn ledger_schema_split_characterization_checks_tree_and_record_shapes() {
    let valid_tree = json!({"map":["Bytes<32>",{"list":{"scalar":"OpaqueString"}}]});
    validate_tree_schema(&valid_tree, 0, true).unwrap();

    let invalid_depth = validate_tree_schema(&Json::Null, 17, true).unwrap_err();
    assert_eq!(
        invalid_depth.to_string(),
        "state tree exceeds native path limit"
    );
    let invalid_list = json!({"list":{"scalar":"OpaqueString"}});
    let error = validate_tree_schema(&invalid_list, 1, false).unwrap_err();
    assert_eq!(
        error.to_string(),
        "OpaqueString Lists require a root or up to two Bytes32 Map keys"
    );

    let mixed = json!({
        "id":"Split.Record",
        "fields":[
            {"name":"amount","type":"Native"},
            {"name":"active","type":"Bool"}
        ]
    });
    let checked = checked_typed_record_schema(&mixed).unwrap();
    assert_eq!(checked.fields.len(), 2);
    assert_eq!(checked.fields[0].ty, ScalarType::Native);
    assert_eq!(checked.fields[1].ty, ScalarType::Bool);

    let duplicate = json!({
        "id":"Split.Record",
        "fields":[
            {"name":"amount","type":"Native"},
            {"name":"amount","type":"Bool"}
        ]
    });
    let error = match checked_typed_record_schema(&duplicate) {
        Err(error) => error,
        Ok(_) => panic!("duplicate record field should be refused"),
    };
    assert_eq!(
        error.to_string(),
        "invalid or duplicate mixed record field name"
    );

    let list_plan: Plan = serde_json::from_str(RECORD_LIST_PLAN).unwrap();
    let record = &list_plan.state[0].kind["tree"]["list"]["composite"];
    let checked = checked_list_record_schema(record).unwrap();
    assert_eq!(checked.fields.len(), 4);
    assert!(
        checked
            .fields
            .iter()
            .all(|field| field.ty == ScalarType::Native)
    );
}

#[test]
fn ledger_schema_split_characterization_accepts_nested_root_cell_record() {
    let record = json!({
        "schemaVersion":1,
        "typeFingerprint":"NoctiumCompositeTypeV1;r4:RootNoctiumCompositeLayoutV1;2;R6:Nested2;f4:flagsBf5:bytesb2;R4:Root2;f5:countsNf6:nestedr6:Nested0;",
        "layout":{
            "kind":"struct",
            "id":"Root",
            "fields":[
                {"name":"count","layout":{"kind":"scalar","leaf":{"kind":"native"}}},
                {"name":"nested","layout":{"kind":"struct","id":"Nested","fields":[
                    {"name":"flag","layout":{"kind":"scalar","leaf":{"kind":"bool"}}},
                    {"name":"bytes","layout":{"kind":"bytes","length":2}}
                ]}}
            ]
        },
        "counts":{"leaves":4,"expandedNodes":7,"layoutNodes":5}
    });
    let checked = checked_root_cell_record_schema(&record).unwrap();
    assert_eq!(checked.fields.len(), 3);
    assert_eq!(checked.fields[0].name.as_deref(), Some("count"));
    assert_eq!(checked.fields[1].name.as_deref(), Some("nested_flag"));
    assert_eq!(checked.fields[2].name.as_deref(), Some("nested_bytes"));
    assert_eq!(checked.fields[2].ty, ScalarType::Bytes(2));
}
