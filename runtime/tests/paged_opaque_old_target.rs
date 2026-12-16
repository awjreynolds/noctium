#![cfg(any(feature = "zkir-320", feature = "zkir-321"))]

use noctium_runtime::{Plan, create_state, profile};
use serde_json::json;
use std::collections::BTreeMap;

#[test]
#[ignore = "focused old-target rejection control"]
fn old_targets_reject_paged_relation_metadata() {
    let plan: Plan = serde_json::from_value(json!({
        "schemaVersion": 1,
        "target": profile::NAME,
        "targetProfile": profile::target_json(),
        "entrypoint": "reject",
        "circuit": {"inputs": [], "outputs": []},
        "state": [], "operations": [], "reads": [],
        "pagedOpaque": [{"root":"payload", "pages":"pages", "marker":"published",
            "layout":"suffix-field-then-raw31-v1"}],
        "nativeRelation": {"version":{"major":3,"minor":3}, "instructions":[]}
    })).unwrap();
    let error = create_state(&plan, &BTreeMap::new()).unwrap_err();
    assert!(error.to_string().contains("paged OpaqueBytes requires target 330"));
}
