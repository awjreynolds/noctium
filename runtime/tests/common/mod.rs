#![allow(dead_code)]
//! Adapt version-independent semantic vectors to the explicitly linked test profile.
//! Fresh source-emission and real provenance qualification are separate integration gates.
use noctium_runtime::Plan;
use serde_json::Value as Json;
pub fn plan_json(mut value: Json) -> Json {
    value["target"] = noctium_runtime::profile::NAME.into();
    value["targetProfile"] = noctium_runtime::profile::target_json();
    value
}
pub fn selected(mut plan: Plan) -> Plan {
    plan.target = Some(noctium_runtime::profile::NAME.into());
    plan.target_profile = Some(noctium_runtime::profile::target_json());
    plan
}
/// The digests a compiler would write for a plan and circuit that a test made itself.
pub fn digests_json(plan: &Json, circuit: &Json) -> Json {
    file_digests_json(plan.to_string().as_bytes(), circuit.to_string().as_bytes())
}
pub fn file_digests_json(plan: &[u8], circuit: &[u8]) -> Json {
    serde_json::json!({
        "nativePlanSha256": noctium_runtime::artifacts::digest(plan),
        "nativeCircuitSha256": noctium_runtime::artifacts::digest(circuit),
    })
}
/// The `noctium.json` a compiler would write for a plan and circuit that a test made itself.
pub fn metadata_json(plan: &Json, circuit: &Json) -> Json {
    let mut entry = digests_json(plan, circuit);
    entry["name"] = plan["entrypoint"].clone();
    serde_json::json!({
        "schemaVersion": 4, "stateLayout": noctium_runtime::state_layout::supported_json(),
        "contracts": [{"name": plan["contractName"], "entrypoints": [entry]}],
    })
}
pub fn unsigned_json() -> Json {
    plan_json(serde_json::from_str(include_str!("../fixtures/unsigned/plan.json")).unwrap())
}
pub fn unsigned_circuit() -> Json {
    let mut circuit: Json =
        serde_json::from_str(include_str!("../fixtures/unsigned/circuit.zkir")).unwrap();
    circuit["version"] = noctium_runtime::profile::zkir_version();
    circuit
}
