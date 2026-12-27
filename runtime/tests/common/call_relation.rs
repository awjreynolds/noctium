use noctium_runtime::Plan;
use serde_json::Value;

pub fn load(reader: impl std::io::Read) -> anyhow::Result<Plan> {
    let mut relation: Value = serde_json::from_reader(reader)?;
    if let Some(sites) = relation.as_object_mut().unwrap().remove("continuations") {
        if let [site] = sites.as_array().unwrap().as_slice() {
            assert_eq!(site["opening"], "noctium_opening_0");
            assert_eq!(site["wires"], serde_json::json!(["noctium_result_1"]));
        } else {
            assert_eq!(sites, serde_json::json!([]));
        }
    }
    Ok(serde_json::from_value(relation)?)
}
