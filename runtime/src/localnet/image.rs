use serde_json::Value as Json;
use std::sync::LazyLock;

pub const DEVELOPMENT_GENESIS: &str =
    "1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf";

#[derive(serde::Deserialize)]
pub(super) struct DevelopmentRuntime {
    pub(super) code: String,
    pub(super) metadata: String,
}
pub(super) static DEVELOPMENT_RUNTIME: LazyLock<DevelopmentRuntime> = LazyLock::new(|| {
    let list: Json = serde_json::from_str(include_str!("../../../midnight-releases.json"))
        .expect("the release list is JSON");
    let node = list["releases"]
        .as_array()
        .and_then(|releases| releases.iter().find(|release| release["name"] == "node"))
        .expect("the release list names the node");
    serde_json::from_value(node["developmentRuntime"].clone())
        .expect("the node release has a development runtime")
});
