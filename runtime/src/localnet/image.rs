use serde_json::Value as Json;
use std::sync::LazyLock;

pub const DEVELOPMENT_GENESIS: &str =
    "1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf";

#[derive(serde::Deserialize)]
pub(super) struct DevelopmentRuntime {
    pub(super) code: String,
    pub(super) metadata: String,
}
static RELEASES: LazyLock<Json> = LazyLock::new(|| {
    serde_json::from_str(include_str!("../../../midnight-releases.json"))
        .expect("the release list is JSON")
});
pub(super) fn ledger_release() -> Option<String> {
    let ledger = RELEASES["releases"]
        .as_array()?
        .iter()
        .find(|release| release["name"] == "ledger")?;
    ledger["version"].as_str().map(str::to_owned)
}
pub(super) const RELAY_IMAGE: &str =
    "node@sha256:e67514e5d0f6c46656005e1b693b2ec9d52e80b641307de684d4a015ba7a4eaf";
pub(super) fn node_image() -> Option<String> {
    let name = "midnightntwrk/midnight-node";
    let node = RELEASES["releases"]
        .as_array()?
        .iter()
        .find(|release| release["name"] == "node")?;
    Some(format!("{name}@{}", node["images"][name].as_str()?))
}
pub(super) static DEVELOPMENT_RUNTIME: LazyLock<DevelopmentRuntime> = LazyLock::new(|| {
    let list = &*RELEASES;
    let node = list["releases"]
        .as_array()
        .and_then(|releases| releases.iter().find(|release| release["name"] == "node"))
        .expect("the release list names the node");
    serde_json::from_value(node["developmentRuntime"].clone())
        .expect("the node release has a development runtime")
});
