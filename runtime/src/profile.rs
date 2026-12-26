//! The one native target. Every version is the name that Midnight published.
use serde_json::{Value as Json, json};
pub const NAME: &str = "midnight-ledger-10-zkir-4.0.0-rc.2";
pub const ABI: &str = NAME;
pub const RELEASE: &str = "4.0.0-rc.2";
pub const REVISION: &str = "57039d9cb4648424f563197b07be89dd198df704";
pub const CLI_BANNER: &str = "midnight-zkir 4.0.0-rc.2";
pub const CRATE_VERSION: &str = "4.0.0-rc.2";
/// The version object that every circuit file must carry.
pub fn zkir_version() -> Json {
    json!({"major": 4, "minor": 0})
}
pub fn target_json() -> Json {
    json!({
        "schemaVersion": 1,
        "name": NAME,
        "ledger": "10.1.0.0-rc.2",
        "zkir": RELEASE,
        "circuits": "8.0.0-rc.2",
        "zkStdlib": "3.0.0-rc.2",
        "proofServer": "10.0.0-rc.2",
        "onchainRuntime": "5.0.0-rc.2",
        "qualification": "unqualified",
        "nativeSource": {
            "repository": "https://github.com/midnightntwrk/midnight-zkir",
            "tag": "zkir-4.0.0-rc.2",
            "revision": REVISION,
            "declaredCrateVersion": CRATE_VERSION,
            "reportedCliVersion": CLI_BANNER,
        },
    })
}
/// A plan must name this target and carry its exact profile.
pub fn validate_plan(target: Option<&str>, profile: Option<&Json>) -> bool {
    target == Some(NAME) && profile == Some(&target_json())
}
