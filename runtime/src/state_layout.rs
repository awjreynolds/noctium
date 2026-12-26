//! Which rule turns a contract's state declaration into ledger cells.
use serde::Deserialize;
use serde_json::{Value as Json, json};

pub const NAME: &str = "noctium-ledger-state";
/// Raise this together with `Noctium.StateLayout.version` when the same declaration
/// becomes other cells, keys or nesting.
pub const VERSION: u64 = 2;

/// The `stateLayout` that a compiler wrote into `noctium.json`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StateLayout {
    pub name: String,
    pub version: u64,
}

impl StateLayout {
    pub(crate) fn is_supported(&self) -> bool {
        self.name == NAME && self.version == VERSION
    }
}

/// The only layout this runtime reads and writes, as it stands in `noctium.json`.
pub fn supported_json() -> Json {
    json!({"name": NAME, "version": VERSION})
}
