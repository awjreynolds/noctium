//! The finalized ScalarWitness states that every host and receipt check must find on the ledger.

use serde::{Deserialize, Serialize};

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct ScalarStates {
    pub manifest_sha256: String,
    pub circuit_sha256: String,
    pub verifier_key_sha256: String,
    pub state_bytes: usize,
    pub deployment_sha256: String,
    pub call_sha256: String,
    pub second_call_sha256: String,
}
