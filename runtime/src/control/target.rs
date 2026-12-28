use super::descriptor::host_identifier;
use anyhow::{Result, ensure};
use serde::Deserialize;
use serde_json::Value as Json;

#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct InvocationTarget {
    pub contract_address: String,
    pub entrypoint: String,
}
pub(crate) struct AuthenticatedNativeTarget {
    pub context_id: u64,
    pub contract_address: String,
    pub entrypoint: String,
    pub control_plan: Json,
    pub control_plan_bytes: Vec<u8>,
    pub binding_bytes: Vec<u8>,
    pub relation: Json,
}
impl InvocationTarget {
    pub(super) fn validate(&self) -> Result<()> {
        ensure!(
            self.contract_address.len() == 64
                && self
                    .contract_address
                    .bytes()
                    .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte)),
            "invalid invocation contract address"
        );
        ensure!(
            host_identifier(&self.entrypoint),
            "invalid invocation entrypoint"
        );
        Ok(())
    }
}
