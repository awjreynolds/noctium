use crate::host::private_json::wipe_json;
use serde::Deserialize;
use serde_json::Value as Json;

#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Response {
    pub abi_version: u32,
    pub request_id: u64,
    pub operation: String,
    pub capability: String,
    pub schema: String,
    pub value: Json,
}
impl Drop for Response {
    fn drop(&mut self) {
        wipe_json(&mut self.value);
    }
}
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct TypedResponse {
    pub protocol_version: u32,
    pub request_id: String,
    pub attempt_id: String,
    pub outcome: String,
    pub operation: String,
    pub capability: String,
    pub schema: String,
    #[serde(default, deserialize_with = "present_json")]
    pub value: Option<Json>,
    pub error: Option<TypedProviderError>,
}
fn present_json<'de, D>(deserializer: D) -> std::result::Result<Option<Json>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    Json::deserialize(deserializer).map(Some)
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TypedProviderError {
    pub code: String,
}
impl Drop for TypedResponse {
    fn drop(&mut self) {
        if let Some(value) = &mut self.value {
            wipe_json(value);
        }
    }
}
