use anyhow::{Context, Result, anyhow, ensure};
use serde_json::Value as Json;

pub(super) fn assertion_shape(v: &Json) -> Result<Option<AuthoredAssertionFailure>> {
    let object = v
        .as_object()
        .ok_or_else(|| anyhow!("invalid control descriptor"))?;
    ensure!(
        ["tag", "condition"]
            .iter()
            .all(|key| object.contains_key(*key))
            && object
                .keys()
                .all(|key| ["tag", "condition", "message", "span"].contains(&key.as_str())),
        "invalid control fields"
    );
    let span = object
        .get("span")
        .cloned()
        .map(serde_json::from_value)
        .transpose()
        .context("invalid control span")?;
    object
        .get("message")
        .map(|value| {
            let message = value
                .as_str()
                .context("invalid control assertion message")?
                .to_owned();
            Ok(AuthoredAssertionFailure { message, span })
        })
        .transpose()
}

#[derive(Clone, Debug)]
pub(super) struct AuthoredAssertionFailure {
    pub(super) message: String,
    pub(super) span: Option<crate::compiler_record::AssertionSpan>,
}
impl std::fmt::Display for AuthoredAssertionFailure {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.message)
    }
}
impl std::error::Error for AuthoredAssertionFailure {}
