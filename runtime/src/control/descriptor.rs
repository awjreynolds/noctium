use super::limits::{MAX_BYTES, MAX_JSON_VALUES};
use anyhow::{Result, anyhow, ensure};
use serde_json::Value as Json;

pub(super) fn text<'a>(v: &'a Json, key: &str) -> Result<&'a str> {
    v.get(key)
        .and_then(Json::as_str)
        .ok_or_else(|| anyhow!("invalid control descriptor"))
}
pub(super) fn field<'a>(v: &'a Json, key: &str) -> Result<&'a Json> {
    v.get(key)
        .ok_or_else(|| anyhow!("invalid control descriptor"))
}
pub(super) fn list<'a>(v: &'a Json, key: &str) -> Result<&'a Vec<Json>> {
    field(v, key)?
        .as_array()
        .ok_or_else(|| anyhow!("invalid control descriptor"))
}
pub(super) fn shape(v: &Json, required: &[&str], span: bool) -> Result<()> {
    let object = v
        .as_object()
        .ok_or_else(|| anyhow!("invalid control descriptor"))?;
    ensure!(
        required.iter().all(|k| object.contains_key(*k))
            && object
                .keys()
                .all(|k| required.contains(&k.as_str()) || (span && k == "span")),
        "invalid control fields"
    );
    if let Some(s) = object.get("span") {
        ensure!(s.is_object(), "invalid control span");
    }
    Ok(())
}

pub(super) fn name(value: &str) -> Result<String> {
    ensure!(
        !value.is_empty() && value.len() <= 1024 && !value.chars().any(char::is_control),
        "invalid control identifier"
    );
    Ok(value.into())
}
pub(super) fn host_identifier(value: &str) -> bool {
    !value.is_empty()
        && value.len() <= 128
        && value
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"_-.:".contains(&b))
}
pub(super) fn host_key(value: &str) -> bool {
    !value.is_empty()
        && value.len() <= 128
        && value
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"_-/.:".contains(&b))
        && !value.starts_with('/')
        && !value.ends_with('/')
        && value
            .split('/')
            .all(|s| !s.is_empty() && s != "." && s != "..")
}

pub(super) fn canonical_index(text: &str) -> Result<usize> {
    ensure!(
        !text.is_empty()
            && text.bytes().all(|byte| byte.is_ascii_digit())
            && (text == "0" || !text.starts_with('0')),
        "noncanonical control index"
    );
    text.parse::<usize>()
        .map_err(|_| anyhow!("control index out of range"))
}
pub(super) fn canonical_u64(text: &str) -> Result<u64> {
    ensure!(
        !text.is_empty()
            && text.bytes().all(|byte| byte.is_ascii_digit())
            && (text == "0" || !text.starts_with('0')),
        "noncanonical control request id"
    );
    text.parse::<u64>()
        .map_err(|_| anyhow!("control request id out of range"))
}

pub(super) fn raw_preflight(value: &Json) -> Result<()> {
    let mut work = vec![(value, 0usize)];
    let mut nodes = 0usize;
    let mut string_bytes = 0usize;
    while let Some((value, depth)) = work.pop() {
        nodes += 1;
        ensure!(
            nodes <= MAX_JSON_VALUES && depth <= 256,
            "control JSON resource limit"
        );
        match value {
            Json::Array(values) => {
                ensure!(
                    work.len() + values.len() <= MAX_JSON_VALUES,
                    "control JSON resource limit"
                );
                work.extend(values.iter().map(|v| (v, depth + 1)));
            }
            Json::Object(values) => {
                ensure!(
                    work.len() + values.len() <= MAX_JSON_VALUES,
                    "control JSON resource limit"
                );
                for (key, value) in values {
                    string_bytes = string_bytes.saturating_add(key.len());
                    work.push((value, depth + 1));
                }
            }
            Json::String(s) => string_bytes = string_bytes.saturating_add(s.len()),
            _ => {}
        }
        ensure!(string_bytes <= MAX_BYTES, "control JSON byte limit");
    }
    Ok(())
}
