use super::error::{Error, Result, check};
use serde_json::Value as Json;
use serialize::{Deserializable, Serializable, Tagged, tagged_deserialize};

pub(super) fn hex_bytes(value: &Json) -> Result<Vec<u8>> {
    hex::decode(
        value
            .as_str()
            .ok_or(Error::Response)?
            .strip_prefix("0x")
            .unwrap_or(value.as_str().ok_or(Error::Response)?),
    )
    .map_err(|_| Error::Response)
}
pub(super) fn hash_text(value: &Json) -> Result<String> {
    let bytes = hex_bytes(value)?;
    check(bytes.len() == 32, Error::Response)?;
    Ok(hex::encode(bytes))
}

pub(super) fn native_decode<T: Deserializable + Tagged>(bytes: &[u8]) -> Result<T> {
    tagged_deserialize(bytes).map_err(|_| Error::State)
}
pub(super) fn native_bytes<T: Serializable>(value: &T) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    Serializable::serialize(value, &mut bytes).map_err(|_| Error::State)?;
    Ok(bytes)
}
