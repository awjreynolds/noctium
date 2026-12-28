use super::*;

pub(super) fn decode<T: Deserializable + Tagged>(data: &[u8]) -> Result<T> {
    let mut reader = data;
    let value = tagged_deserialize(&mut reader).map_err(|_| Error::InvalidArtifacts)?;
    if !reader.is_empty() {
        return Err(Error::InvalidArtifacts);
    }
    Ok(value)
}
pub(super) fn encode<T: Serializable + Tagged>(value: &T) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    tagged_serialize(value, &mut bytes).map_err(|_| Error::Attachment)?;
    Ok(bytes)
}
