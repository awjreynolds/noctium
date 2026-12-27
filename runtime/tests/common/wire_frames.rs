use serde_json::Value;

pub fn wire_frames(name: &str) -> anyhow::Result<(Vec<u8>, Vec<Vec<u8>>)> {
    let document: Value = serde_json::from_str(include_str!("../../../tests/wire-frames.json"))?;
    let accepted: Vec<u8> = serde_json::from_value(document[name]["bytes"].clone())?;
    let padding: usize = serde_json::from_value(document[name]["padding"].clone())?;
    let mut padded = Vec::with_capacity(padding);
    for offset in accepted.len() - padding..accepted.len() {
        let mut frame = accepted.clone();
        frame[offset] = 200;
        padded.push(frame);
    }
    Ok((accepted, padded))
}
