use super::limits::{MAX_BYTES, MAX_NODES};
use super::operations::{WireOperation, evaluate_operation, scalar_wire_operation, wire_width};
use crate::{ScalarType, Value, scalars, value::input_value};
use anyhow::{Result, bail, ensure};
use serde::Deserialize;
use serde_json::Value as Json;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    tokens: Vec<String>,
    length: usize,
    data: Data,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
enum Data {
    Serialize(Vec<Json>),
    Deserialize(Vec<u8>),
}

fn apply(op: WireOperation, token: &str, length: usize, value: Value) -> Result<Value> {
    let operation = scalar_wire_operation(op, &format!("{token}:{length}"), 1)?;
    evaluate_operation(operation, vec![value])
}

fn bytes(value: Value) -> Result<Vec<u8>> {
    match value {
        Value::Bytes(bytes) => Ok(bytes),
        _ => bail!("expected wire bytes"),
    }
}

pub fn contract_value_wire(request: &str) -> Result<String> {
    ensure!(request.len() <= MAX_BYTES, "wire request too large");
    let Request {
        tokens,
        length,
        data,
    } = serde_json::from_str(request)?;
    ensure!(
        tokens.len() <= MAX_NODES && length <= scalars::MAX_BYTE_OPERATION_LENGTH,
        "wire limit"
    );
    let mut width = 0;
    let mut fields = Vec::new();
    for token in &tokens {
        let ty = ScalarType::parse(token)?;
        ensure!(
            matches!(ty, ScalarType::Bool | ScalarType::UInt(_))
                || (tokens.len() == 1
                    && matches!(
                        ty,
                        ScalarType::Native | ScalarType::Bytes32 | ScalarType::Bytes(_)
                    )),
            "unsupported generated type"
        );
        let size = wire_width(&ty)?;
        width += size;
        ensure!(width <= length, "short wire frame");
        fields.push((token, size));
    }
    let envelope = format!("Bytes<{width}>");
    match data {
        Data::Serialize(values) => {
            ensure!(values.len() == fields.len(), "wrong field count");
            let mut payload = Vec::with_capacity(width);
            for ((token, size), raw) in fields.into_iter().zip(values) {
                payload.extend(bytes(apply(
                    WireOperation::Encode,
                    token,
                    size,
                    input_value(token, &raw)?,
                )?)?);
            }
            let frame = apply(
                WireOperation::Serialize,
                &envelope,
                length,
                Value::Bytes(payload),
            )?;
            Ok(serde_json::to_string(&bytes(frame)?)?)
        }
        Data::Deserialize(frame) => {
            ensure!(frame.len() == length, "wrong wire length");
            let payload = bytes(apply(
                WireOperation::Deserialize,
                &envelope,
                length,
                Value::Bytes(frame),
            )?)?;
            let mut rest = payload.as_slice();
            let mut values = Vec::new();
            for (token, size) in fields {
                let (field, tail) = rest.split_at(size);
                values.push(
                    apply(
                        WireOperation::Decode,
                        token,
                        size,
                        Value::Bytes(field.to_vec()),
                    )?
                    .public_json(),
                );
                rest = tail;
            }
            Ok(serde_json::to_string(&values)?)
        }
    }
}
