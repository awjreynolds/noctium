use crate::plan::Input;
use crate::{ScalarType, scalars};
use anyhow::{Result, anyhow, bail, ensure};
use serde_json::Value as Json;
use std::collections::BTreeSet;

pub(crate) fn validate_circuit_input_byte_scope(input: &Input) -> Result<()> {
    ensure!(
        matches!(input.visibility.as_str(), "public" | "private"),
        "unsupported input visibility"
    );
    let ty = ScalarType::parse(&input.ty)?;
    ensure!(
        ty.bytes_length()
            .is_none_or(|length| length <= scalars::MAX_PACKED_INPUT_LENGTH),
        "fixed byte input exceeds the native input limit"
    );
    Ok(())
}
pub(crate) fn call_byte_input_fields(
    name: &str,
    length: usize,
) -> impl Iterator<Item = (String, u64)> + '_ {
    let chunks = length.div_ceil(31);
    (0..chunks).map(move |index| {
        let width = (length - (chunks - 1 - index) * 31).min(31);
        (format!("{name}_call_chunk_{index}"), (width * 8) as u64)
    })
}

pub(crate) fn call_input_header(
    inputs: &[Input],
    call_inputs: &[String],
) -> Result<Vec<(String, Json)>> {
    ensure!(call_inputs.len() <= 256, "too many native call inputs");
    let native = Json::String("Scalar<BLS12-381>".into());
    let mut names = BTreeSet::new();
    let mut header = Vec::new();
    let mut field_count = 0;
    for name in call_inputs {
        ensure!(
            !name.is_empty() && names.insert(name.as_str()),
            "invalid native call input list"
        );
        let input = inputs
            .iter()
            .find(|input| input.name == *name)
            .ok_or_else(|| anyhow!("native call input is not declared by the circuit"))?;
        ensure!(
            input.visibility == "private",
            "native call inputs must name private circuit inputs"
        );
        let ty = ScalarType::parse(&input.ty)?;
        field_count += ty.call_return_fields();
        ensure!(field_count <= 256, "too many native call argument fields");
        if let Some(length) = ty.bytes_length() {
            header.extend(
                call_byte_input_fields(name, length)
                    .map(|(field, _)| (format!("%input_{field}"), native.clone())),
            );
        } else {
            match ty {
                ScalarType::JubjubPoint => {
                    for axis in ["x", "y"] {
                        header.push((format!("%input_{name}_{axis}"), native.clone()));
                    }
                }
                ScalarType::Foreign(ty) => {
                    header.push((
                        format!("%input_{name}"),
                        serde_json::to_value(ty.native_type())?,
                    ));
                }
                _ => header.push((format!("%input_{name}"), native.clone())),
            }
        }
    }
    ensure!(
        header
            .iter()
            .map(|(name, _)| name)
            .collect::<BTreeSet<_>>()
            .len()
            == header.len(),
        "native call argument projections collide"
    );
    Ok(header)
}

pub(crate) fn validate_call_input_header_json(
    expected: &[(String, Json)],
    circuit: &Json,
) -> Result<()> {
    let inputs = match circuit.get("inputs") {
        Some(Json::Array(inputs)) => inputs.as_slice(),
        None if expected.is_empty() => &[],
        _ => bail!("invalid native circuit input header"),
    };
    ensure!(
        inputs.len() == expected.len(),
        "native circuit input header mismatch"
    );
    for (header, (name, ty)) in inputs.iter().zip(expected) {
        let object = header
            .as_object()
            .ok_or_else(|| anyhow!("invalid native circuit input header"))?;
        ensure!(
            object.len() == 2
                && object.get("name").and_then(Json::as_str) == Some(name.as_str())
                && object.get("type") == Some(ty),
            "native circuit inputs do not match declared call inputs"
        );
    }
    Ok(())
}

pub(crate) fn call_input_names(metadata: &Json) -> Result<Vec<String>> {
    match metadata.get("callInputs") {
        None => Ok(Vec::new()),
        Some(Json::Array(inputs)) if inputs.len() <= 256 => inputs
            .iter()
            .map(|input| {
                input
                    .as_str()
                    .map(str::to_owned)
                    .ok_or_else(|| anyhow!("native call input name must be a string"))
            })
            .collect(),
        _ => bail!("invalid native call input list"),
    }
}

pub(crate) fn validate_call_inputs_json(plan: &Json, circuit: &Json) -> Result<()> {
    let call_inputs = call_input_names(plan)?;
    let inputs = plan
        .get("circuit")
        .and_then(|value| value.get("inputs"))
        .and_then(Json::as_array)
        .ok_or_else(|| anyhow!("invalid plan circuit inputs"))?
        .iter()
        .map(|input| {
            Ok(Input {
                name: input
                    .get("name")
                    .and_then(Json::as_str)
                    .ok_or_else(|| anyhow!("invalid plan input name"))?
                    .to_owned(),
                ty: input
                    .get("type")
                    .and_then(Json::as_str)
                    .ok_or_else(|| anyhow!("invalid plan input type"))?
                    .to_owned(),
                visibility: input
                    .get("visibility")
                    .and_then(Json::as_str)
                    .ok_or_else(|| anyhow!("invalid plan input visibility"))?
                    .to_owned(),
            })
        })
        .collect::<Result<Vec<_>>>()?;
    for input in &inputs {
        validate_circuit_input_byte_scope(input)?;
    }
    validate_call_input_header_json(&call_input_header(&inputs, &call_inputs)?, circuit)
}
