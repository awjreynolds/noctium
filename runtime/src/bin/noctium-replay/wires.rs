use super::Tape;
use anyhow::{Result, ensure};
use noctium_runtime::{Input, ScalarType};

fn chunk_widths(length: usize) -> Vec<usize> {
    let count = length.div_ceil(31);
    let mut widths = vec![31; count];
    if let Some(high) = widths.first_mut() {
        *high = length - 31 * (count - 1);
    }
    widths
}

pub(super) fn names(name: &str, ty: &ScalarType, tape: Tape) -> Vec<String> {
    let Some(length) = ty.bytes_length() else {
        return match ty {
            ScalarType::JubjubPoint => vec![format!("{name}_x"), format!("{name}_y")],
            _ => vec![name.into()],
        };
    };
    let chunks = 0..length.div_ceil(31);
    if tape == Tape::Argument {
        return chunks
            .map(|index| format!("{name}_call_chunk_{index}"))
            .collect();
    }
    let bytes = (0..length).map(|index| format!("{name}_byte_{index}"));
    let packed = chunks.map(|index| format!("_noctium_bytes_{name}_{index}"));
    let mut names: Vec<_> = bytes.chain(packed).collect();
    if length == 32 {
        names.extend(["high", "low31"].map(|part| format!("_noctium_bytes32_{name}_{part}")));
    }
    names
}

pub(super) fn owner<'a>(inputs: &'a [Input], wire: &str, tape: Tape) -> Result<Option<&'a Input>> {
    let mut found = None;
    for input in inputs {
        let ty = ScalarType::parse(&input.ty)?;
        if names(&input.name, &ty, tape)
            .iter()
            .any(|name| name == wire)
        {
            ensure!(
                found.replace(input).is_none(),
                "two inputs own wire '{wire}'"
            );
        }
    }
    Ok(found)
}

pub(super) fn byte_widths(name: &str, length: usize, count: usize) -> Result<Vec<usize>> {
    if count == length {
        return Ok(vec![1; count]);
    }
    let widths = chunk_widths(length);
    ensure!(
        widths.len() == count,
        "'{name}' has {count} wires for {length} bytes"
    );
    Ok(widths)
}

pub(super) fn has_one_value(ty: &ScalarType) -> bool {
    match ty {
        ScalarType::UInt(maximum) => *maximum == 0u8.into(),
        _ => ty.bytes_length() == Some(0),
    }
}

#[cfg(test)]
#[path = "wires_tests.rs"]
mod tests;
