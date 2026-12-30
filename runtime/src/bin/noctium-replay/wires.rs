use super::Tape;
use anyhow::{Result, ensure};
use noctium_runtime::{Input, ScalarType};
use std::collections::BTreeSet;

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

fn mentions(value: &serde_json::Value, wire: &str) -> usize {
    match value {
        serde_json::Value::String(text) => usize::from(text == wire),
        serde_json::Value::Array(items) => items.iter().map(|item| mentions(item, wire)).sum(),
        serde_json::Value::Object(fields) => {
            fields.values().map(|field| mentions(field, wire)).sum()
        }
        _ => 0,
    }
}

fn only_masked(steps: &[serde_json::Value], at: usize, wire: &str) -> bool {
    let Some([input, choice, test, demand]) = steps.get(at..at + 4) else {
        return false;
    };
    let (masked, equal) = (&choice["output"], &test["output"]);
    let used_once_more = |name: &serde_json::Value| {
        let uses = |name| steps.iter().map(|step| mentions(step, name)).sum::<usize>();
        name.as_str().is_some_and(|name| uses(name) == 2)
    };
    choice["op"] == "cond_select"
        && choice["bit"] == input["guard"]
        && choice["a"] == wire
        && choice["b"] == "0x00"
        && test["op"] == "test_eq"
        && test["a"] == wire
        && &test["b"] == masked
        && demand["op"] == "assert"
        && &demand["cond"] == equal
        && used_once_more(masked)
        && used_once_more(equal)
}

pub(super) fn unused_reads(steps: &serde_json::Value) -> BTreeSet<String> {
    let steps = steps.as_array().map_or(&[][..], Vec::as_slice);
    let mut unused = BTreeSet::new();
    for (at, step) in steps.iter().enumerate() {
        let (true, Some(wire)) = (step["op"] == "public_input", step["output"].as_str()) else {
            continue;
        };
        let uses: usize = steps.iter().map(|step| mentions(step, wire)).sum();
        if uses == 1 || uses == 3 && only_masked(steps, at, wire) {
            unused.insert(wire.strip_prefix("%input_").unwrap_or(wire).into());
        }
    }
    unused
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
