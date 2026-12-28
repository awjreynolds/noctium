use crate::plan::{Plan, StateDecl};
use crate::primitives::{Db, field_value};
use crate::root_layout::{SEGMENT, split_root};
use anyhow::{Context, Result, bail, ensure};
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::Value as Json;
use storage::arena::Sp;
use transient_crypto::curve::Fr;

pub(crate) const OPAQUE_BYTES_CODEC: &str = "suffix-01-v1";
pub(crate) const BINARY_KEY_CODEC: &str = "compact-key-v1";

pub(crate) fn binary_key_schema(schema: &Json) -> bool {
    if let Some(tree) = schema.get("tree") {
        return binary_key_schema(tree);
    }
    if let Some(set) = schema.get("set") {
        return json_uses_opaque_bytes(set);
    }
    schema.get("map").and_then(Json::as_array).is_some_and(|parts|
        matches!(parts.as_slice(), [key, value] if json_uses_opaque_bytes(key) || binary_key_schema(value)))
}

fn binary_value_schema(schema: &Json) -> bool {
    if let Some(tree) = schema.get("tree") {
        return binary_value_schema(tree);
    }
    if let Some(parts) = schema.get("map").and_then(Json::as_array) {
        return parts.get(1).is_some_and(binary_value_schema);
    }
    schema.get("set").is_none() && json_uses_opaque_bytes(schema)
}

pub(crate) fn codec_marker_cell(codec: Option<&str>) -> StateValue<Db> {
    if codec == Some(BINARY_KEY_CODEC) {
        StateValue::Cell(Sp::new(field_value(Fr::from(0x4e4f435449554d02u64))))
    } else {
        opaque_bytes_marker_cell()
    }
}

const OPAQUE_BYTES_STATE_MARKER: u64 = 0x4e4f435449554d01;

pub(crate) fn opaque_bytes_marker_cell() -> StateValue<Db> {
    StateValue::Cell(Sp::new(field_value(Fr::from(OPAQUE_BYTES_STATE_MARKER))))
}

pub(crate) fn validate_opaque_bytes_state(
    marker: Option<&str>,
    stored: bool,
    declared_slots: usize,
    state: &ChargedState<Db>,
) -> Result<()> {
    if !stored && marker.is_none() {
        return Ok(());
    }
    ensure!(
        matches!(marker, Some(OPAQUE_BYTES_CODEC | BINARY_KEY_CODEC)),
        "unsupported opaque byte codec"
    );
    if !stored {
        split_root(state.get_ref(), declared_slots)
            .context("opaque byte input-only state shape mismatch")?;
        return Ok(());
    }
    let StateValue::Array(root) = state.get_ref() else {
        bail!("opaque byte state requires a root array")
    };
    ensure!(
        declared_slots < SEGMENT,
        "opaque byte state exceeds its root limit"
    );
    ensure!(
        root.len() == declared_slots + 1,
        "opaque byte state lacks codec marker"
    );
    {
        ensure!(
            root.get(declared_slots) == Some(&codec_marker_cell(marker)),
            "opaque byte state codec marker mismatch"
        );
        Ok(())
    }
}

/// Validate OpaqueBytes state through the Plan that selected its layout.
pub(crate) fn validate_declared_opaque_bytes_state(
    plan: &Plan,
    state: &ChargedState<Db>,
) -> Result<()> {
    validate_opaque_bytes_codec(plan)?;
    validate_opaque_bytes_state(
        plan.opaque_bytes_codec.as_deref(),
        stored_opaque_bytes(&plan.state),
        plan.state.len(),
        state,
    )?;
    Ok(())
}

/// The number of root entries: the declared fields and the sidecar of opaque bytes.
pub(crate) fn root_entries(plan: &Plan) -> usize {
    plan.state.len() + usize::from(stored_opaque_bytes(&plan.state))
}

pub(crate) fn stored_opaque_bytes(state: &[StateDecl]) -> bool {
    state.iter().any(|decl| json_uses_opaque_bytes(&decl.kind))
}

pub(crate) fn json_uses_opaque_bytes(value: &Json) -> bool {
    match value {
        Json::String(name) => name == "OpaqueBytes",
        Json::Array(items) => items.iter().any(json_uses_opaque_bytes),
        Json::Object(fields) => fields.iter().any(|(name, item)| {
            (name == "opaqueBytes" && item == &Json::Bool(true)) || json_uses_opaque_bytes(item)
        }),
        _ => false,
    }
}

pub(crate) fn validate_opaque_bytes_codec_marker(marker: Option<&str>, uses: bool) -> Result<()> {
    ensure!(
        marker.is_none_or(|value| value == OPAQUE_BYTES_CODEC),
        "unsupported opaque byte codec"
    );
    ensure!(
        !uses || marker == Some(OPAQUE_BYTES_CODEC),
        "opaque byte plan lacks codec marker"
    );
    Ok(())
}

pub(crate) fn validate_opaque_bytes_codec(plan: &Plan) -> Result<()> {
    if plan.state.iter().any(|decl| binary_key_schema(&decl.kind)) {
        ensure!(
            plan.opaque_bytes_codec.as_deref() == Some(BINARY_KEY_CODEC),
            "binary key requires compact-key-v1"
        );
        ensure!(
            !plan
                .state
                .iter()
                .any(|decl| binary_value_schema(&decl.kind)),
            "binary key and suffix-coded value storage cannot share a plan"
        );
        return Ok(());
    }
    let uses = stored_opaque_bytes(&plan.state)
        || plan
            .circuit
            .inputs
            .iter()
            .any(|input| input.ty == "OpaqueBytes")
        || plan
            .circuit
            .outputs
            .iter()
            .any(|output| output.ty == "OpaqueBytes")
        || plan.reads.iter().any(|read| {
            read.ty == "OpaqueBytes" || read.schema.as_ref().is_some_and(json_uses_opaque_bytes)
        })
        || plan.returns.iter().any(|output| output.ty == "OpaqueBytes")
        || plan
            .return_views
            .iter()
            .any(|view| json_uses_opaque_bytes(&view.schema));
    validate_opaque_bytes_codec_marker(plan.opaque_bytes_codec.as_deref(), uses)?;
    ensure!(
        uses == plan.opaque_bytes_codec.is_some(),
        "opaque byte codec marker mismatch"
    );
    Ok(())
}
