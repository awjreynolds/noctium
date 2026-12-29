use super::{Fields, Json, label, rows};
use anyhow::{Context, Result, bail, ensure};
use noctium_runtime::witness::{Registry, Type};

pub(super) fn registry(binding: &Json) -> Result<Registry> {
    let mut registry = Registry::default();
    for row in rows(binding, "types")? {
        let token = format!("Aggregate:{}", label(row, "id")?);
        registry.register_json(&token, &serde_json::to_vec(&row["schema"])?)?;
    }
    Ok(registry)
}

pub(super) fn assemble(
    registry: &Registry,
    row: &Json,
    token: &str,
    inputs: &Fields,
) -> Result<Json> {
    let slots = rows(row, "inputs")?;
    let types = registry.leaf_types(token)?;
    ensure!(slots.len() == types.len(), "private result width");
    let leaves = slots
        .iter()
        .zip(types)
        .map(|(slot, ty)| {
            let value = inputs
                .get(slot.as_str().context("witness slot")?)
                .context("missing witness leaf")?;
            if ty == "Bool" && value.is_string() {
                return match value.as_str() {
                    Some("0") => Ok(Json::Bool(false)),
                    Some("1") => Ok(Json::Bool(true)),
                    _ => bail!("invalid boolean leaf"),
                };
            }
            Ok(value.clone())
        })
        .collect::<Result<Vec<_>>>()?;
    match Type::parse(token, registry)? {
        Type::Aggregate(_) => registry.from_leaves(token, &leaves),
        Type::Scalar(_) => leaves.into_iter().next().context("missing scalar"),
        Type::Unit => bail!("unsupported unit witness"),
    }
}
