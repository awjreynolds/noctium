use crate::expression::Expr;
use crate::expression::infer::{Types, infer};
use crate::plan::Plan;
use crate::plan::continuation::Field;
use crate::{ScalarType, Value};
use anyhow::{Context, Result, bail, ensure};
use serde_json::Value as Json;
use std::collections::BTreeMap;

fn expected(fields: &[Field]) -> String {
    let names: Vec<_> = fields.iter().map(|field| field.name.as_str()).collect();
    format!("Expected fields: {}", names.join(", "))
}

pub(super) fn check_plain(group: &str, fields: &[Field]) -> Result<()> {
    for field in fields {
        if let Some(nominal) = &field.nominal {
            bail!(
                "argument '{group}', field '{}' has nominal type '{nominal}' instead of {}. {}",
                field.name,
                field.ty,
                expected(fields)
            );
        }
    }
    Ok(())
}

pub(super) fn select<'a, T>(
    group: &str,
    fields: &[Field],
    members: &'a [(String, T)],
) -> Result<Vec<&'a T>> {
    for (index, (name, _)) in members.iter().enumerate() {
        ensure!(
            fields.iter().any(|field| field.name == *name),
            "argument '{group}' has unknown field '{name}'. {}",
            expected(fields)
        );
        ensure!(
            members[..index].iter().all(|(earlier, _)| earlier != name),
            "argument '{group}' repeats field '{name}'. {}",
            expected(fields)
        );
    }
    fields
        .iter()
        .map(|field| {
            members
                .iter()
                .find(|(name, _)| *name == field.name)
                .map(|(_, value)| value)
                .with_context(|| {
                    format!(
                        "argument '{group}' misses field '{}'. {}",
                        field.name,
                        expected(fields)
                    )
                })
        })
        .collect()
}

pub(super) fn select_typed<'a>(
    group: &str,
    fields: &[Field],
    members: &'a [(String, Value)],
) -> Result<Vec<&'a Value>> {
    let values = select(group, fields, members)?;
    for (field, value) in fields.iter().zip(&values) {
        let ty = ScalarType::parse(&field.ty)?;
        ensure!(
            matches!(
                ty,
                ScalarType::Native | ScalarType::Bool | ScalarType::UInt(_)
            ) && value.scalar_type() == ty
                && value.validate().is_ok(),
            "argument '{group}', field '{}' requires a scalar value of type {}. {}",
            field.name,
            field.ty,
            expected(fields)
        );
    }
    Ok(values)
}

pub(super) fn check_expression_types(
    group: &str,
    fields: &[Field],
    members: &[(String, Expr)],
    types: &Types,
) -> Result<()> {
    for (field, value) in fields.iter().zip(select(group, fields, members)?) {
        let found = infer(value, types).with_context(|| {
            format!(
                "argument '{group}', field '{}' has no valid type. {}",
                field.name,
                expected(fields)
            )
        })?;
        ensure!(
            found == ScalarType::parse(&field.ty)?,
            "argument '{group}', field '{}' requires a scalar value of type {}. {}",
            field.name,
            field.ty,
            expected(fields)
        );
    }
    Ok(())
}

pub(super) fn refuse_record(plan: &Plan) -> Result<()> {
    if let Some(view) = plan.call_input_views.first() {
        let names: Vec<_> = view
            .fields
            .iter()
            .map(|field| field.name.as_str())
            .collect();
        bail!(
            "the callee takes argument '{}' as one record, not scalar arguments. Expected fields: {}",
            view.name,
            names.join(", ")
        );
    }
    Ok(())
}

fn declared(plan: &Plan, group: &str) -> Result<Vec<Field>> {
    let [view] = plan.call_input_views.as_slice() else {
        bail!("the callee does not take argument '{group}' as its one record");
    };
    ensure!(
        view.fields
            .iter()
            .map(|field| &field.name)
            .eq(&plan.call_inputs),
        "the callee does not take argument '{group}' as its one record"
    );
    view.fields
        .iter()
        .map(|field| {
            let name = field
                .name
                .strip_prefix(view.name.as_str())
                .and_then(|path| path.strip_prefix('.'))
                .filter(|name| !name.is_empty() && !name.contains('.'))
                .with_context(|| {
                    format!("the callee takes argument '{group}' as a nested record")
                })?;
            Ok(Field {
                name: name.to_owned(),
                nominal: None,
                ty: field.ty.clone(),
            })
        })
        .collect()
}

pub(super) fn bind(
    plan: &Plan,
    group: &str,
    layout: &[Field],
    members: &[(String, Value)],
) -> Result<BTreeMap<String, Json>> {
    let fields = declared(plan, group)?;
    let values = select_typed(group, &fields, members)?;
    ensure!(
        layout.len() == fields.len()
            && layout
                .iter()
                .zip(&fields)
                .all(|(caller, callee)| caller.name == callee.name && caller.ty == callee.ty),
        "argument '{group}' differs from the callee in field order or type. {}",
        expected(&fields)
    );
    plan.call_inputs
        .iter()
        .zip(fields.iter().zip(values))
        .map(|(name, (field, value))| {
            let input = plan
                .circuit
                .inputs
                .iter()
                .find(|input| input.name == *name)
                .with_context(|| {
                    format!(
                        "argument '{group}', field '{}' has no callee input. {}",
                        field.name,
                        expected(&fields)
                    )
                })?;
            ensure!(
                input.visibility == "private"
                    && (input.ty == field.ty || input.ty == "Native"),
                "argument '{group}', field '{}' needs a private callee input of type {} or Native. {}",
                field.name,
                field.ty,
                expected(&fields)
            );
            let slot = value.cast(&ScalarType::parse(&input.ty)?)?;
            ensure!(
                slot.cast(&value.scalar_type())? == *value,
                "argument '{group}' does not fit callee input '{name}'"
            );
            Ok((name.clone(), slot.public_json()))
        })
        .collect()
}

#[cfg(test)]
mod tests;
