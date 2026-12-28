mod bytes;
mod curves;
mod fab;

use crate::{ScalarType, Value};
use anyhow::{Result, ensure};
pub(super) use bytes::{WireOperation, bytes_operation, scalar_wire_operation, wire_width};
pub(super) use curves::curve_operation;
pub(super) use fab::{
    FabArgumentKind, aggregate_bytes_value, fab_digest_operation, fab_hash_to_curve_operation,
    fab_scalar_type,
};
use std::collections::BTreeMap;

pub(super) fn boolean_operation(
    operation: BooleanOperation,
) -> (Vec<ScalarType>, ScalarType, crate::Expr) {
    let argument = |index: usize| {
        Box::new(crate::Expr::Reference {
            name: index.to_string(),
        })
    };
    let left = argument(0);
    let right = argument(1);
    let expression = match operation {
        BooleanOperation::And => crate::Expr::BoolAnd { left, right },
        BooleanOperation::Or => crate::Expr::BoolOr { left, right },
        BooleanOperation::Xor => crate::Expr::BoolXor { left, right },
    };
    (
        vec![ScalarType::Bool, ScalarType::Bool],
        ScalarType::Bool,
        expression,
    )
}

pub(super) fn evaluate_operation(
    (parameters, result, expression): (Vec<ScalarType>, ScalarType, crate::Expr),
    values: Vec<Value>,
) -> Result<Value> {
    ensure!(
        values.len() == parameters.len(),
        "control operation argument count"
    );
    if let crate::Expr::TransientHash {
        values: expressions,
    } = &expression
        && parameters.first() != Some(&ScalarType::JubjubPoint)
    {
        ensure!(
            result == ScalarType::Native
                && parameters == vec![ScalarType::Native; values.len()]
                && expressions.len() == values.len()
                && values.len() <= crate::MAX_TRANSIENT_HASH_FIELDS,
            "control transientHashNativeVector type"
        );
        let fields = values
            .iter()
            .map(crate::Value::field)
            .collect::<Result<Vec<_>>>()?;
        return Ok(Value::Native(transient_crypto::hash::transient_hash(
            &fields,
        )));
    }
    let env = values
        .into_iter()
        .zip(parameters)
        .enumerate()
        .map(|(index, (value, ty))| Ok((index.to_string(), value.cast(&ty)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let value = crate::evaluate(&expression, &env)?;
    ensure!(
        value.scalar_type() == result,
        "control operation result type"
    );
    Ok(value)
}

#[derive(Clone, Copy)]
pub(super) enum BooleanOperation {
    And,
    Or,
    Xor,
}
