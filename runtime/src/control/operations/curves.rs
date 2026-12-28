use crate::ScalarType;
use anyhow::{Result, anyhow, bail, ensure};

pub(in crate::control) fn curve_operation(
    operation: &str,
) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    use ScalarType::{JubjubPoint, JubjubScalar, Native};
    let argument = |index: usize| {
        Box::new(crate::Expr::Reference {
            name: index.to_string(),
        })
    };
    if operation.starts_with("foreignUnary:") || operation.starts_with("foreignBinary:") {
        let count = if operation.starts_with("foreignUnary:") {
            1
        } else {
            2
        };
        return foreign_curve_operation(operation, count);
    }
    if let Some(encoded_arity) = operation.strip_prefix("transientHashNativeVector:") {
        let arity = canonical_transient_hash_arity(encoded_arity)?;
        return Ok((
            vec![Native; arity],
            Native,
            crate::Expr::TransientHash {
                values: (0..arity)
                    .map(|index| crate::TransientHashOperand::Expression(*argument(index)))
                    .collect(),
            },
        ));
    }
    if let Some(encoded_arity) = operation.strip_prefix("hashToCurve:") {
        let arity = canonical_hash_to_curve_arity(encoded_arity)?;
        return Ok((
            vec![Native; arity],
            JubjubPoint,
            crate::Expr::HashToCurve {
                values: (0..arity).map(|index| *argument(index)).collect(),
            },
        ));
    }
    Ok(match operation {
        "jubjubScalarFromNative" => (
            vec![Native],
            JubjubScalar,
            crate::Expr::JubjubScalarFromNative { value: argument(0) },
        ),
        "jubjubScalarToNative" => (
            vec![JubjubScalar],
            Native,
            crate::Expr::JubjubScalarToNative { value: argument(0) },
        ),
        "jubjubMulGenerator" => (
            vec![JubjubScalar],
            JubjubPoint,
            crate::Expr::JubjubMulGenerator {
                scalar: argument(0),
            },
        ),
        "jubjubMul" => (
            vec![JubjubPoint, JubjubScalar],
            JubjubPoint,
            crate::Expr::JubjubMul {
                point: argument(0),
                scalar: argument(1),
            },
        ),
        "jubjubAdd" => (
            vec![JubjubPoint, JubjubPoint],
            JubjubPoint,
            crate::Expr::JubjubAdd {
                left: argument(0),
                right: argument(1),
            },
        ),
        "jubjubNeg" => (
            vec![JubjubPoint],
            JubjubPoint,
            crate::Expr::JubjubNeg { point: argument(0) },
        ),
        "jubjubX" | "jubjubY" => (
            vec![JubjubPoint],
            Native,
            crate::Expr::JubjubCoordinate {
                point: argument(0),
                index: usize::from(operation == "jubjubY"),
            },
        ),
        "jubjubFromCoordinates" => (
            vec![Native, Native],
            JubjubPoint,
            crate::Expr::JubjubFromCoordinates {
                x: argument(0),
                y: argument(1),
            },
        ),
        _ => bail!("unsupported control curve operation"),
    })
}

fn foreign_curve_operation(
    operation: &str,
    count: usize,
) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    use crate::foreign::{ForeignBinaryOp, ForeignType, ForeignUnaryOp};
    let argument = |index: usize| {
        Box::new(crate::Expr::Reference {
            name: index.to_string(),
        })
    };
    if let Some(encoded) = operation.strip_prefix("foreignUnary:") {
        let fields = encoded.split(':').collect::<Vec<_>>();
        ensure!(
            fields.len() == 2 && count == 1,
            "foreign unary operation encoding"
        );
        let op = ForeignUnaryOp::parse(fields[0])?;
        let input = ForeignType::parse_source_name(fields[1])?;
        ensure!(
            operation == format!("foreignUnary:{}:{}", fields[0], input.source_name()),
            "noncanonical foreign unary operation"
        );
        let output = input.unary_result(op)?;
        return Ok((
            vec![ScalarType::Foreign(input)],
            ScalarType::Foreign(output),
            crate::Expr::ForeignUnary {
                operation: fields[0].to_owned(),
                value: argument(0),
            },
        ));
    }
    if let Some(encoded) = operation.strip_prefix("foreignBinary:") {
        let fields = encoded.split(':').collect::<Vec<_>>();
        ensure!(
            fields.len() == 3 && count == 2,
            "foreign binary operation encoding"
        );
        let op = ForeignBinaryOp::parse(fields[0])?;
        let left = ForeignType::parse_source_name(fields[1])?;
        let right = ForeignType::parse_source_name(fields[2])?;
        ensure!(
            operation
                == format!(
                    "foreignBinary:{}:{}:{}",
                    fields[0],
                    left.source_name(),
                    right.source_name()
                ),
            "noncanonical foreign binary operation"
        );
        let output = left.binary_result(op, right)?;
        return Ok((
            vec![ScalarType::Foreign(left), ScalarType::Foreign(right)],
            ScalarType::Foreign(output),
            crate::Expr::ForeignBinary {
                operation: fields[0].to_owned(),
                left: argument(0),
                right: argument(1),
            },
        ));
    }
    bail!("unsupported control foreign curve operation")
}

fn canonical_hash_to_curve_arity(text: &str) -> Result<usize> {
    ensure!(
        !text.is_empty()
            && text.bytes().all(|byte| byte.is_ascii_digit())
            && (text == "0" || !text.starts_with('0')),
        "noncanonical control hashToCurve arity"
    );
    let arity = text
        .parse::<usize>()
        .map_err(|_| anyhow!("control hashToCurve arity"))?;
    ensure!(
        arity <= crate::MAX_HASH_TO_CURVE_FIELDS,
        "control hashToCurve field limit"
    );
    Ok(arity)
}

fn canonical_transient_hash_arity(text: &str) -> Result<usize> {
    ensure!(
        !text.is_empty()
            && text.bytes().all(|byte| byte.is_ascii_digit())
            && (text == "0" || !text.starts_with('0')),
        "noncanonical control transientHashNativeVector arity"
    );
    let arity = text
        .parse::<usize>()
        .map_err(|_| anyhow!("control transientHashNativeVector arity"))?;
    ensure!(
        arity <= crate::MAX_TRANSIENT_HASH_FIELDS,
        "control transientHashNativeVector field limit"
    );
    Ok(arity)
}
