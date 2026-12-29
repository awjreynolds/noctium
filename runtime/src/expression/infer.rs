use crate::expression::{Expr, FabHashInput, OpaqueProjection, TransientHashOperand};
use crate::foreign::{ForeignBinaryOp, ForeignFamily, ForeignRole, ForeignType, ForeignUnaryOp};
use crate::plan::Plan;
use crate::scalars::{ScalarType, maximum as unsigned_maximum};
use anyhow::{Context, Result, bail, ensure};
use num_bigint::BigUint;
use std::collections::BTreeMap;

pub(crate) type Types = BTreeMap<String, ScalarType>;

pub(crate) fn declared_types(plan: &Plan, inputs: usize) -> Result<Types> {
    let mut types = Types::new();
    let mut declare = |name: &str, ty: &str| -> Result<()> {
        let ty = ScalarType::parse(ty)?;
        types.entry(name.to_owned()).or_insert(ty);
        Ok(())
    };
    for input in plan.circuit.inputs.iter().take(inputs) {
        declare(&input.name, &input.ty)?;
    }
    for output in &plan.circuit.outputs {
        declare(&output.name, &output.ty)?;
    }
    for read in &plan.reads {
        if read.schema.is_none() {
            declare(&read.name, &read.ty)?;
        }
        for part in read
            .components
            .iter()
            .chain(read.projections.iter().flatten())
        {
            declare(&part.name, &part.ty)?;
        }
    }
    Ok(types)
}

fn expect(expr: &Expr, types: &Types, expected: &ScalarType) -> Result<()> {
    let found = infer(expr, types)?;
    ensure!(
        found == *expected,
        "expression has type {found:?} instead of {expected:?}"
    );
    Ok(())
}

fn both(left: &Expr, right: &Expr, types: &Types, expected: ScalarType) -> Result<ScalarType> {
    expect(left, types, &expected)?;
    expect(right, types, &expected)?;
    Ok(expected)
}

fn same(left: &Expr, right: &Expr, types: &Types) -> Result<ScalarType> {
    let found = infer(left, types)?;
    expect(right, types, &found)?;
    Ok(found)
}

fn unsigned_operand(expr: &Expr, types: &Types) -> Result<()> {
    ensure!(
        matches!(infer(expr, types)?, ScalarType::UInt(_)),
        "expression requires an unsigned operand"
    );
    Ok(())
}

fn bytes(length: usize) -> ScalarType {
    if length == 32 {
        ScalarType::Bytes32
    } else {
        ScalarType::Bytes(length)
    }
}

fn bytes_operand(expr: &Expr, types: &Types, length: usize) -> Result<()> {
    expect(expr, types, &bytes(length))
}

fn each<'a>(
    values: impl IntoIterator<Item = &'a Expr>,
    types: &Types,
    ty: &ScalarType,
) -> Result<()> {
    values
        .into_iter()
        .try_for_each(|value| expect(value, types, ty))
}

fn fab(values: &[FabHashInput], types: &Types) -> Result<()> {
    for input in values {
        match input {
            FabHashInput::Bytes { length, value } => bytes_operand(value, types, *length)?,
            FabHashInput::Bool { value } => expect(value, types, &ScalarType::Bool)?,
            FabHashInput::Uint { value, .. } | FabHashInput::EnumTag { value, .. } => {
                unsigned_operand(value, types)?;
            }
            FabHashInput::Native { value } => expect(value, types, &ScalarType::Native)?,
            FabHashInput::Curve { ty, value } => expect(value, types, &ScalarType::parse(ty)?)?,
        }
    }
    Ok(())
}

pub(crate) fn infer(expr: &Expr, types: &Types) -> Result<ScalarType> {
    Ok(match expr {
        Expr::Constant { .. } => ScalarType::Native,
        Expr::Bool { .. } => ScalarType::Bool,
        Expr::Uint { maximum, .. } => ScalarType::UInt(unsigned_maximum(maximum)?),
        Expr::OpaqueEmpty { ty } | Expr::ForeignConstant { ty, .. } => ScalarType::parse(ty)?,
        Expr::Bytes32Literal { .. } => ScalarType::Bytes32,
        Expr::BytesLiteral { length, .. } => bytes(*length),
        Expr::Reference { name } => types
            .get(name)
            .cloned()
            .with_context(|| format!("unbound reference '{name}'"))?,
        Expr::Uadd {
            left,
            right,
            maximum,
        }
        | Expr::Usub {
            left,
            right,
            maximum,
        }
        | Expr::Umul {
            left,
            right,
            maximum,
        } => {
            unsigned_operand(left, types)?;
            unsigned_operand(right, types)?;
            ScalarType::UInt(unsigned_maximum(maximum)?)
        }
        Expr::Cast { ty, value } => {
            let source = infer(value, types)?;
            let target = ScalarType::parse(ty)?;
            let number = |ty: &ScalarType| {
                matches!(
                    ty,
                    ScalarType::Native | ScalarType::Bool | ScalarType::UInt(_)
                )
            };
            ensure!(
                source == target || (number(&source) && number(&target)),
                "cast changes {source:?} to {target:?}"
            );
            target
        }
        Expr::Let { name, value, body } => {
            let mut local = types.clone();
            local.insert(name.clone(), infer(value, types)?);
            infer(body, &local)?
        }
        Expr::Lets { bindings, body } => {
            let mut local = types.clone();
            for (name, value) in bindings {
                let ty = infer(value, &local)?;
                local.insert(name.clone(), ty);
            }
            infer(body, &local)?
        }
        Expr::AssertThen { condition, body } => {
            expect(condition, types, &ScalarType::Bool)?;
            infer(body, types)?
        }
        Expr::Select { condition, yes, no } => {
            expect(condition, types, &ScalarType::Bool)?;
            same(yes, no, types)?
        }
        Expr::Eq { left, right } => {
            same(left, right, types)?;
            ScalarType::Bool
        }
        Expr::Ult { left, right } => {
            unsigned_operand(left, types)?;
            unsigned_operand(right, types)?;
            ScalarType::Bool
        }
        Expr::BoolAnd { left, right }
        | Expr::BoolOr { left, right }
        | Expr::BoolXor { left, right } => both(left, right, types, ScalarType::Bool)?,
        Expr::Add { left, right }
        | Expr::Sub { left, right }
        | Expr::Mul { left, right }
        | Expr::Poseidon2 { left, right, .. } => both(left, right, types, ScalarType::Native)?,
        Expr::Inv { value } => {
            let ty = infer(value, types)?;
            ensure!(
                matches!(ty, ScalarType::Native | ScalarType::JubjubScalar),
                "inverse requires Native or JubjubScalar"
            );
            ty
        }
        _ => infer_conversion(expr, types)?,
    })
}

fn foreign(expr: &Expr, types: &Types) -> Result<ForeignType> {
    let ScalarType::Foreign(ty) = infer(expr, types)? else {
        bail!("foreign operation requires a foreign value")
    };
    Ok(ty)
}

fn infer_conversion(expr: &Expr, types: &Types) -> Result<ScalarType> {
    Ok(match expr {
        Expr::ByteAt { value, .. } => {
            ensure!(
                infer(value, types)?.bytes_length().is_some(),
                "byte projection requires bytes"
            );
            ScalarType::UInt(BigUint::from(255u8))
        }
        Expr::BytesField { value, .. } => {
            ensure!(
                infer(value, types)?.bytes_length().is_some(),
                "byte projection requires bytes"
            );
            ScalarType::Native
        }
        Expr::ForeignEncodedField { value, .. } | Expr::ForeignToBytes { value } => {
            let ScalarType::Foreign(ty) = infer(value, types)? else {
                bail!("foreign operation requires a foreign value")
            };
            if matches!(expr, Expr::ForeignToBytes { .. }) {
                bytes(ty.byte_len())
            } else {
                ScalarType::Native
            }
        }
        Expr::ForeignUnary { operation, value } => ScalarType::Foreign(
            foreign(value, types)?.unary_result(ForeignUnaryOp::parse(operation)?)?,
        ),
        Expr::ForeignBinary {
            operation,
            left,
            right,
        } => ScalarType::Foreign(
            foreign(left, types)?
                .binary_result(ForeignBinaryOp::parse(operation)?, foreign(right, types)?)?,
        ),
        Expr::ForeignFromBytes { ty, length, value } | Expr::FromBytes { ty, length, value } => {
            bytes_operand(value, types, *length)?;
            ScalarType::parse(ty)?
        }
        Expr::FromBytes32 { ty, value } => {
            bytes_operand(value, types, 32)?;
            ScalarType::parse(ty)?
        }
        Expr::ToBytes32 { value } => {
            ensure!(
                matches!(
                    infer(value, types)?,
                    ScalarType::Native | ScalarType::JubjubScalar | ScalarType::JubjubPoint
                ),
                "toBytes32 requires Native, JubjubScalar or JubjubPoint"
            );
            ScalarType::Bytes32
        }
        _ => infer_byte_string(expr, types)?,
    })
}

fn infer_byte_string(expr: &Expr, types: &Types) -> Result<ScalarType> {
    Ok(match expr {
        Expr::ReverseBytes32 { value } | Expr::PersistentHash32 { value } => {
            bytes_operand(value, types, 32)?;
            ScalarType::Bytes32
        }
        Expr::ReverseBytes { length, value } => {
            bytes_operand(value, types, *length)?;
            bytes(*length)
        }
        Expr::Sha256 { length, value } | Expr::Keccak256 { length, value } => {
            bytes_operand(value, types, *length)?;
            ScalarType::Bytes32
        }
        Expr::Sha512 { length, value } => {
            bytes_operand(value, types, *length)?;
            bytes(64)
        }
        Expr::Keccak256Secp256k1Point { value } => {
            let point = ForeignType::new(ForeignFamily::Secp256k1, ForeignRole::Point);
            expect(value, types, &ScalarType::Foreign(point))?;
            ScalarType::Bytes32
        }
        Expr::SliceBytes {
            length,
            value,
            start,
            end,
        } => {
            bytes_operand(value, types, *length)?;
            bytes(
                end.checked_sub(*start)
                    .context("byte slice bounds are invalid")?,
            )
        }
        Expr::ConcatBytes {
            left_length,
            right_length,
            left,
            right,
        } => {
            bytes_operand(left, types, *left_length)?;
            bytes_operand(right, types, *right_length)?;
            bytes(
                left_length
                    .checked_add(*right_length)
                    .context("byte length overflows")?,
            )
        }
        _ => infer_field_hash(expr, types)?,
    })
}

fn infer_field_hash(expr: &Expr, types: &Types) -> Result<ScalarType> {
    Ok(match expr {
        Expr::PersistentHashVector32 { values } => {
            each(values, types, &ScalarType::Bytes32)?;
            ScalarType::Bytes32
        }
        Expr::PersistentHashNative { value } => {
            expect(value, types, &ScalarType::Native)?;
            ScalarType::Bytes32
        }
        Expr::PersistentHashNativeVector { values } => {
            each(values, types, &ScalarType::Native)?;
            ScalarType::Bytes32
        }
        Expr::PersistentHashFab { values, .. } | Expr::Keccak256Fab { values, .. } => {
            fab(values, types)?;
            ScalarType::Bytes32
        }
        Expr::Sha512Fab { values, .. } => {
            fab(values, types)?;
            bytes(64)
        }
        Expr::PersistentCommitFab {
            opening, values, ..
        } => {
            expect(opening, types, &ScalarType::Bytes32)?;
            fab(values, types)?;
            ScalarType::Bytes32
        }
        Expr::TransientCommitFab {
            opening, values, ..
        } => {
            expect(opening, types, &ScalarType::Native)?;
            fab(values, types)?;
            ScalarType::Native
        }
        Expr::TransientHashFab { values, .. } => {
            fab(values, types)?;
            ScalarType::Native
        }
        Expr::TransientHash { values } => {
            for value in values {
                match value {
                    TransientHashOperand::Expression(value) => {
                        expect(value, types, &ScalarType::Native)?;
                    }
                    TransientHashOperand::OpaqueProjection(
                        OpaqueProjection::OpaqueProjection { value },
                    ) => ensure!(
                        matches!(
                            infer(value, types)?,
                            ScalarType::OpaqueBytes | ScalarType::OpaqueString
                        ),
                        "opaque projection requires an opaque value"
                    ),
                }
            }
            ScalarType::Native
        }
        Expr::HashToCurve { values } => {
            each(values, types, &ScalarType::Native)?;
            ScalarType::JubjubPoint
        }
        Expr::HashToCurveFab { values, .. } => {
            fab(values, types)?;
            ScalarType::JubjubPoint
        }
        _ => infer_jubjub(expr, types)?,
    })
}

fn infer_jubjub(expr: &Expr, types: &Types) -> Result<ScalarType> {
    Ok(match expr {
        Expr::JubjubScalarFromNative { value } => {
            expect(value, types, &ScalarType::Native)?;
            ScalarType::JubjubScalar
        }
        Expr::JubjubScalarToNative { value } => {
            expect(value, types, &ScalarType::JubjubScalar)?;
            ScalarType::Native
        }
        Expr::JubjubMulGenerator { scalar } => {
            expect(scalar, types, &ScalarType::JubjubScalar)?;
            ScalarType::JubjubPoint
        }
        Expr::JubjubMul { point, scalar } => {
            expect(point, types, &ScalarType::JubjubPoint)?;
            expect(scalar, types, &ScalarType::JubjubScalar)?;
            ScalarType::JubjubPoint
        }
        Expr::JubjubAdd { left, right } => both(left, right, types, ScalarType::JubjubPoint)?,
        Expr::JubjubNeg { point } => {
            expect(point, types, &ScalarType::JubjubPoint)?;
            ScalarType::JubjubPoint
        }
        Expr::JubjubCoordinate { point, .. } => {
            expect(point, types, &ScalarType::JubjubPoint)?;
            ScalarType::Native
        }
        Expr::JubjubFromCoordinates { x, y } => {
            both(x, y, types, ScalarType::Native)?;
            ScalarType::JubjubPoint
        }
        _ => bail!("expression has no declared type"),
    })
}

#[cfg(test)]
mod tests;
