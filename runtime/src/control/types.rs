use crate::{ScalarType, scalars, witness};
use anyhow::{Result, bail, ensure};

pub(super) type Type = witness::Type;

pub(super) fn supported_ledger_read_type(ty: &ScalarType) -> bool {
    matches!(
        ty,
        ScalarType::Native
            | ScalarType::Bool
            | ScalarType::UInt(_)
            | ScalarType::JubjubScalar
            | ScalarType::Foreign(_)
    )
}

pub(super) fn supported_ledger_field_type(ty: &ScalarType) -> bool {
    matches!(
        ty,
        ScalarType::Native | ScalarType::Bool | ScalarType::UInt(_)
    )
}

pub(super) fn parse_type(text: &str, registry: &witness::Registry) -> Result<Type> {
    if text == "Unit" {
        Ok(Type::Unit)
    } else if text.starts_with("Aggregate:") {
        ensure!(registry.contains(text), "unknown control aggregate type");
        Ok(Type::Aggregate(text.to_owned()))
    } else {
        Ok(Type::Scalar(ScalarType::parse(text)?))
    }
}

pub(super) fn validate_private_type(ty: &Type) -> Result<()> {
    if let Type::Scalar(scalar) = ty {
        ensure!(
            scalar
                .bytes_length()
                .is_none_or(|length| { length <= scalars::MAX_PACKED_INPUT_LENGTH }),
            "private fixed byte value exceeds the native input limit"
        );
    }
    Ok(())
}

pub(super) fn subtype(a: &Type, b: &Type) -> bool {
    a == b
        || matches!(
            (a, b),
            (
                Type::Scalar(ScalarType::UInt(_)),
                Type::Scalar(ScalarType::Native)
            )
        )
        || matches!((a,b), (Type::Scalar(ScalarType::UInt(m)),Type::Scalar(ScalarType::UInt(n))) if m<=n)
}
pub(super) fn join(a: &Type, b: &Type) -> Result<Type> {
    if subtype(a, b) {
        Ok(b.clone())
    } else if subtype(b, a) {
        Ok(a.clone())
    } else {
        bail!("control branch type mismatch")
    }
}
pub(super) fn scalar_type(ty: &Type) -> Result<&ScalarType> {
    match ty {
        Type::Scalar(t) => Ok(t),
        _ => bail!("control scalar required"),
    }
}

pub(super) fn byte_scalar_type(length: usize) -> ScalarType {
    if length == 32 {
        ScalarType::Bytes32
    } else {
        ScalarType::Bytes(length)
    }
}
