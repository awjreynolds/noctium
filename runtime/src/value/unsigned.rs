use super::Value;
use crate::{canonical_unsigned, max_uint, scalars::maximum};
use anyhow::{Result, bail, ensure};

pub(crate) fn unsigned_literal(bound: &str, value: &str) -> Result<Value> {
    let maximum = maximum(bound)?;
    let number = canonical_unsigned(value, &maximum)?;
    Ok(Value::UInt { number, maximum })
}
pub(crate) enum UnsignedOp {
    Add,
    Sub,
    Mul,
}
pub(crate) fn unsigned_arithmetic(
    op: UnsignedOp,
    left: Value,
    right: Value,
    bound: &str,
) -> Result<Value> {
    left.validate()?;
    right.validate()?;
    let (
        Value::UInt {
            number: a,
            maximum: m,
        },
        Value::UInt {
            number: b,
            maximum: n,
        },
    ) = (left, right)
    else {
        bail!("unsigned arithmetic requires unsigned operands")
    };
    let inferred = match op {
        UnsignedOp::Add => &m + &n,
        UnsignedOp::Sub => m,
        UnsignedOp::Mul => &m * &n,
    };
    ensure!(
        inferred <= max_uint(),
        "unsigned result type exceeds target maximum"
    );
    ensure!(
        maximum(bound)? == inferred,
        "unsigned result bound mismatch"
    );
    let number = match op {
        UnsignedOp::Add => a + b,
        UnsignedOp::Mul => a * b,
        UnsignedOp::Sub => {
            ensure!(a >= b, UnsignedUnderflow);
            a - b
        }
    };
    let result = Value::UInt {
        number,
        maximum: inferred,
    };
    result.validate()?;
    Ok(result)
}

#[derive(Debug)]
pub struct UnsignedUnderflow;

impl std::fmt::Display for UnsignedUnderflow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("unsigned subtraction underflow")
    }
}

impl std::error::Error for UnsignedUnderflow {}

#[derive(Debug)]
pub struct CastRange(pub num_bigint::BigUint);

impl std::fmt::Display for CastRange {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("unsigned value outside declared type")
    }
}

impl std::error::Error for CastRange {}
