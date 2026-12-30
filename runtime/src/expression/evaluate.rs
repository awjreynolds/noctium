use crate::aggregates::Schema;
use crate::expression::{Environment, Expr, FabHashInput, OpaqueProjection, TransientHashOperand};
use crate::primitives::{
    MAX_HASH_TO_CURVE_FIELDS, MAX_TRANSIENT_HASH_FIELDS, MODULUS, canonical_field, field_value,
};
use crate::value::Value;
use crate::value::encoding::{
    aligned, aligned_bytes, aligned_curve, aligned_number, aligned_opaque_bytes,
    aligned_opaque_string,
};
use crate::value::unsigned;
use crate::{ScalarType, aggregates, foreign, jubjub, scalars};
use anyhow::{Result, anyhow, bail, ensure};
use base_crypto::fab::AlignedValue;
use base_crypto::hash::HashOutput;
use base_crypto::repr::BinaryHashRepr;
use num_bigint::BigUint;
use serde_json::Value as Json;
use sha2::{Digest, Sha256};
use transient_crypto::curve::{EmbeddedFr, EmbeddedGroupAffine, Fr};
use transient_crypto::fab::{AlignedValueExt, AlignmentExt, ValueReprAlignedValue};
use transient_crypto::hash::transient_hash;

pub(crate) const MAX_SCHNORR_MESSAGE_FIELDS: usize = aggregates::MAX_SEQUENCE;
pub(crate) fn claim_hash_output(value: Value, label: &str) -> Result<HashOutput> {
    let Value::Bytes(bytes) = value else {
        bail!("{label} must be Bytes32")
    };
    ensure!(bytes.len() == 32, "{label} must be Bytes32");
    let bytes: [u8; 32] = bytes
        .try_into()
        .map_err(|_| anyhow!("{label} must be Bytes32"))?;
    Ok(HashOutput(bytes))
}
pub(crate) fn evaluated_bytes(value: &Expr, length: usize, env: &Environment) -> Result<Vec<u8>> {
    ensure!(
        length <= scalars::MAX_BYTES_LENGTH,
        "byte length exceeds compiler limit"
    );
    let Value::Bytes(bytes) = evaluate(value, env)? else {
        bail!("expected bytes value")
    };
    ensure!(bytes.len() == length, "byte operand length mismatch");
    Ok(bytes)
}

fn evaluated_sequence_bytes(value: &Expr, length: usize, env: &Environment) -> Result<Vec<u8>> {
    ensure!(
        length <= scalars::MAX_BYTE_SEQUENCE_OPERATION_LENGTH,
        "byte sequence exceeds native operand budget"
    );
    evaluated_bytes(value, length, env)
}

fn evaluated_operation_bytes(value: &Expr, length: usize, env: &Environment) -> Result<Vec<u8>> {
    ensure!(
        length <= scalars::MAX_BYTE_OPERATION_LENGTH,
        "byte operation exceeds compiler limit"
    );
    evaluated_bytes(value, length, env)
}
#[derive(Debug)]
struct UnboundReference(String);

impl std::fmt::Display for UnboundReference {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "unbound reference '{}'", self.0)
    }
}

impl std::error::Error for UnboundReference {}

pub(crate) fn unbound_reference(error: &anyhow::Error) -> Option<&str> {
    error
        .downcast_ref::<UnboundReference>()
        .map(|error| error.0.as_str())
}
fn persistent_hash(value: AlignedValue) -> Result<Value> {
    let mut fields = Vec::new();
    value.value_only_field_repr(&mut fields);
    let decoded = value
        .alignment
        .parse_field_repr(&fields)
        .ok_or_else(|| anyhow!("invalid persistent hash alignment"))?;
    let mut bytes = zeroize::Zeroizing::new(Vec::new());
    ValueReprAlignedValue(decoded).binary_repr(&mut *bytes);
    Ok(Value::Bytes(Sha256::digest(bytes.as_slice()).to_vec()))
}

fn fab_uint_maximum(text: &str) -> Result<BigUint> {
    ensure!(
        !text.is_empty()
            && text.bytes().all(|byte| byte.is_ascii_digit())
            && (text == "0" || !text.starts_with('0')),
        "noncanonical FAB unsigned maximum"
    );
    let maximum = BigUint::parse_bytes(text.as_bytes(), 10)
        .ok_or_else(|| anyhow!("invalid FAB unsigned maximum"))?;
    ensure!(
        maximum <= scalars::max_uint(),
        "FAB unsigned type exceeds target maximum"
    );
    Ok(maximum)
}

fn aligned_fab_uint(value: &Value, maximum: &BigUint) -> Result<AlignedValue> {
    let Value::UInt {
        number,
        maximum: actual_maximum,
    } = value
    else {
        bail!("FAB unsigned field requires UInt")
    };
    ensure!(
        actual_maximum == maximum,
        "FAB unsigned field type mismatch"
    );
    ensure!(
        number <= maximum,
        "FAB unsigned field outside declared type"
    );
    aligned_number(value, scalars::unsigned_byte_width(maximum))
}
fn aligned_fab_values(
    fields: &[crate::aggregates::FabHashField],
    values: &[FabHashInput],
    env: &Environment,
) -> Result<AlignedValue> {
    ensure!(
        fields.len() == values.len(),
        "FAB hash value count differs from its schema"
    );
    let aligned = fields
        .iter()
        .zip(values)
        .map(|(field, input)| -> Result<AlignedValue> {
            match (field, input) {
                (
                    crate::aggregates::FabHashField::Bytes(expected),
                    FabHashInput::Bytes { length, value },
                ) => {
                    ensure!(
                        length == expected,
                        "FAB byte field length differs from schema"
                    );
                    let value = evaluate(value, env)?;
                    ensure!(
                        value.scalar_type().bytes_length() == Some(*expected),
                        "FAB byte field type differs from schema"
                    );
                    aligned_bytes(&value)
                }
                (crate::aggregates::FabHashField::Bool, FabHashInput::Bool { value }) => {
                    aligned(&evaluate(value, env)?, "bit")
                }
                (
                    crate::aggregates::FabHashField::UInt(expected),
                    FabHashInput::Uint { maximum, value },
                ) => {
                    ensure!(
                        fab_uint_maximum(maximum)? == *expected,
                        "FAB unsigned maximum differs from schema"
                    );
                    let value = evaluate(value, env)?;
                    aligned_fab_uint(&value, expected)
                }
                (
                    crate::aggregates::FabHashField::EnumTag {
                        id: expected_id,
                        maximum: expected_maximum,
                    },
                    FabHashInput::EnumTag { id, maximum, value },
                ) => {
                    ensure!(id == expected_id, "FAB enum identity differs from schema");
                    ensure!(
                        fab_uint_maximum(maximum)? == *expected_maximum,
                        "FAB enum tag maximum differs from schema"
                    );
                    let value = evaluate(value, env)?;
                    aligned_fab_uint(&value, expected_maximum)
                }
                (crate::aggregates::FabHashField::Native, FabHashInput::Native { value }) => {
                    Ok(field_value(evaluate(value, env)?.field()?))
                }
                (
                    crate::aggregates::FabHashField::Curve(expected),
                    FabHashInput::Curve { ty, value },
                ) => {
                    let actual = ScalarType::parse(ty)?;
                    ensure!(actual == *expected, "FAB curve type differs from schema");
                    let value = evaluate(value, env)?;
                    ensure!(
                        value.scalar_type() == actual,
                        "FAB curve value type differs from schema"
                    );
                    aligned_curve(&value)
                }
                _ => bail!("FAB hash value type differs from schema"),
            }
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(AlignedValue::concat(&aligned))
}

fn aligned_fab_payload(
    schema_json: &Json,
    values: &[FabHashInput],
    env: &Environment,
    operand_limit: usize,
) -> Result<AlignedValue> {
    let schema_bytes = serde_json::to_vec(schema_json)?;
    let schema = Schema::from_json(&schema_bytes)?;
    let fields = schema.fab_hash_nested_fields(operand_limit)?;
    aligned_fab_values(&fields, values, env)
}

fn aligned_fab_commit_payload(
    schema_json: &Json,
    values: &[FabHashInput],
    env: &Environment,
    operand_limit: usize,
) -> Result<AlignedValue> {
    let schema_bytes = serde_json::to_vec(schema_json)?;
    let schema = Schema::from_json(&schema_bytes)?;
    let fields = schema.fab_commit_fields(operand_limit)?;
    aligned_fab_values(&fields, values, env)
}

fn hash_to_curve_fab(
    schema_json: &Json,
    values: &[FabHashInput],
    env: &Environment,
) -> Result<Value> {
    let payload = aligned_fab_payload(schema_json, values, env, MAX_HASH_TO_CURVE_FIELDS)?;
    let mut fields = Vec::new();
    payload.value_only_field_repr(&mut fields);
    ensure!(
        fields.len() <= MAX_HASH_TO_CURVE_FIELDS,
        "FAB hash-to-curve field vector exceeds compiler limit"
    );
    Ok(Value::JubjubPoint(transient_crypto::hash::hash_to_curve(
        fields.as_slice(),
    )))
}

fn persistent_hash_fab(
    schema_json: &Json,
    values: &[FabHashInput],
    env: &Environment,
) -> Result<Value> {
    persistent_hash(aligned_fab_payload(
        schema_json,
        values,
        env,
        aggregates::MAX_FAB_OPERANDS,
    )?)
}

fn persistent_commit_fab(
    schema_json: &Json,
    opening: &Expr,
    values: &[FabHashInput],
    env: &Environment,
) -> Result<Value> {
    let opening = claim_hash_output(evaluate(opening, env)?, "FAB persistent commitment opening")?;
    let payload =
        aligned_fab_commit_payload(schema_json, values, env, aggregates::MAX_FAB_OPERANDS - 2)?;
    let commitment = base_crypto::hash::persistent_commit(&ValueReprAlignedValue(payload), opening);
    Ok(Value::Bytes(commitment.0.to_vec()))
}

fn transient_commit_fab(
    schema_json: &Json,
    opening: &Expr,
    values: &[FabHashInput],
    env: &Environment,
) -> Result<Value> {
    let opening = evaluate(opening, env)?.field()?;
    let payload =
        aligned_fab_commit_payload(schema_json, values, env, MAX_TRANSIENT_HASH_FIELDS - 1)?;
    Ok(Value::Native(transient_crypto::hash::transient_commit(
        &ValueReprAlignedValue(payload),
        opening,
    )))
}

fn transient_hash_fab(
    schema_json: &Json,
    values: &[FabHashInput],
    env: &Environment,
) -> Result<Value> {
    let schema_bytes = serde_json::to_vec(schema_json)?;
    let schema = Schema::from_json(&schema_bytes)?;
    let typed_fields = schema.transient_hash_fields()?;
    let payload = aligned_fab_values(&typed_fields, values, env)?;
    let mut fields = Vec::new();
    payload.value_only_field_repr(&mut fields);
    ensure!(
        fields.len() <= MAX_TRANSIENT_HASH_FIELDS,
        "FAB transient hash field vector exceeds compiler limit"
    );
    Ok(Value::Native(transient_hash(&fields)))
}
// Only the ordered affine coordinates of R and the public key receive the
// four extra operand slots. A plain transient hash keeps its original bound.
pub(crate) fn valid_transient_hash_size(values: &[TransientHashOperand]) -> bool {
    use TransientHashOperand::Expression;
    values.len() <= MAX_TRANSIENT_HASH_FIELDS
        || (values.len() <= MAX_SCHNORR_MESSAGE_FIELDS + 4
            && matches!(values, [
                Expression(Expr::JubjubCoordinate { point: r, index: 0 }),
                Expression(Expr::JubjubCoordinate { point: r_y, index: 1 }),
                Expression(Expr::JubjubCoordinate { point: key, index: 0 }),
                Expression(Expr::JubjubCoordinate { point: key_y, index: 1 }),
                ..
            ] if r == r_y && key == key_y))
}

pub(crate) fn unsigned_less_than(left: &Value, right: &Value) -> Result<Value> {
    let (Value::UInt { number: a, .. }, Value::UInt { number: b, .. }) = (left, right) else {
        bail!("order comparison requires UInt operands")
    };
    left.validate()?;
    right.validate()?;
    Ok(Value::Bool(a < b))
}

#[derive(Debug)]
pub struct SubtractionGuard(pub String);

impl std::fmt::Display for SubtractionGuard {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("unsigned subtraction underflow")
    }
}

pub fn evaluate(expr: &Expr, env: &Environment) -> Result<Value> {
    macro_rules! expressions {
        ($($variant:ident { $($field:ident),+ } => $value:expr,)+) => {
            match expr {
                $(Expr::$variant { $($field),+ } => $value,)+
            }
        };
    }
    let result = expressions! {
        Uint { maximum, value } => unsigned::unsigned_literal(maximum, value)?,
        Uadd { left, right, maximum } => eval_uadd(left, right, maximum, env)?,
        Usub { left, right, maximum } => eval_usub(left, right, maximum, env)?,
        Umul { left, right, maximum } => eval_umul(left, right, maximum, env)?,
        Let { name, value, body } => eval_let(name, value, body, env)?,
        Lets { bindings, body } => eval_lets(bindings, body, env)?,
        AssertThen { condition, body } => eval_assert_then(condition, body, env)?,
        Cast { ty, value } => evaluate(value, env)?.cast(&ScalarType::parse(ty)?)?,
        Sub { left, right } => eval_sub(left, right, env)?,
        Constant { value } => Value::Native(canonical_field(value)?),
        ForeignConstant { ty, encoding } => eval_foreign_constant(ty, encoding)?,
        ForeignUnary { operation, value } => eval_foreign_unary(operation, value, env)?,
        ForeignBinary { operation, left, right } => eval_foreign_binary(operation, left, right, env)?,
        ForeignToBytes { value } => eval_foreign_to_bytes(value, env)?,
        ForeignFromBytes { ty, length, value } => eval_foreign_from_bytes(ty, *length, value, env)?,
        Bool { value } => Value::Bool(*value),
        OpaqueEmpty { ty } => eval_opaque_empty(ty)?,
        Reference { name } => eval_reference(name, env)?,
        ByteAt { value, index } => eval_byte_at(value, *index, env)?,
        BytesField { value, index } => eval_bytes_field(value, *index, env)?,
        ForeignEncodedField { value, index } => eval_foreign_encoded_field(value, *index, env)?,
        Bytes32Literal { values } => eval_bytes32_literal(values)?,
        BytesLiteral { length, values } => eval_bytes_literal(*length, values)?,
        PersistentHash32 { value } => eval_persistent_hash32(value, env)?,
        PersistentHashVector32 { values } => eval_persistent_hash_vector32(values, env)?,
        PersistentHashNative { value } => eval_persistent_hash_native(value, env)?,
        PersistentHashNativeVector { values } => eval_persistent_hash_native_vector(values, env)?,
        PersistentHashFab { schema, values } => persistent_hash_fab(schema, values, env)?,
        PersistentCommitFab { schema, opening, values } => persistent_commit_fab(schema, opening, values, env)?,
        TransientCommitFab { schema, opening, values } => transient_commit_fab(schema, opening, values, env)?,
        TransientHashFab { schema, values } => transient_hash_fab(schema, values, env)?,
        TransientHash { values } => eval_transient_hash(values, env)?,
        HashToCurve { values } => eval_hash_to_curve(values, env)?,
        JubjubScalarFromNative { value } => eval_jubjub_scalar_from_native(value, env)?,
        Inv { value } => eval_inv(value, env)?,
        ToBytes32 { value } => eval_to_bytes32(value, env)?,
        ReverseBytes32 { value } => eval_reverse_bytes32(value, env)?,
        ReverseBytes { length, value } => eval_reverse_bytes(*length, value, env)?,
        Sha256 { length, value } => eval_sha256(*length, value, env)?,
        Sha512 { length, value } => eval_sha512(*length, value, env)?,
        Sha512Fab { schema, values } => eval_sha512_fab(schema, values, env)?,
        Keccak256Fab { schema, values } => eval_keccak256_fab(schema, values, env)?,
        HashToCurveFab { schema, values } => hash_to_curve_fab(schema, values, env)?,
        Keccak256 { length, value } => eval_keccak256(*length, value, env)?,
        Keccak256Secp256k1Point { value } => eval_keccak256_secp256k1_point(value, env)?,
        SliceBytes { length, value, start, end } => eval_slice_bytes(*length, value, *start, *end, env)?,
        ConcatBytes { left_length, right_length, left, right } => eval_concat_bytes(*left_length, *right_length, left, right, env)?,
        FromBytes32 { ty, value } => eval_from_bytes32(ty, value, env)?,
        FromBytes { ty, length, value } => eval_from_bytes(ty, *length, value, env)?,
        JubjubScalarToNative { value } => eval_jubjub_scalar_to_native(value, env)?,
        JubjubMulGenerator { scalar } => eval_jubjub_mul_generator(scalar, env)?,
        JubjubMul { point, scalar } => eval_jubjub_mul(point, scalar, env)?,
        JubjubAdd { left, right } => eval_jubjub_add(left, right, env)?,
        JubjubNeg { point } => Value::JubjubPoint(-evaluate(point, env)?.jubjub_point()?),
        JubjubCoordinate { point, index } => eval_jubjub_coordinate(point, *index, env)?,
        JubjubFromCoordinates { x, y } => eval_jubjub_from_coordinates(x, y, env)?,
        Add { left, right } => eval_add(left, right, env)?,
        Mul { left, right } => eval_mul(left, right, env)?,
        BoolAnd { left, right } => eval_bool_and(left, right, env)?,
        BoolOr { left, right } => eval_bool_or(left, right, env)?,
        BoolXor { left, right } => eval_bool_xor(left, right, env)?,
        Ult { left, right } => eval_ult(left, right, env)?,
        Eq { left, right } => eval_eq(left, right, env)?,
        Select { condition, yes, no } => eval_select(condition, yes, no, env)?,
        Poseidon2 { domain, left, right } => eval_poseidon2(domain, left, right, env)?,
    };
    result.validate()?;
    Ok(result)
}

fn eval_uadd(left: &Expr, right: &Expr, maximum: &str, env: &Environment) -> Result<Value> {
    unsigned::unsigned_arithmetic(
        unsigned::UnsignedOp::Add,
        evaluate(left, env)?,
        evaluate(right, env)?,
        maximum,
    )
}

fn eval_usub(left: &Expr, right: &Expr, maximum: &str, env: &Environment) -> Result<Value> {
    unsigned::unsigned_arithmetic(
        unsigned::UnsignedOp::Sub,
        evaluate(left, env)?,
        evaluate(right, env)?,
        maximum,
    )
    .map_err(
        |error| match (bare(uncovered(left, right)), bare(uncovered(right, left))) {
            (Expr::Reference { name: a }, Expr::Reference { name: b })
                if error.is::<crate::preparation_refusal::UnsignedUnderflow>() =>
            {
                error.context(SubtractionGuard(format!("assert {b} <= {a}")))
            }
            _ => error,
        },
    )
}

/// Returns an operand without the casts around it.
fn bare(operand: &Expr) -> &Expr {
    match operand {
        Expr::Cast { value, .. } => bare(value),
        _ => operand,
    }
}

/// Returns the operand as the contract wrote it, without the choice of an earlier assert.
fn uncovered<'a>(operand: &'a Expr, other: &Expr) -> &'a Expr {
    let Expr::Select { yes, no, .. } = operand else {
        return operand;
    };
    match (bare(no), bare(other)) {
        (Expr::Reference { name: a }, Expr::Reference { name: b }) if a == b => yes,
        (Expr::Uint { .. }, _) => yes,
        _ => operand,
    }
}

fn eval_umul(left: &Expr, right: &Expr, maximum: &str, env: &Environment) -> Result<Value> {
    unsigned::unsigned_arithmetic(
        unsigned::UnsignedOp::Mul,
        evaluate(left, env)?,
        evaluate(right, env)?,
        maximum,
    )
}

fn eval_let(name: &str, value: &Expr, body: &Expr, env: &Environment) -> Result<Value> {
    let value = evaluate(value, env)?;
    let mut local = env.clone();
    local.insert(name.to_owned(), value);
    evaluate(body, &local)
}

fn eval_lets(bindings: &[(String, Expr)], body: &Expr, env: &Environment) -> Result<Value> {
    let mut local = env.clone();
    for (name, value) in bindings {
        let value = evaluate(value, &local)?;
        local.insert(name.to_owned(), value);
    }
    evaluate(body, &local)
}

fn eval_assert_then(condition: &Expr, body: &Expr, env: &Environment) -> Result<Value> {
    ensure!(
        evaluate(condition, env)?.boolean()?,
        "helper assertion failed"
    );
    evaluate(body, env)
}

fn eval_sub(left: &Expr, right: &Expr, env: &Environment) -> Result<Value> {
    Ok(Value::Native(
        evaluate(left, env)?.field()? - evaluate(right, env)?.field()?,
    ))
}

fn eval_foreign_constant(ty: &str, encoding: &[String]) -> Result<Value> {
    let ScalarType::Foreign(ty) = ScalarType::parse(ty)? else {
        bail!("foreign constant requires a foreign source type")
    };
    ensure!(
        encoding.len() == ty.native_type().encoded_len(),
        "wrong native field count for foreign constant"
    );
    let encoded = encoding
        .iter()
        .map(|field| canonical_field(field))
        .collect::<Result<Vec<_>>>()?;
    Ok(Value::Foreign(foreign::ForeignValue::decode(ty, &encoded)?))
}

fn eval_foreign_unary(operation: &str, value: &Expr, env: &Environment) -> Result<Value> {
    let Value::Foreign(value) = evaluate(value, env)? else {
        bail!("foreign unary operation requires a foreign value")
    };
    Ok(Value::Foreign(
        value.unary(foreign::ForeignUnaryOp::parse(operation)?)?,
    ))
}

fn eval_foreign_binary(
    operation: &str,
    left: &Expr,
    right: &Expr,
    env: &Environment,
) -> Result<Value> {
    let Value::Foreign(left) = evaluate(left, env)? else {
        bail!("foreign binary operation requires foreign operands")
    };
    let Value::Foreign(right) = evaluate(right, env)? else {
        bail!("foreign binary operation requires foreign operands")
    };
    Ok(Value::Foreign(left.binary(
        foreign::ForeignBinaryOp::parse(operation)?,
        &right,
    )?))
}

fn eval_foreign_to_bytes(value: &Expr, env: &Environment) -> Result<Value> {
    let Value::Foreign(value) = evaluate(value, env)? else {
        bail!("foreign ToBytes requires a foreign value")
    };
    Ok(Value::Bytes(value.to_bytes()?))
}

fn eval_foreign_from_bytes(
    ty: &str,
    length: usize,
    value: &Expr,
    env: &Environment,
) -> Result<Value> {
    ensure!(
        length <= scalars::MAX_BYTE_OPERATION_LENGTH,
        "byte length exceeds compiler limit"
    );
    let ScalarType::Foreign(ty) = ScalarType::parse(ty)? else {
        bail!("foreign FromBytes requires a foreign source type")
    };
    let Value::Bytes(bytes) = evaluate(value, env)? else {
        bail!("foreign FromBytes requires bytes")
    };
    ensure!(
        bytes.len() == length,
        "foreign byte operand length mismatch"
    );
    Ok(Value::Foreign(foreign::ForeignValue::from_bytes_reducing(
        ty, &bytes,
    )?))
}

fn eval_opaque_empty(ty: &str) -> Result<Value> {
    Ok(match ScalarType::parse(ty)? {
        ScalarType::OpaqueBytes => Value::OpaqueBytes(Vec::new()),
        ScalarType::OpaqueString => Value::OpaqueString(String::new()),
        _ => bail!("opaqueEmpty requires OpaqueBytes or OpaqueString"),
    })
}

fn eval_reference(name: &str, env: &Environment) -> Result<Value> {
    env.get(name)
        .cloned()
        .ok_or_else(|| anyhow::Error::new(UnboundReference(name.to_owned())))
}

fn eval_byte_at(value: &Expr, index: usize, env: &Environment) -> Result<Value> {
    let Value::Bytes(bytes) = evaluate(value, env)? else {
        bail!("byte projection requires bytes")
    };
    ensure!(
        bytes.len() <= scalars::MAX_BYTE_INDEX_LENGTH,
        "byte indexing exceeds compiler limit"
    );
    let byte = bytes
        .get(index)
        .ok_or_else(|| anyhow!("byte index out of range"))?;
    Ok(Value::UInt {
        number: BigUint::from(*byte),
        maximum: BigUint::from(255u16),
    })
}

fn eval_bytes_field(value: &Expr, index: usize, env: &Environment) -> Result<Value> {
    let value = aligned_bytes(&evaluate(value, env)?)?;
    let mut fields = Vec::new();
    value.value_only_field_repr(&mut fields);
    Ok(Value::Native(
        *fields
            .get(index)
            .ok_or_else(|| anyhow!("byte field index out of range"))?,
    ))
}

fn eval_foreign_encoded_field(value: &Expr, index: usize, env: &Environment) -> Result<Value> {
    let Value::Foreign(value) = evaluate(value, env)? else {
        bail!("foreign encoded field projection requires a foreign value")
    };
    let encoded = value.encode()?;
    Ok(Value::Native(*encoded.get(index).ok_or_else(|| {
        anyhow!("foreign encoded field index out of range")
    })?))
}

fn eval_bytes32_literal(values: &[u8]) -> Result<Value> {
    ensure!(
        values.len() == 32,
        "Bytes32 literal must contain exactly 32 bytes"
    );
    Ok(Value::Bytes(values.to_vec()))
}

fn eval_bytes_literal(length: usize, values: &[u8]) -> Result<Value> {
    ensure!(
        length <= scalars::MAX_BYTE_LITERAL_LENGTH,
        "byte length exceeds compiler limit"
    );
    ensure!(values.len() == length, "byte literal length mismatch");
    Ok(Value::Bytes(values.to_vec()))
}

fn eval_persistent_hash32(value: &Expr, env: &Environment) -> Result<Value> {
    persistent_hash(aligned(&evaluate(value, env)?, "bytes32")?)
}

fn eval_persistent_hash_vector32(values: &[Expr], env: &Environment) -> Result<Value> {
    ensure!(
        (1..=32).contains(&values.len()),
        "persistent hash vector must contain 1 to 32 Bytes32 values"
    );
    let parts = values
        .iter()
        .map(|value| aligned(&evaluate(value, env)?, "bytes32"))
        .collect::<Result<Vec<_>>>()?;
    persistent_hash(AlignedValue::concat(&parts))
}

fn eval_persistent_hash_native(value: &Expr, env: &Environment) -> Result<Value> {
    persistent_hash(field_value(evaluate(value, env)?.field()?))
}

fn eval_persistent_hash_native_vector(values: &[Expr], env: &Environment) -> Result<Value> {
    ensure!(
        (1..=32).contains(&values.len()),
        "Native persistent hash vector must contain 1 to 32 fields"
    );
    let parts = values
        .iter()
        .map(|value| Ok(field_value(evaluate(value, env)?.field()?)))
        .collect::<Result<Vec<_>>>()?;
    persistent_hash(AlignedValue::concat(&parts))
}

fn eval_transient_hash(values: &[TransientHashOperand], env: &Environment) -> Result<Value> {
    ensure!(
        valid_transient_hash_size(values),
        "transient hash field vector exceeds compiler limit"
    );
    let fields = values
        .iter()
        .map(|operand| match operand {
            TransientHashOperand::Expression(value) => evaluate(value, env)?.field(),
            TransientHashOperand::OpaqueProjection(OpaqueProjection::OpaqueProjection {
                value,
            }) => {
                let value = evaluate(value, env)?;
                let aligned = match &value {
                    Value::OpaqueBytes(_) | Value::BinaryKey(_) => aligned_opaque_bytes(&value)?,
                    Value::OpaqueString(_) => aligned_opaque_string(&value)?,
                    _ => bail!("opaque projection requires an opaque value"),
                };
                let mut fields = Vec::new();
                aligned.value_only_field_repr(&mut fields);
                ensure!(
                    fields.len() == 1,
                    "opaque Compress projection must produce one field"
                );
                Ok(fields[0])
            }
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(Value::Native(transient_hash(&fields)))
}

fn eval_hash_to_curve(values: &[Expr], env: &Environment) -> Result<Value> {
    ensure!(
        values.len() <= MAX_HASH_TO_CURVE_FIELDS,
        "hash-to-curve field vector exceeds compiler limit"
    );
    let fields = values
        .iter()
        .map(|value| evaluate(value, env)?.field())
        .collect::<Result<Vec<_>>>()?;
    Ok(Value::JubjubPoint(transient_crypto::hash::hash_to_curve(
        fields.as_slice(),
    )))
}

fn eval_jubjub_scalar_from_native(value: &Expr, env: &Environment) -> Result<Value> {
    Ok(Value::JubjubScalar(jubjub::reduce_scalar(
        evaluate(value, env)?.field()?,
    )?))
}

fn eval_inv(value: &Expr, env: &Environment) -> Result<Value> {
    Ok(match evaluate(value, env)? {
        Value::Native(value) => {
            ensure!(value != Fr::from(0u64), "cannot invert zero");
            Value::Native(Fr::from(1u64) / value)
        }
        Value::JubjubScalar(value) => {
            ensure!(value != EmbeddedFr::from(0u64), "cannot invert zero");
            Value::JubjubScalar(EmbeddedFr::from(1u64) / value)
        }
        _ => bail!("inverse requires Native or JubjubScalar"),
    })
}

fn eval_to_bytes32(value: &Expr, env: &Environment) -> Result<Value> {
    Ok(Value::Bytes(match evaluate(value, env)? {
        Value::Native(value) => value.as_le_bytes(),
        Value::JubjubScalar(value) => value.as_le_bytes(),
        Value::JubjubPoint(value) => jubjub::to_bytes(value)?.to_vec(),
        _ => bail!("toBytes32 requires Native, JubjubScalar or JubjubPoint"),
    }))
}

fn eval_reverse_bytes32(value: &Expr, env: &Environment) -> Result<Value> {
    let Value::Bytes(mut bytes) = evaluate(value, env)? else {
        bail!("reverseBytes32 requires Bytes32")
    };
    ensure!(bytes.len() == 32, "reverseBytes32 requires 32 bytes");
    bytes.reverse();
    Ok(Value::Bytes(bytes))
}

fn eval_reverse_bytes(length: usize, value: &Expr, env: &Environment) -> Result<Value> {
    let mut bytes = evaluated_sequence_bytes(value, length, env)?;
    bytes.reverse();
    Ok(Value::Bytes(bytes))
}

fn eval_sha256(length: usize, value: &Expr, env: &Environment) -> Result<Value> {
    let bytes = zeroize::Zeroizing::new(evaluated_operation_bytes(value, length, env)?);
    Ok(Value::Bytes(Sha256::digest(bytes.as_slice()).to_vec()))
}

fn eval_sha512(length: usize, value: &Expr, env: &Environment) -> Result<Value> {
    Ok(Value::Bytes(
        sha2::Sha512::digest(evaluated_operation_bytes(value, length, env)?).to_vec(),
    ))
}

fn eval_sha512_fab(schema: &Json, values: &[FabHashInput], env: &Environment) -> Result<Value> {
    let preimage = zeroize::Zeroizing::new(
        ValueReprAlignedValue(aligned_fab_payload(
            schema,
            values,
            env,
            aggregates::MAX_FAB_OPERANDS,
        )?)
        .binary_vec(),
    );
    Ok(Value::Bytes(
        sha2::Sha512::digest(preimage.as_slice()).to_vec(),
    ))
}

fn eval_keccak256_fab(schema: &Json, values: &[FabHashInput], env: &Environment) -> Result<Value> {
    let preimage = zeroize::Zeroizing::new(
        ValueReprAlignedValue(aligned_fab_payload(
            schema,
            values,
            env,
            aggregates::MAX_FAB_OPERANDS,
        )?)
        .binary_vec(),
    );
    Ok(Value::Bytes(
        sha3::Keccak256::digest(preimage.as_slice()).to_vec(),
    ))
}

fn eval_keccak256(length: usize, value: &Expr, env: &Environment) -> Result<Value> {
    Ok(Value::Bytes(
        sha3::Keccak256::digest(evaluated_operation_bytes(value, length, env)?).to_vec(),
    ))
}

fn eval_keccak256_secp256k1_point(value: &Expr, env: &Environment) -> Result<Value> {
    let Value::Foreign(point) = evaluate(value, env)? else {
        bail!("keccak256Secp256k1Point requires a typed foreign point")
    };
    let expected = foreign::ForeignType::new(
        foreign::ForeignFamily::Secp256k1,
        foreign::ForeignRole::Point,
    );
    ensure!(
        point.foreign_type() == expected,
        "keccak256Secp256k1Point requires Secp256k1Point"
    );
    let encoded = point.encode()?;
    ensure!(
        encoded.len() == 5,
        "Secp256k1Point Encode must produce five fields"
    );
    let mut preimage = Vec::with_capacity(96);
    for (field, width) in encoded.iter().zip([24usize, 8, 24, 8, 32]) {
        let bytes = field.as_le_bytes();
        ensure!(
            bytes[width..].iter().all(|byte| *byte == 0),
            "Secp256k1Point Encode field exceeds its FAB alignment"
        );
        preimage.extend_from_slice(&bytes[..width]);
    }
    ensure!(
        preimage.len() == 96,
        "Secp256k1Point FAB preimage must be 96 bytes"
    );
    Ok(Value::Bytes(sha3::Keccak256::digest(preimage).to_vec()))
}

fn eval_slice_bytes(
    length: usize,
    value: &Expr,
    start: usize,
    end: usize,
    env: &Environment,
) -> Result<Value> {
    ensure!(
        start <= end && end <= length,
        "byte slice bounds are invalid"
    );
    let bytes = evaluated_sequence_bytes(value, length, env)?;
    Ok(Value::Bytes(bytes[start..end].to_vec()))
}

fn eval_concat_bytes(
    left_length: usize,
    right_length: usize,
    left: &Expr,
    right: &Expr,
    env: &Environment,
) -> Result<Value> {
    ensure!(
        left_length
            .checked_add(right_length)
            .is_some_and(|length| length <= scalars::MAX_BYTE_SEQUENCE_OPERATION_LENGTH),
        "concatenated byte length exceeds compiler limit"
    );
    let mut bytes = evaluated_bytes(left, left_length, env)?;
    bytes.extend(evaluated_bytes(right, right_length, env)?);
    Ok(Value::Bytes(bytes))
}

fn eval_from_bytes32(ty: &str, value: &Expr, env: &Environment) -> Result<Value> {
    let Value::Bytes(bytes) = evaluate(value, env)? else {
        bail!("fromBytes32 requires Bytes32")
    };
    ensure!(bytes.len() == 32, "fromBytes32 requires 32 bytes");
    Ok(match ScalarType::parse(ty)? {
        ScalarType::Native => {
            let number = BigUint::from_bytes_le(&bytes)
                % BigUint::parse_bytes(MODULUS.as_bytes(), 10).unwrap();
            Value::Native(
                Fr::from_le_bytes(&number.to_bytes_le())
                    .ok_or_else(|| anyhow!("invalid reduced Native encoding"))?,
            )
        }
        ScalarType::JubjubScalar => Value::JubjubScalar(
            EmbeddedFr::from_le_bytes_wide(&bytes)
                .ok_or_else(|| anyhow!("invalid reduced Jubjub scalar encoding"))?,
        ),
        ScalarType::JubjubPoint => Value::JubjubPoint(jubjub::from_bytes(&bytes)?),
        _ => bail!("fromBytes32 requires Native, JubjubScalar or JubjubPoint"),
    })
}

fn eval_from_bytes(ty: &str, length: usize, value: &Expr, env: &Environment) -> Result<Value> {
    let value = evaluate(value, env)?;
    ensure!(
        length <= scalars::MAX_BYTE_OPERATION_LENGTH,
        "byte length exceeds compiler limit"
    );
    let Value::Bytes(bytes) = value else {
        bail!("fromBytes requires bytes")
    };
    ensure!(bytes.len() == length, "fromBytes operand length mismatch");
    Ok(match ScalarType::parse(ty)? {
        ScalarType::Native => {
            let modulus = BigUint::parse_bytes(MODULUS.as_bytes(), 10).unwrap();
            let number = BigUint::from_bytes_le(&bytes) % modulus;
            Value::Native(canonical_field(&number.to_str_radix(10))?)
        }
        ScalarType::JubjubScalar => Value::JubjubScalar(jubjub::reduce_bytes(&bytes)?),
        _ => bail!("fromBytes requires Native or JubjubScalar"),
    })
}

fn eval_jubjub_scalar_to_native(value: &Expr, env: &Environment) -> Result<Value> {
    Ok(Value::Native(jubjub::scalar_native(
        evaluate(value, env)?.jubjub_scalar()?,
    )?))
}

fn eval_jubjub_mul_generator(scalar: &Expr, env: &Environment) -> Result<Value> {
    Ok(Value::JubjubPoint(
        EmbeddedGroupAffine::generator() * evaluate(scalar, env)?.jubjub_scalar()?,
    ))
}

fn eval_jubjub_mul(point: &Expr, scalar: &Expr, env: &Environment) -> Result<Value> {
    Ok(Value::JubjubPoint(
        evaluate(point, env)?.jubjub_point()? * evaluate(scalar, env)?.jubjub_scalar()?,
    ))
}

fn eval_jubjub_add(left: &Expr, right: &Expr, env: &Environment) -> Result<Value> {
    Ok(Value::JubjubPoint(
        evaluate(left, env)?.jubjub_point()? + evaluate(right, env)?.jubjub_point()?,
    ))
}

fn eval_jubjub_coordinate(point: &Expr, index: usize, env: &Environment) -> Result<Value> {
    let coordinates = jubjub::coordinates(evaluate(point, env)?.jubjub_point()?)?;
    Ok(Value::Native(*coordinates.get(index).ok_or_else(|| {
        anyhow!("Jubjub coordinate index out of range")
    })?))
}

fn eval_jubjub_from_coordinates(x: &Expr, y: &Expr, env: &Environment) -> Result<Value> {
    Ok(Value::JubjubPoint(jubjub::point(
        evaluate(x, env)?.field()?,
        evaluate(y, env)?.field()?,
    )?))
}

fn eval_add(left: &Expr, right: &Expr, env: &Environment) -> Result<Value> {
    Ok(Value::Native(
        evaluate(left, env)?.field()? + evaluate(right, env)?.field()?,
    ))
}

fn eval_mul(left: &Expr, right: &Expr, env: &Environment) -> Result<Value> {
    Ok(Value::Native(
        evaluate(left, env)?.field()? * evaluate(right, env)?.field()?,
    ))
}

fn eval_bool_and(left: &Expr, right: &Expr, env: &Environment) -> Result<Value> {
    let left = evaluate(left, env)?.boolean()?;
    let right = evaluate(right, env)?.boolean()?;
    Ok(Value::Bool(left && right))
}

fn eval_bool_or(left: &Expr, right: &Expr, env: &Environment) -> Result<Value> {
    let left = evaluate(left, env)?.boolean()?;
    let right = evaluate(right, env)?.boolean()?;
    Ok(Value::Bool(left || right))
}

fn eval_bool_xor(left: &Expr, right: &Expr, env: &Environment) -> Result<Value> {
    let left = evaluate(left, env)?.boolean()?;
    let right = evaluate(right, env)?.boolean()?;
    Ok(Value::Bool(left ^ right))
}

fn eval_ult(left: &Expr, right: &Expr, env: &Environment) -> Result<Value> {
    unsigned_less_than(&evaluate(left, env)?, &evaluate(right, env)?)
}

fn eval_eq(left: &Expr, right: &Expr, env: &Environment) -> Result<Value> {
    let a = evaluate(left, env)?;
    let b = evaluate(right, env)?;
    ensure!(a.scalar_type() == b.scalar_type(), "equality type mismatch");
    Ok(Value::Bool(a == b))
}

fn eval_select(condition: &Expr, yes: &Expr, no: &Expr, env: &Environment) -> Result<Value> {
    let c = evaluate(condition, env)?.boolean()?;
    let a = evaluate(yes, env)?;
    let b = evaluate(no, env)?;
    ensure!(
        a.scalar_type() == b.scalar_type(),
        "selection type mismatch"
    );
    Ok(if c { a } else { b })
}

fn eval_poseidon2(domain: &str, left: &Expr, right: &Expr, env: &Environment) -> Result<Value> {
    Ok(Value::Native(transient_hash(&[
        canonical_field(domain)?,
        evaluate(left, env)?.field()?,
        evaluate(right, env)?.field()?,
    ])))
}

#[test]
fn subtraction_records_value_and_first_missing_operand() {
    let difference = Expr::Sub {
        left: Box::new(Expr::Reference {
            name: "first".into(),
        }),
        right: Box::new(Expr::Reference {
            name: "second".into(),
        }),
    };
    let mut env = Environment::new();
    for (key, value) in [("first", "9"), ("second", "4")] {
        let error = evaluate(&difference, &env).unwrap_err();
        assert_eq!(format!("{error:#}"), format!("unbound reference '{key}'"));
        env.insert(key.into(), Value::Native(canonical_field(value).unwrap()));
    }
    assert_eq!(
        evaluate(&difference, &env).unwrap().public_json(),
        serde_json::json!("5")
    );
}
