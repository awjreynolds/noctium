use super::super::descriptor::{canonical_index, field, host_identifier, list, name, shape, text};
use super::super::limits::{MAX_DEPTH, MAX_NODES};
use super::super::operations::{
    FabArgumentKind, bytes_operation, curve_operation, fab_digest_operation,
    fab_hash_to_curve_operation, fab_scalar_type,
};
use super::super::syntax::{Expr, ExprKind, Signature};
use super::super::types::{Type, byte_scalar_type, join, parse_type, scalar_type, subtype};
use crate::value::unsigned;
use crate::{ScalarType, Value, canonical_field, max_uint, scalars, witness};
use anyhow::{Result, anyhow, bail, ensure};
use serde_json::Value as Json;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub(super) struct Parser<'a> {
    pub(super) signatures: &'a BTreeMap<String, Signature>,
    pub(super) witnesses: &'a BTreeMap<String, String>,
    pub(super) typed_witnesses: &'a BTreeMap<String, witness::WitnessSignature>,
    pub(super) registry: &'a witness::Registry,
    pub(super) registered_schemas: &'a BTreeMap<String, Json>,
    pub(super) fab_layouts: BTreeMap<String, (Json, Vec<crate::aggregates::FabHashField>)>,
    pub(super) aggregate_bytes_lengths: BTreeMap<String, Option<usize>>,
    pub(super) schema_version: u32,
    pub(super) nodes: usize,
    pub(super) deepest: usize,
    pub(super) calls: Vec<String>,
    pub(super) witness_sites: BTreeSet<String>,
}
impl Parser<'_> {
    pub(super) fn tick(&mut self, depth: usize) -> Result<()> {
        self.nodes += 1;
        self.deepest = self.deepest.max(depth);
        ensure!(
            self.nodes <= MAX_NODES && depth <= MAX_DEPTH,
            "control source resource limit"
        );
        Ok(())
    }

    fn fab_layout(&mut self, token: &str) -> Result<(Json, Vec<crate::aggregates::FabHashField>)> {
        if let Some(layout) = self.fab_layouts.get(token) {
            return Ok(layout.clone());
        }
        let schema_json = self
            .registered_schemas
            .get(token)
            .cloned()
            .ok_or_else(|| anyhow!("unknown control aggregate type"))?;
        let schema_bytes = serde_json::to_vec(&schema_json)?;
        let schema = crate::aggregates::Schema::from_json(&schema_bytes)?;
        let fields = schema.fab_hash_nested_fields(crate::aggregates::MAX_FAB_OPERANDS)?;
        let layout = (schema_json, fields);
        self.fab_layouts.insert(token.to_owned(), layout.clone());
        Ok(layout)
    }

    fn aggregate_bytes_length(&mut self, token: &str) -> Result<Option<usize>> {
        if let Some(length) = self.aggregate_bytes_lengths.get(token) {
            return Ok(*length);
        }
        let schema_json = self
            .registered_schemas
            .get(token)
            .ok_or_else(|| anyhow!("unknown control aggregate type"))?;
        let schema_bytes = serde_json::to_vec(schema_json)?;
        let length = crate::aggregates::Schema::from_json(&schema_bytes)?.root_bytes_length();
        self.aggregate_bytes_lengths
            .insert(token.to_owned(), length);
        Ok(length)
    }

    pub(super) fn expr(
        &mut self,
        v: &Json,
        env: &BTreeMap<String, Type>,
        depth: usize,
    ) -> Result<Arc<Expr>> {
        self.tick(depth)?;
        let tag = text(v, "tag")?;
        let (ty, kind) = match tag {
            "unit" => {
                shape(v, &["tag"], true)?;
                (Type::Unit, ExprKind::Unit)
            }
            "constant" => {
                shape(v, &["tag", "value"], true)?;
                let x = Value::Native(canonical_field(text(v, "value")?)?);
                (Type::Scalar(x.scalar_type()), ExprKind::Literal(x))
            }
            "opaqueEmpty" => {
                shape(v, &["tag", "type"], true)?;
                let value = match ScalarType::parse(text(v, "type")?)? {
                    ScalarType::OpaqueBytes => Value::OpaqueBytes(Vec::new()),
                    ScalarType::OpaqueString => Value::OpaqueString(String::new()),
                    _ => bail!("opaque default requires an opaque source type"),
                };
                (Type::Scalar(value.scalar_type()), ExprKind::Literal(value))
            }
            "foreignConstant" => {
                ensure!(self.schema_version == 2, "foreign values require v2 plan");
                shape(v, &["tag", "type", "encoding"], true)?;
                let token = text(v, "type")?;
                let ScalarType::Foreign(foreign_type) = ScalarType::parse(token)? else {
                    bail!("foreign constant requires a foreign source type")
                };
                let encoding = list(v, "encoding")?;
                ensure!(
                    encoding.len() == foreign_type.native_type().encoded_len(),
                    "wrong native field count for foreign constant"
                );
                let encoding = encoding
                    .iter()
                    .map(|field| {
                        field.as_str().map(str::to_owned).ok_or_else(|| {
                            anyhow!("foreign encoding fields must be decimal strings")
                        })
                    })
                    .collect::<Result<Vec<_>>>()?;
                let value = crate::evaluate(
                    &crate::Expr::ForeignConstant {
                        ty: token.to_owned(),
                        encoding,
                    },
                    &crate::Environment::new(),
                )?;
                ensure!(
                    value.scalar_type() == ScalarType::Foreign(foreign_type),
                    "foreign constant result type mismatch"
                );
                (
                    Type::Scalar(ScalarType::Foreign(foreign_type)),
                    ExprKind::Literal(value),
                )
            }
            "foreignEncodedField" => {
                ensure!(self.schema_version == 2, "foreign values require v2 plan");
                shape(v, &["tag", "value", "index"], true)?;
                let value = self.expr(field(v, "value")?, env, depth + 1)?;
                let Type::Scalar(ScalarType::Foreign(foreign_type)) = &value.ty else {
                    bail!("foreign encoded field projection requires a foreign value")
                };
                let index = field(v, "index")?
                    .as_u64()
                    .and_then(|index| usize::try_from(index).ok())
                    .ok_or_else(|| anyhow!("invalid foreign encoded field index"))?;
                ensure!(
                    index < foreign_type.native_type().encoded_len(),
                    "foreign encoded field index out of range"
                );
                (
                    Type::Scalar(ScalarType::Native),
                    ExprKind::ForeignEncodedField(value, index),
                )
            }
            "foreignUnary" => {
                ensure!(
                    self.schema_version == 2,
                    "foreign operations require v2 plan"
                );
                shape(v, &["tag", "operation", "value"], true)?;
                let operation_name = text(v, "operation")?;
                let operation = crate::foreign::ForeignUnaryOp::parse(operation_name)?;
                let value = self.expr(field(v, "value")?, env, depth + 1)?;
                let Type::Scalar(ScalarType::Foreign(input_type)) = &value.ty else {
                    bail!("foreign unary operation requires a foreign value")
                };
                let input_type = *input_type;
                let output_type = input_type.unary_result(operation)?;
                let canonical = format!(
                    "foreignUnary:{}:{}",
                    operation_name,
                    input_type.source_name()
                );
                let (parameters, result, _) = curve_operation(&canonical)?;
                ensure!(
                    parameters == [ScalarType::Foreign(input_type)]
                        && result == ScalarType::Foreign(output_type),
                    "foreign unary result type mismatch"
                );
                (
                    Type::Scalar(result),
                    ExprKind::Curve(canonical, vec![value]),
                )
            }
            "foreignBinary" => {
                ensure!(
                    self.schema_version == 2,
                    "foreign operations require v2 plan"
                );
                shape(v, &["tag", "operation", "left", "right"], true)?;
                let operation_name = text(v, "operation")?;
                let operation = crate::foreign::ForeignBinaryOp::parse(operation_name)?;
                let left = self.expr(field(v, "left")?, env, depth + 1)?;
                let right = self.expr(field(v, "right")?, env, depth + 1)?;
                let Type::Scalar(ScalarType::Foreign(left_type)) = &left.ty else {
                    bail!("foreign binary operation requires foreign operands")
                };
                let Type::Scalar(ScalarType::Foreign(right_type)) = &right.ty else {
                    bail!("foreign binary operation requires foreign operands")
                };
                let left_type = *left_type;
                let right_type = *right_type;
                let output_type = left_type.binary_result(operation, right_type)?;
                let canonical = format!(
                    "foreignBinary:{}:{}:{}",
                    operation_name,
                    left_type.source_name(),
                    right_type.source_name()
                );
                let (parameters, result, _) = curve_operation(&canonical)?;
                ensure!(
                    parameters
                        == [
                            ScalarType::Foreign(left_type),
                            ScalarType::Foreign(right_type)
                        ]
                        && result == ScalarType::Foreign(output_type),
                    "foreign binary result type mismatch"
                );
                (
                    Type::Scalar(result),
                    ExprKind::Curve(canonical, vec![left, right]),
                )
            }
            "foreignToBytes" => {
                ensure!(
                    self.schema_version == 2,
                    "foreign byte conversions require v2 plan"
                );
                shape(v, &["tag", "value"], true)?;
                let value = self.expr(field(v, "value")?, env, depth + 1)?;
                let Type::Scalar(ScalarType::Foreign(foreign_type)) = &value.ty else {
                    bail!("foreignToBytes requires a foreign value")
                };
                let foreign_type = *foreign_type;
                let canonical = format!("foreignToBytes:{}", foreign_type.source_name());
                let (parameters, result, _) = bytes_operation(&canonical, 1)?;
                ensure!(
                    parameters == [ScalarType::Foreign(foreign_type)]
                        && result == byte_scalar_type(foreign_type.byte_len()),
                    "foreignToBytes result type mismatch"
                );
                (
                    Type::Scalar(result),
                    ExprKind::Bytes(canonical, vec![value]),
                )
            }
            "fromBytes" => {
                ensure!(self.schema_version == 2, "byte operations require v2 plan");
                shape(v, &["tag", "type", "length", "value"], true)?;
                let token = text(v, "type")?;
                let length = field(v, "length")?
                    .as_u64()
                    .and_then(|length| usize::try_from(length).ok())
                    .filter(|length| *length <= scalars::MAX_BYTE_OPERATION_LENGTH)
                    .ok_or_else(|| anyhow!("fromBytes byte length"))?;
                let canonical = format!("reduceBytes:{token}:{length}");
                let (parameters, result, _) = bytes_operation(&canonical, 1)?;
                let value = self.expr(field(v, "value")?, env, depth + 1)?;
                ensure!(
                    parameters == [byte_scalar_type(length)]
                        && value.ty == Type::Scalar(byte_scalar_type(length)),
                    "fromBytes operand length mismatch"
                );
                (
                    Type::Scalar(result),
                    ExprKind::Bytes(canonical, vec![value]),
                )
            }
            "foreignFromBytes" => {
                ensure!(
                    self.schema_version == 2,
                    "foreign byte conversions require v2 plan"
                );
                shape(v, &["tag", "type", "length", "value"], true)?;
                let token = text(v, "type")?;
                let ScalarType::Foreign(foreign_type) = ScalarType::parse(token)? else {
                    bail!("foreignFromBytes requires a foreign target type")
                };
                let length = field(v, "length")?
                    .as_u64()
                    .and_then(|length| usize::try_from(length).ok())
                    .filter(|length| *length <= scalars::MAX_BYTE_OPERATION_LENGTH)
                    .ok_or_else(|| anyhow!("foreignFromBytes byte length"))?;
                if foreign_type.role() == crate::foreign::ForeignRole::Point {
                    ensure!(
                        length == foreign_type.byte_len(),
                        "foreign point decoding requires exactly {} bytes",
                        foreign_type.byte_len()
                    );
                }
                let value = self.expr(field(v, "value")?, env, depth + 1)?;
                ensure!(
                    value.ty == Type::Scalar(byte_scalar_type(length)),
                    "foreignFromBytes operand length mismatch"
                );
                let decoder = match foreign_type.role() {
                    crate::foreign::ForeignRole::Point => "fromBytes",
                    _ => "reduceBytes",
                };
                let canonical = format!("{decoder}:{}:{length}", foreign_type.source_name());
                let (parameters, result, _) = bytes_operation(&canonical, 1)?;
                ensure!(
                    parameters == [byte_scalar_type(length)]
                        && result == ScalarType::Foreign(foreign_type),
                    "foreignFromBytes result type mismatch"
                );
                (
                    Type::Scalar(result),
                    ExprKind::Bytes(canonical, vec![value]),
                )
            }
            "bool" => {
                shape(v, &["tag", "value"], true)?;
                let x = Value::Bool(
                    field(v, "value")?
                        .as_bool()
                        .ok_or_else(|| anyhow!("invalid control Boolean"))?,
                );
                (Type::Scalar(ScalarType::Bool), ExprKind::Literal(x))
            }
            "uint" => {
                shape(v, &["tag", "maximum", "value"], true)?;
                let x = unsigned::unsigned_literal(text(v, "maximum")?, text(v, "value")?)?;
                (Type::Scalar(x.scalar_type()), ExprKind::Literal(x))
            }
            "reference" => {
                shape(v, &["tag", "name"], true)?;
                let n = name(text(v, "name")?)?;
                (
                    env.get(&n)
                        .ok_or_else(|| anyhow!("unbound control reference"))?
                        .clone(),
                    ExprKind::Ref(n),
                )
            }
            "cast" => {
                shape(v, &["tag", "type", "value"], true)?;
                let target = parse_type(text(v, "type")?, self.registry)?;
                let x = self.expr(field(v, "value")?, env, depth + 1)?;
                match (&x.ty, &target) {
                    (Type::Scalar(_), Type::Scalar(_)) => {}
                    (Type::Aggregate(source), Type::Aggregate(destination)) => ensure!(
                        self.registry.can_widen_aggregate(source, destination)?,
                        "unsafe aggregate cast"
                    ),
                    _ => bail!("control cast cannot mix aggregate and scalar types"),
                }
                (target, ExprKind::Cast(x))
            }
            "disclose" => {
                shape(v, &["tag", "value"], true)?;
                let x = self.expr(field(v, "value")?, env, depth + 1)?;
                (x.ty.clone(), ExprKind::Disclose(x))
            }
            "boolAnd" | "boolOr" | "boolXor" => {
                shape(v, &["tag", "left", "right"], true)?;
                let left = self.expr(field(v, "left")?, env, depth + 1)?;
                let right = self.expr(field(v, "right")?, env, depth + 1)?;
                ensure!(
                    left.ty == Type::Scalar(ScalarType::Bool)
                        && right.ty == Type::Scalar(ScalarType::Bool),
                    "control eager Boolean operands require Bool"
                );
                let kind = match tag {
                    "boolAnd" => ExprKind::BoolAnd(left, right),
                    "boolOr" => ExprKind::BoolOr(left, right),
                    _ => ExprKind::BoolXor(left, right),
                };
                (Type::Scalar(ScalarType::Bool), kind)
            }
            "binary" | "ult" | "eq" | "and" | "or" => {
                if tag == "binary" {
                    shape(v, &["tag", "operation", "left", "right"], true)?;
                } else {
                    shape(v, &["tag", "left", "right"], true)?;
                }
                let a = self.expr(field(v, "left")?, env, depth + 1)?;
                let b = self.expr(field(v, "right")?, env, depth + 1)?;
                match tag {
                    "ult" => {
                        ensure!(
                            matches!(a.ty, Type::Scalar(ScalarType::UInt(_)))
                                && matches!(b.ty, Type::Scalar(ScalarType::UInt(_))),
                            "order comparison requires UInt operands"
                        );
                        (Type::Scalar(ScalarType::Bool), ExprKind::Ult(a, b))
                    }
                    "eq" => {
                        let t = match (&a.ty, &b.ty) {
                            (Type::Scalar(_), Type::Scalar(_)) => join(&a.ty, &b.ty)?,
                            (Type::Aggregate(left), Type::Aggregate(right)) => {
                                ensure!(
                                    left == right,
                                    "control equality requires identical checked aggregate types"
                                );
                                Type::parse(left, self.registry)?
                            }
                            _ => bail!(
                                "control equality requires scalar or matching aggregate operands"
                            ),
                        };
                        (Type::Scalar(ScalarType::Bool), ExprKind::Eq(t, a, b))
                    }
                    "and" | "or" => {
                        ensure!(
                            a.ty == Type::Scalar(ScalarType::Bool) && b.ty == a.ty,
                            "control Boolean required"
                        );
                        (
                            a.ty.clone(),
                            if tag == "and" {
                                ExprKind::And(a, b)
                            } else {
                                ExprKind::Or(a, b)
                            },
                        )
                    }
                    _ => {
                        let op = text(v, "operation")?;
                        ensure!(
                            ["add", "sub", "mul"].contains(&op),
                            "invalid control arithmetic"
                        );
                        let lt = scalar_type(&a.ty)?;
                        let rt = scalar_type(&b.ty)?;
                        let t = match (lt, rt) {
                            (ScalarType::JubjubScalar | ScalarType::JubjubPoint, _)
                            | (_, ScalarType::JubjubScalar | ScalarType::JubjubPoint) => {
                                bail!("control arithmetic requires numeric scalar operands")
                            }
                            (
                                ScalarType::Bytes32
                                | ScalarType::Bytes(_)
                                | ScalarType::OpaqueBytes
                                | ScalarType::OpaqueString,
                                _,
                            )
                            | (
                                _,
                                ScalarType::Bytes32
                                | ScalarType::Bytes(_)
                                | ScalarType::OpaqueBytes
                                | ScalarType::OpaqueString,
                            ) => {
                                bail!("control byte arithmetic")
                            }
                            (ScalarType::Foreign(_), _) | (_, ScalarType::Foreign(_)) => {
                                bail!("control foreign values do not support scalar arithmetic")
                            }
                            (ScalarType::Bool, _) | (_, ScalarType::Bool) => {
                                bail!("control Boolean arithmetic")
                            }
                            (ScalarType::Native, _) | (_, ScalarType::Native) => ScalarType::Native,
                            (ScalarType::UInt(m), ScalarType::UInt(n)) => {
                                let maximum = match op {
                                    "add" => m + n,
                                    "sub" => m.clone(),
                                    _ => m * n,
                                };
                                ensure!(maximum <= max_uint(), "control unsigned bound");
                                ScalarType::UInt(maximum)
                            }
                        };
                        (Type::Scalar(t), ExprKind::Binary(op.into(), a, b))
                    }
                }
            }
            "if" | "select" => {
                shape(v, &["tag", "condition", "yes", "no"], true)?;
                let c = self.expr(field(v, "condition")?, env, depth + 1)?;
                ensure!(
                    c.ty == Type::Scalar(ScalarType::Bool),
                    "control Boolean required"
                );
                let a = self.expr(field(v, "yes")?, env, depth + 1)?;
                let b = self.expr(field(v, "no")?, env, depth + 1)?;
                let t = join(&a.ty, &b.ty)?;
                if tag == "select" {
                    scalar_type(&t)?;
                }
                (
                    t,
                    if tag == "if" {
                        ExprKind::If(c, a, b)
                    } else {
                        ExprKind::Select(c, a, b)
                    },
                )
            }
            "poseidon2" => {
                shape(v, &["tag", "domain", "left", "right"], true)?;
                let d = text(v, "domain")?.to_owned();
                canonical_field(&d)?;
                let a = self.expr(field(v, "left")?, env, depth + 1)?;
                let b = self.expr(field(v, "right")?, env, depth + 1)?;
                ensure!(
                    subtype(&a.ty, &Type::Scalar(ScalarType::Native))
                        && subtype(&b.ty, &Type::Scalar(ScalarType::Native)),
                    "control hash scalar types"
                );
                (Type::Scalar(ScalarType::Native), ExprKind::Hash(d, a, b))
            }
            "transientHash" => {
                shape(v, &["tag", "values"], true)?;
                let values = list(v, "values")?;
                ensure!(
                    values.len() <= crate::MAX_TRANSIENT_HASH_FIELDS,
                    "control transientHashNativeVector field limit"
                );
                let arguments = values
                    .iter()
                    .map(|value| {
                        let value = self.expr(value, env, depth + 1)?;
                        ensure!(
                            value.ty == Type::Scalar(ScalarType::Native),
                            "control transientHashNativeVector argument type"
                        );
                        Ok(value)
                    })
                    .collect::<Result<Vec<_>>>()?;
                (
                    Type::Scalar(ScalarType::Native),
                    ExprKind::Curve(
                        format!("transientHashNativeVector:{}", arguments.len()),
                        arguments,
                    ),
                )
            }
            "curve" => {
                ensure!(self.schema_version == 2, "curve operations require v2 plan");
                shape(v, &["tag", "operation", "arguments"], true)?;
                let operation = text(v, "operation")?;
                let (parameters, result, _) = curve_operation(operation)?;
                let arguments = list(v, "arguments")?;
                ensure!(
                    arguments.len() == parameters.len(),
                    "control curve argument count"
                );
                let arguments = arguments
                    .iter()
                    .zip(parameters)
                    .map(|(argument, expected)| {
                        let argument = self.expr(argument, env, depth + 1)?;
                        ensure!(
                            argument.ty == Type::Scalar(expected),
                            "control curve argument type"
                        );
                        Ok(argument)
                    })
                    .collect::<Result<Vec<_>>>()?;
                (
                    Type::Scalar(result),
                    ExprKind::Curve(operation.to_owned(), arguments),
                )
            }
            "bytes32" => {
                ensure!(self.schema_version == 2, "byte literals require v2 plan");
                shape(v, &["tag", "values"], true)?;
                let bytes = list(v, "values")?;
                ensure!(bytes.len() == 32, "control byte literal length");
                let bytes = bytes
                    .iter()
                    .map(|value| {
                        value
                            .as_u64()
                            .and_then(|value| u8::try_from(value).ok())
                            .ok_or_else(|| anyhow!("control byte literal must contain octets"))
                    })
                    .collect::<Result<Vec<_>>>()?;
                (
                    Type::Scalar(ScalarType::Bytes32),
                    ExprKind::Literal(Value::Bytes(bytes)),
                )
            }
            "bytesLiteral" => {
                ensure!(self.schema_version == 2, "byte literals require v2 plan");
                shape(v, &["tag", "length", "values"], true)?;
                let length = field(v, "length")?
                    .as_u64()
                    .and_then(|length| usize::try_from(length).ok())
                    .filter(|length| *length <= scalars::MAX_BYTE_LITERAL_LENGTH)
                    .ok_or_else(|| anyhow!("control byte literal length"))?;
                let values = list(v, "values")?;
                ensure!(values.len() == length, "control byte literal length");
                let bytes = values
                    .iter()
                    .map(|value| {
                        value
                            .as_u64()
                            .and_then(|value| u8::try_from(value).ok())
                            .ok_or_else(|| anyhow!("control byte literal must contain octets"))
                    })
                    .collect::<Result<Vec<_>>>()?;
                (
                    Type::Scalar(byte_scalar_type(length)),
                    ExprKind::Literal(Value::Bytes(bytes)),
                )
            }
            "byteAt" => {
                ensure!(self.schema_version == 2, "byte projections require v2 plan");
                shape(v, &["tag", "value", "index"], true)?;
                let index = field(v, "index")?
                    .as_u64()
                    .and_then(|index| usize::try_from(index).ok())
                    .ok_or_else(|| anyhow!("control byte index"))?;
                let value = self.expr(field(v, "value")?, env, depth + 1)?;
                let length = scalar_type(&value.ty)?.bytes_length().ok_or_else(|| {
                    anyhow!("control byte projection requires a fixed byte string")
                })?;
                ensure!(
                    index < length,
                    "control byte projection index is outside the byte string"
                );
                let operation = if length == 32 {
                    format!("__byteAt:{index}")
                } else {
                    format!("__byteAt:{length}:{index}")
                };
                (
                    Type::Scalar(ScalarType::parse("UIntRange<256>")?),
                    ExprKind::Bytes(operation, vec![value]),
                )
            }
            "reverseBytes" => {
                ensure!(self.schema_version == 2, "byte operations require v2 plan");
                shape(v, &["tag", "length", "value"], true)?;
                let length = field(v, "length")?
                    .as_u64()
                    .and_then(|length| usize::try_from(length).ok())
                    .filter(|length| *length <= scalars::MAX_BYTE_SEQUENCE_OPERATION_LENGTH)
                    .ok_or_else(|| anyhow!("control byte length"))?;
                let value = self.expr(field(v, "value")?, env, depth + 1)?;
                ensure!(
                    value.ty == Type::Scalar(byte_scalar_type(length)),
                    "reverseBytes operand length mismatch"
                );
                (
                    Type::Scalar(byte_scalar_type(length)),
                    ExprKind::Bytes(format!("reverseBytes:{length}"), vec![value]),
                )
            }
            "sliceBytes" => {
                ensure!(self.schema_version == 2, "byte operations require v2 plan");
                shape(v, &["tag", "length", "value", "start", "end"], true)?;
                let length = field(v, "length")?
                    .as_u64()
                    .and_then(|length| usize::try_from(length).ok())
                    .filter(|length| *length <= scalars::MAX_BYTE_SEQUENCE_OPERATION_LENGTH)
                    .ok_or_else(|| anyhow!("control byte length"))?;
                let start = field(v, "start")?
                    .as_u64()
                    .and_then(|start| usize::try_from(start).ok())
                    .ok_or_else(|| anyhow!("control byte slice start"))?;
                let end = field(v, "end")?
                    .as_u64()
                    .and_then(|end| usize::try_from(end).ok())
                    .ok_or_else(|| anyhow!("control byte slice end"))?;
                ensure!(start <= end && end <= length, "control byte slice bounds");
                let value = self.expr(field(v, "value")?, env, depth + 1)?;
                ensure!(
                    value.ty == Type::Scalar(byte_scalar_type(length)),
                    "sliceBytes operand length mismatch"
                );
                (
                    Type::Scalar(byte_scalar_type(end - start)),
                    ExprKind::Bytes(format!("sliceBytes:{length}:{start}:{end}"), vec![value]),
                )
            }
            "concatBytes" => {
                ensure!(self.schema_version == 2, "byte operations require v2 plan");
                shape(
                    v,
                    &["tag", "leftLength", "rightLength", "left", "right"],
                    true,
                )?;
                let left_length = field(v, "leftLength")?
                    .as_u64()
                    .and_then(|length| usize::try_from(length).ok())
                    .filter(|length| *length <= scalars::MAX_BYTE_SEQUENCE_OPERATION_LENGTH)
                    .ok_or_else(|| anyhow!("control left byte length"))?;
                let right_length = field(v, "rightLength")?
                    .as_u64()
                    .and_then(|length| usize::try_from(length).ok())
                    .filter(|length| *length <= scalars::MAX_BYTE_SEQUENCE_OPERATION_LENGTH)
                    .ok_or_else(|| anyhow!("control right byte length"))?;
                let length = left_length
                    .checked_add(right_length)
                    .filter(|length| *length <= scalars::MAX_BYTE_SEQUENCE_OPERATION_LENGTH)
                    .ok_or_else(|| anyhow!("control concatenated byte length"))?;
                let left = self.expr(field(v, "left")?, env, depth + 1)?;
                let right = self.expr(field(v, "right")?, env, depth + 1)?;
                ensure!(
                    left.ty == Type::Scalar(byte_scalar_type(left_length))
                        && right.ty == Type::Scalar(byte_scalar_type(right_length)),
                    "concatBytes operand length mismatch"
                );
                (
                    Type::Scalar(byte_scalar_type(length)),
                    ExprKind::Bytes(
                        format!("concatBytes:{left_length}:{right_length}"),
                        vec![left, right],
                    ),
                )
            }
            "fabDigest" | "fabHashToCurve" => {
                ensure!(self.schema_version == 2, "FAB hashes require v2 plan");
                let hash_to_curve = tag == "fabHashToCurve";
                if hash_to_curve {
                    shape(v, &["tag", "type", "arguments"], true)?;
                } else {
                    shape(v, &["tag", "operation", "type", "arguments"], true)?;
                }
                let operation = if hash_to_curve {
                    None
                } else {
                    let operation = text(v, "operation")?.to_owned();
                    ensure!(
                        matches!(
                            operation.as_str(),
                            "persistentHash" | "sha512" | "keccak256"
                        ),
                        "unsupported control FAB digest operation"
                    );
                    Some(operation)
                };
                let description = if hash_to_curve {
                    "FAB hash-to-curve"
                } else {
                    "FAB digest"
                };
                let token = text(v, "type")?.to_owned();
                ensure!(
                    matches!(parse_type(&token, self.registry)?, Type::Aggregate(_)),
                    "{description} requires an aggregate type"
                );
                let (schema, fields) = self.fab_layout(&token)?;
                let raw_arguments = list(v, "arguments")?;
                ensure!(
                    raw_arguments.len() == fields.len(),
                    "control {description} argument count"
                );
                let mut arguments = Vec::with_capacity(raw_arguments.len());
                let mut argument_kinds = Vec::with_capacity(raw_arguments.len());
                for (raw, field) in raw_arguments.iter().zip(&fields) {
                    let argument = self.expr(raw, env, depth + 1)?;
                    let argument_kind = match (&argument.ty, field) {
                        (Type::Scalar(actual), _) if *actual == fab_scalar_type(field) => {
                            FabArgumentKind::Scalar
                        }
                        (
                            Type::Aggregate(token),
                            crate::aggregates::FabHashField::Bytes(length),
                        ) => {
                            ensure!(
                                self.aggregate_bytes_length(token)? == Some(*length),
                                "control FAB aggregate byte argument type"
                            );
                            FabArgumentKind::AggregateBytes {
                                token: token.clone(),
                                length: *length,
                            }
                        }
                        _ => bail!("control {description} argument type"),
                    };
                    argument_kinds.push(argument_kind);
                    arguments.push(argument);
                }
                let (parameters, result, expression) = match operation.as_deref() {
                    Some(operation) => fab_digest_operation(operation, schema, &fields)?,
                    None => fab_hash_to_curve_operation(schema, &fields)?,
                };
                ensure!(
                    parameters.len() == arguments.len(),
                    "control {description} argument count"
                );
                (
                    Type::Scalar(result.clone()),
                    ExprKind::FabOperation {
                        parameters,
                        result,
                        expression,
                        argument_kinds,
                        arguments,
                    },
                )
            }
            "bytes" => {
                ensure!(self.schema_version == 2, "byte operations require v2 plan");
                shape(v, &["tag", "operation", "arguments"], true)?;
                let operation = text(v, "operation")?;
                let arguments = list(v, "arguments")?;
                let (parameters, result, _) = bytes_operation(operation, arguments.len())?;
                ensure!(
                    arguments.len() == parameters.len(),
                    "control byte argument count"
                );
                let arguments = arguments
                    .iter()
                    .zip(parameters)
                    .map(|(argument, expected)| {
                        let argument = self.expr(argument, env, depth + 1)?;
                        ensure!(
                            argument.ty == Type::Scalar(expected),
                            "control byte argument type"
                        );
                        Ok(argument)
                    })
                    .collect::<Result<Vec<_>>>()?;
                (
                    Type::Scalar(result),
                    ExprKind::Bytes(operation.to_owned(), arguments),
                )
            }
            "call" => {
                shape(v, &["tag", "function", "arguments"], true)?;
                let id = text(v, "function")?.to_owned();
                let sig = self
                    .signatures
                    .get(&id)
                    .ok_or_else(|| anyhow!("unknown control function"))?
                    .clone();
                let args = list(v, "arguments")?;
                ensure!(args.len() == sig.parameters.len(), "control call arity");
                let args = args
                    .iter()
                    .map(|x| self.expr(x, env, depth + 1))
                    .collect::<Result<Vec<_>>>()?;
                for (a, (_, t)) in args.iter().zip(&sig.parameters) {
                    ensure!(subtype(&a.ty, t), "control call argument type");
                }
                self.calls.push(id.clone());
                (sig.result, ExprKind::Call(id, args))
            }
            "witness" => {
                ensure!(
                    self.schema_version == 1,
                    "legacy witness expression in v2 plan"
                );
                shape(v, &["tag", "name", "type"], true)?;
                let n = name(text(v, "name")?)?;
                ensure!(host_identifier(&n), "invalid control witness identifier");
                let t = text(v, "type")?;
                ensure!(
                    self.witnesses.get(&n).map(String::as_str) == Some(t),
                    "control witness schema mismatch"
                );
                (Type::Scalar(ScalarType::parse(t)?), ExprKind::Witness(n))
            }
            "witnessCall" => {
                ensure!(
                    self.schema_version == 2,
                    "typed witness call requires v2 plan"
                );
                shape(v, &["tag", "name", "site", "arguments"], true)?;
                let witness_name = text(v, "name")?.to_owned();
                let site = name(text(v, "site")?)?;
                ensure!(host_identifier(&site), "invalid control witness call site");
                ensure!(
                    self.witness_sites.insert(site.clone()),
                    "duplicate control witness site"
                );
                let signature = self
                    .typed_witnesses
                    .get(&witness_name)
                    .ok_or_else(|| anyhow!("unknown typed witness signature"))?
                    .clone();
                let raw = list(v, "arguments")?;
                ensure!(
                    raw.len() == signature.parameters.len(),
                    "control witness arity"
                );
                let arguments = raw
                    .iter()
                    .map(|argument| self.expr(argument, env, depth + 1))
                    .collect::<Result<Vec<_>>>()?;
                for (argument, parameter) in arguments.iter().zip(&signature.parameters) {
                    let expected = parse_type(&parameter.type_token, self.registry)?;
                    ensure!(
                        subtype(&argument.ty, &expected),
                        "control witness argument type"
                    );
                }
                let result = parse_type(&signature.result_type, self.registry)?;
                (
                    result,
                    ExprKind::WitnessCall {
                        name: witness_name,
                        site,
                        arguments,
                    },
                )
            }
            "composite" => {
                ensure!(
                    self.schema_version == 2,
                    "composite expression requires v2 plan"
                );
                shape(v, &["tag", "type", "leaves"], true)?;
                let ty = parse_type(text(v, "type")?, self.registry)?;
                let Type::Aggregate(token) = ty else {
                    bail!("composite expression requires aggregate type")
                };
                let raw = list(v, "leaves")?;
                let leaf_types = self.registry.source_leaf_types(&token)?;
                ensure!(
                    raw.len() == leaf_types.len(),
                    "control aggregate leaf count"
                );
                let leaves = raw
                    .iter()
                    .map(|leaf| self.expr(leaf, env, depth + 1))
                    .collect::<Result<Vec<_>>>()?;
                for (leaf, expected) in leaves.iter().zip(leaf_types) {
                    ensure!(
                        leaf.ty == parse_type(&expected, self.registry)?,
                        "control aggregate leaf type"
                    );
                }
                (
                    Type::Aggregate(token.clone()),
                    ExprKind::Composite { token, leaves },
                )
            }
            "project" => {
                ensure!(
                    self.schema_version == 2,
                    "aggregate projection requires v2 plan"
                );
                shape(v, &["tag", "value", "projection", "type"], true)?;
                let value = self.expr(field(v, "value")?, env, depth + 1)?;
                let Type::Aggregate(token) = &value.ty else {
                    bail!("aggregate projection requires aggregate value")
                };
                let projected = text(v, "type")?.to_owned();
                let projected_type = parse_type(&projected, self.registry)?;
                let raw = field(v, "projection")?;
                let kind = text(raw, "kind")?.to_owned();
                let (index, field_name, variant) = match kind.as_str() {
                    "tupleIndex" | "vectorIndex" | "byteIndex" => {
                        shape(raw, &["kind", "index"], false)?;
                        (Some(canonical_index(text(raw, "index")?)?), None, None)
                    }
                    "field" => {
                        shape(raw, &["kind", "name"], false)?;
                        (None, Some(name(text(raw, "name")?)?), None)
                    }
                    "enumField" => {
                        shape(raw, &["kind", "variant", "name"], false)?;
                        (
                            None,
                            Some(name(text(raw, "name")?)?),
                            Some(name(text(raw, "variant")?)?),
                        )
                    }
                    "enumTag" => {
                        shape(raw, &["kind"], false)?;
                        (None, None, None)
                    }
                    _ => bail!("unsupported aggregate projection"),
                };
                let projection = witness::Projection {
                    kind,
                    index,
                    name: field_name,
                    variant,
                    type_token: projected.clone(),
                };
                let (actual, _) = self.registry.projection_type(token, &projection)?;
                ensure!(actual == projected, "control projection result type");
                (projected_type, ExprKind::Project { value, projection })
            }
            "index" => {
                ensure!(self.schema_version == 2, "aggregate index requires v2 plan");
                shape(v, &["tag", "value", "index", "type"], true)?;
                let value = self.expr(field(v, "value")?, env, depth + 1)?;
                let Type::Aggregate(token) = &value.ty else {
                    bail!("aggregate index requires aggregate value")
                };
                let index = self.expr(field(v, "index")?, env, depth + 1)?;
                ensure!(
                    matches!(
                        scalar_type(&index.ty)?,
                        ScalarType::Native | ScalarType::UInt(_)
                    ),
                    "aggregate index requires Native or UInt"
                );
                let projected = text(v, "type")?.to_owned();
                let projected_type = parse_type(&projected, self.registry)?;
                let actual = self.registry.index_type(token)?;
                ensure!(actual == projected, "control index result type");
                (projected_type, ExprKind::Index { value, index })
            }
            _ => bail!("unsupported control expression"),
        };
        Ok(Arc::new(Expr { ty, kind }))
    }
}
