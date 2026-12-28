use super::super::descriptor::canonical_index;
use super::super::types::byte_scalar_type;
use super::curves::curve_operation;
#[cfg(test)]
use super::evaluate_operation;
#[cfg(test)]
use crate::Value;
use crate::{ScalarType, scalars};
use anyhow::{Result, anyhow, bail, ensure};
#[cfg(test)]
use serde_json::Value as Json;

fn canonical_byte_length(text: &str) -> Result<usize> {
    let length = canonical_index(text)?;
    ensure!(
        length <= scalars::MAX_BYTE_OPERATION_LENGTH,
        "control byte length exceeds the source limit"
    );
    Ok(length)
}

fn sequence_byte_length(text: &str) -> Result<usize> {
    let length = canonical_index(text)?;
    ensure!(
        length <= scalars::MAX_BYTE_SEQUENCE_OPERATION_LENGTH,
        "control byte sequence exceeds native operand budget"
    );
    Ok(length)
}

/// The version in front of every serialized value: format 0.0 of Compact 0.38.0.
const SERIALIZED_VERSION: [u8; 2] = [0, 0];

#[derive(Clone, Copy)]
pub(in crate::control) enum WireOperation {
    Encode,
    Decode,
    Serialize,
    Deserialize,
}

pub(in crate::control) fn wire_width(ty: &ScalarType) -> Result<usize> {
    use ScalarType::*;
    Ok(match ty {
        Native | JubjubScalar => 32,
        Bool => 1,
        UInt(maximum) => maximum.bits().div_ceil(8) as usize,
        Bytes32 => 32,
        Bytes(length) => *length,
        Foreign(kind) if kind.role() != crate::foreign::ForeignRole::Point => 32,
        _ => bail!("wire codec requires a scalar or fixed bytes"),
    })
}

pub(in crate::control) fn scalar_wire_operation(
    operation: WireOperation,
    encoded: &str,
    count: usize,
) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    use crate::Expr;
    use ScalarType::*;
    let (token, length) = encoded
        .split_once(':')
        .ok_or_else(|| anyhow!("wire codec requires a type and byte length"))?;
    ensure!(count == 1, "wire codec requires one argument");
    let ty = ScalarType::parse(token)?;
    let length = canonical_byte_length(length)?;
    let width = wire_width(&ty)?;
    let version = SERIALIZED_VERSION.len();
    let offset = match operation {
        WireOperation::Encode | WireOperation::Decode => 0,
        WireOperation::Serialize | WireOperation::Deserialize => version,
    };
    ensure!(offset + width <= length, "wire codec frame is too short");
    let argument = Box::new(Expr::Reference { name: "0".into() });
    let version_bytes = Box::new(Expr::BytesLiteral {
        length: version,
        values: SERIALIZED_VERSION.to_vec(),
    });
    Ok(match operation {
        WireOperation::Encode => (
            vec![ty.clone()],
            byte_scalar_type(length),
            raw_encoding(&ty, width, length, argument)?,
        ),
        WireOperation::Decode => (
            vec![byte_scalar_type(length)],
            ty.clone(),
            raw_decoding(&ty, token, width, length, argument)?,
        ),
        WireOperation::Serialize => (
            vec![ty.clone()],
            byte_scalar_type(length),
            Expr::ConcatBytes {
                left_length: version,
                right_length: length - version,
                left: version_bytes,
                right: Box::new(raw_encoding(&ty, width, length - version, argument)?),
            },
        ),
        WireOperation::Deserialize => {
            let part = |start, end| {
                Box::new(Expr::SliceBytes {
                    value: argument.clone(),
                    length,
                    start,
                    end,
                })
            };
            let end = version + width;
            let payload = part(version, end);
            let value = match ty {
                JubjubScalar | Foreign(_) => canonical_decoding(&ty, token, width, payload)?,
                _ => raw_decoding(&ty, token, width, width, payload)?,
            };
            let value = if end == length {
                value
            } else {
                Expr::AssertThen {
                    condition: Box::new(Expr::Eq {
                        left: part(end, length),
                        right: Box::new(Expr::BytesLiteral {
                            length: length - end,
                            values: vec![0; length - end],
                        }),
                    }),
                    body: Box::new(value),
                }
            };
            let number = |value| {
                Box::new(Expr::FromBytes {
                    ty: "Native".into(),
                    length: version,
                    value,
                })
            };
            let checked = Expr::AssertThen {
                condition: Box::new(Expr::Eq {
                    left: number(part(0, version)),
                    right: number(version_bytes),
                }),
                body: Box::new(value),
            };
            (vec![byte_scalar_type(length)], ty.clone(), checked)
        }
    })
}

fn leading_bytes(value: Box<crate::Expr>, length: usize, end: usize) -> Box<crate::Expr> {
    if length == end {
        return value;
    }
    Box::new(crate::Expr::SliceBytes {
        value,
        length,
        start: 0,
        end,
    })
}

/// The raw encoding of a value, followed by zero bytes up to `length`.
fn raw_encoding(
    ty: &ScalarType,
    width: usize,
    length: usize,
    value: Box<crate::Expr>,
) -> Result<crate::Expr> {
    use crate::Expr;
    use ScalarType::*;
    let literal = |length, values| Box::new(Expr::BytesLiteral { length, values });
    let bytes = match ty {
        Native | JubjubScalar => Box::new(Expr::ToBytes32 { value }),
        Bool => Box::new(Expr::Select {
            condition: value,
            yes: literal(1, vec![1]),
            no: literal(1, vec![0]),
        }),
        UInt(_) => {
            let native = Box::new(Expr::Cast {
                ty: "Native".into(),
                value,
            });
            leading_bytes(Box::new(Expr::ToBytes32 { value: native }), 32, width)
        }
        Bytes32 | Bytes(_) => value,
        Foreign(_) => Box::new(Expr::ForeignToBytes { value }),
        _ => bail!("unsupported wire encoding kind"),
    };
    if width == length {
        return Ok(*bytes);
    }
    Ok(Expr::ConcatBytes {
        left_length: width,
        right_length: length - width,
        left: bytes,
        right: literal(length - width, vec![0; length - width]),
    })
}

/// Decode the leading bytes of a raw encoding. The bytes after the value are not read.
fn raw_decoding(
    ty: &ScalarType,
    token: &str,
    width: usize,
    length: usize,
    value: Box<crate::Expr>,
) -> Result<crate::Expr> {
    use crate::Expr;
    use ScalarType::*;
    let cast = |ty: &str, value| {
        Box::new(Expr::Cast {
            ty: ty.into(),
            value,
        })
    };
    let frame = leading_bytes(value, length, width);
    match ty {
        Bytes32 | Bytes(_) => Ok(*frame),
        Bool => Ok(Expr::Eq {
            left: cast(
                "UIntRange<2>",
                Box::new(Expr::ByteAt {
                    value: frame,
                    index: 0,
                }),
            ),
            right: Box::new(Expr::Uint {
                maximum: "1".into(),
                value: "1".into(),
            }),
        }),
        UInt(_) => Ok(*cast(
            token,
            Box::new(Expr::FromBytes {
                ty: "Native".into(),
                length: width,
                value: frame,
            }),
        )),
        Native => canonical_decoding(ty, token, width, frame),
        _ => reducing_decoding(ty, token, width, frame),
    }
}

/// Decode a prime field value modulo the field order. Several inputs give one value.
fn reducing_decoding(
    ty: &ScalarType,
    token: &str,
    length: usize,
    value: Box<crate::Expr>,
) -> Result<crate::Expr> {
    match ty {
        ScalarType::Native | ScalarType::JubjubScalar => Ok(crate::Expr::FromBytes {
            ty: token.into(),
            length,
            value,
        }),
        ScalarType::Foreign(kind) if kind.role() != crate::foreign::ForeignRole::Point => {
            Ok(crate::Expr::ForeignFromBytes {
                ty: token.into(),
                length,
                value,
            })
        }
        _ => bail!("reduceBytes requires a prime field type"),
    }
}

/// Decode a value and refuse every input but its one encoding.
fn canonical_decoding(
    ty: &ScalarType,
    token: &str,
    length: usize,
    value: Box<crate::Expr>,
) -> Result<crate::Expr> {
    use crate::Expr;
    const FIELD_BYTES: usize = 32;
    ensure!(length > 0, "fromBytes requires at least one byte");
    match ty {
        ScalarType::UInt(_) => {
            let native = canonical_decoding(&ScalarType::Native, "Native", length, value)?;
            return Ok(Expr::Cast {
                ty: token.into(),
                value: Box::new(native),
            });
        }
        // The point decoders refuse an encoding that is not canonical.
        ScalarType::JubjubPoint => {
            ensure!(length == 32, "fromBytes requires 32 bytes for JubjubPoint");
            return Ok(Expr::FromBytes32 {
                ty: token.into(),
                value,
            });
        }
        ScalarType::Foreign(kind) if kind.role() == crate::foreign::ForeignRole::Point => {
            ensure!(
                length == kind.byte_len(),
                "fromBytes requires {} bytes for {token}",
                kind.byte_len()
            );
            return Ok(Expr::ForeignFromBytes {
                ty: token.into(),
                length,
                value,
            });
        }
        _ => {}
    }
    if length < FIELD_BYTES {
        return reducing_decoding(ty, token, length, value);
    }
    let reference = |name: &str| Box::new(Expr::Reference { name: name.into() });
    let encoded = match ty {
        ScalarType::Native | ScalarType::JubjubScalar => Expr::ToBytes32 {
            value: reference("decoded"),
        },
        ScalarType::Foreign(_) => Expr::ForeignToBytes {
            value: reference("decoded"),
        },
        _ => bail!("fromBytes requires a numeric or curve type"),
    };
    let padding = length - FIELD_BYTES;
    let encoded = if padding == 0 {
        encoded
    } else {
        Expr::ConcatBytes {
            left_length: FIELD_BYTES,
            right_length: padding,
            left: Box::new(encoded),
            right: Box::new(Expr::BytesLiteral {
                length: padding,
                values: vec![0; padding],
            }),
        }
    };
    let decoded = reducing_decoding(ty, token, length, reference("frame"))?;
    Ok(Expr::Lets {
        bindings: vec![("frame".into(), *value), ("decoded".into(), decoded)],
        body: Box::new(Expr::AssertThen {
            condition: Box::new(Expr::Eq {
                left: Box::new(encoded),
                right: reference("frame"),
            }),
            body: reference("decoded"),
        }),
    })
}

fn byte_decoding_operation(
    canonical: bool,
    encoded: &str,
    count: usize,
) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    let (token, length) = encoded
        .split_once(':')
        .ok_or_else(|| anyhow!("byte decoding requires a type and byte length"))?;
    ensure!(count == 1, "byte decoding requires one argument");
    let ty = ScalarType::parse(token)?;
    let length = canonical_byte_length(length)?;
    let argument = Box::new(crate::Expr::Reference { name: "0".into() });
    let result = if canonical {
        canonical_decoding(&ty, token, length, argument)?
    } else {
        reducing_decoding(&ty, token, length, argument)?
    };
    Ok((vec![byte_scalar_type(length)], ty, result))
}

fn byte_argument(index: usize) -> Box<crate::Expr> {
    Box::new(crate::Expr::Reference {
        name: index.to_string(),
    })
}
pub(in crate::control) fn bytes_operation(
    operation: &str,
    count: usize,
) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    for (prefix, wire) in [
        ("encode:", WireOperation::Encode),
        ("decode:", WireOperation::Decode),
        ("serialize:", WireOperation::Serialize),
        ("deserialize:", WireOperation::Deserialize),
    ] {
        if let Some(encoded) = operation.strip_prefix(prefix) {
            return scalar_wire_operation(wire, encoded, count);
        }
    }
    if let Some(encoded) = operation.strip_prefix("fromBytes:") {
        return byte_decoding_operation(true, encoded, count);
    }
    if let Some(encoded) = operation.strip_prefix("reduceBytes:") {
        return byte_decoding_operation(false, encoded, count);
    }
    if let Some(encoded_type) = operation.strip_prefix("foreignToBytes:") {
        return foreign_to_bytes_operation(operation, encoded_type, count);
    }
    if let Some(encoded) = operation.strip_prefix("__byteAt:") {
        return byte_at_operation(encoded, count);
    }
    if let Some(encoded_length) = operation.strip_prefix("reverseBytes:") {
        return reverse_bytes_operation(encoded_length, count);
    }
    if let Some(encoded_length) = operation.strip_prefix("sha256:") {
        return sha256_operation(encoded_length, count);
    }
    if let Some(encoded_length) = operation.strip_prefix("sha512:") {
        return sha512_operation(encoded_length, count);
    }
    if operation == "keccak256:Secp256k1Point" {
        ensure!(count == 1, "typed Keccak point argument count");
        let point = crate::foreign::ForeignType::parse_source_name("Secp256k1Point")?;
        return Ok((
            vec![ScalarType::Foreign(point)],
            ScalarType::Bytes32,
            crate::Expr::Keccak256Secp256k1Point {
                value: byte_argument(0),
            },
        ));
    }
    if let Some(encoded_length) = operation.strip_prefix("keccak256:") {
        return keccak256_operation(encoded_length, count);
    }
    if let Some(encoded_bounds) = operation.strip_prefix("sliceBytes:") {
        return slice_bytes_operation(encoded_bounds, count);
    }
    if let Some(encoded_lengths) = operation.strip_prefix("concatBytes:") {
        return concat_bytes_operation(encoded_lengths, count);
    }
    fixed_byte_operation(operation, count)
}
fn foreign_to_bytes_operation(
    operation: &str,
    encoded_type: &str,
    count: usize,
) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    use crate::foreign::ForeignType;
    ensure!(count == 1, "foreignToBytes argument count");
    let ty = ForeignType::parse_source_name(encoded_type)?;
    ensure!(
        operation == format!("foreignToBytes:{}", ty.source_name()),
        "noncanonical foreignToBytes operation"
    );
    Ok((
        vec![ScalarType::Foreign(ty)],
        byte_scalar_type(ty.byte_len()),
        crate::Expr::ForeignToBytes {
            value: byte_argument(0),
        },
    ))
}

fn byte_at_operation(
    encoded: &str,
    count: usize,
) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    let (length, index) = match encoded.split_once(':') {
        Some((length, index)) => (canonical_index(length)?, canonical_index(index)?),
        None => (32, canonical_index(encoded)?),
    };
    ensure!(
        count == 1 && length <= scalars::MAX_BYTE_INDEX_LENGTH && index < length,
        "control byte index"
    );
    Ok((
        vec![byte_scalar_type(length)],
        ScalarType::parse("UIntRange<256>")?,
        crate::Expr::ByteAt {
            value: byte_argument(0),
            index,
        },
    ))
}

fn reverse_bytes_operation(
    encoded_length: &str,
    count: usize,
) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    let length = sequence_byte_length(encoded_length)?;
    ensure!(count == 1, "reverseBytes argument count");
    let ty = byte_scalar_type(length);
    Ok((
        vec![ty.clone()],
        ty,
        crate::Expr::ReverseBytes {
            length,
            value: byte_argument(0),
        },
    ))
}

fn sha256_operation(
    encoded_length: &str,
    count: usize,
) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    let length = canonical_byte_length(encoded_length)?;
    ensure!(count == 1, "sha256 argument count");
    Ok((
        vec![byte_scalar_type(length)],
        ScalarType::Bytes32,
        crate::Expr::Sha256 {
            length,
            value: byte_argument(0),
        },
    ))
}

fn sha512_operation(
    encoded_length: &str,
    count: usize,
) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    let length = canonical_byte_length(encoded_length)?;
    ensure!(count == 1, "sha512 argument count");
    Ok((
        vec![byte_scalar_type(length)],
        byte_scalar_type(64),
        crate::Expr::Sha512 {
            length,
            value: byte_argument(0),
        },
    ))
}

fn keccak256_operation(
    encoded_length: &str,
    count: usize,
) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    let length = canonical_byte_length(encoded_length)?;
    ensure!(count == 1, "keccak256 argument count");
    Ok((
        vec![byte_scalar_type(length)],
        byte_scalar_type(32),
        crate::Expr::Keccak256 {
            length,
            value: byte_argument(0),
        },
    ))
}

fn slice_bytes_operation(
    encoded_bounds: &str,
    count: usize,
) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    let fields = encoded_bounds.split(':').collect::<Vec<_>>();
    ensure!(fields.len() == 3, "sliceBytes operation encoding");
    let length = sequence_byte_length(fields[0])?;
    let start = sequence_byte_length(fields[1])?;
    let end = sequence_byte_length(fields[2])?;
    ensure!(
        count == 1 && start <= end && end <= length,
        "sliceBytes bounds"
    );
    Ok((
        vec![byte_scalar_type(length)],
        byte_scalar_type(end - start),
        crate::Expr::SliceBytes {
            length,
            value: byte_argument(0),
            start,
            end,
        },
    ))
}

fn concat_bytes_operation(
    encoded_lengths: &str,
    count: usize,
) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    let fields = encoded_lengths.split(':').collect::<Vec<_>>();
    ensure!(fields.len() == 2, "concatBytes operation encoding");
    let left_length = sequence_byte_length(fields[0])?;
    let right_length = sequence_byte_length(fields[1])?;
    let length = left_length
        .checked_add(right_length)
        .filter(|length| *length <= scalars::MAX_BYTE_SEQUENCE_OPERATION_LENGTH)
        .ok_or_else(|| anyhow!("concatBytes result exceeds the source byte limit"))?;
    ensure!(count == 2, "concatBytes argument count");
    Ok((
        vec![
            byte_scalar_type(left_length),
            byte_scalar_type(right_length),
        ],
        byte_scalar_type(length),
        crate::Expr::ConcatBytes {
            left_length,
            right_length,
            left: byte_argument(0),
            right: byte_argument(1),
        },
    ))
}
fn schnorr_challenge(count: usize) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    use crate::TransientHashOperand::Expression;
    use ScalarType::{JubjubPoint, Native};
    ensure!(
        (2..=crate::expression::evaluate::MAX_SCHNORR_MESSAGE_FIELDS + 2).contains(&count),
        "invalid Jubjub Schnorr challenge arity"
    );
    let mut parameters = vec![JubjubPoint, JubjubPoint];
    parameters.resize(count, Native);
    let mut values = Vec::with_capacity(count + 2);
    for point in 0..2 {
        for index in 0..2 {
            values.push(Expression(crate::Expr::JubjubCoordinate {
                point: byte_argument(point),
                index,
            }));
        }
    }
    values.extend((2..count).map(|index| Expression(*byte_argument(index))));
    Ok((parameters, Native, crate::Expr::TransientHash { values }))
}
fn fixed_byte_operation(
    operation: &str,
    count: usize,
) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    use ScalarType::{Bytes32, JubjubPoint, Native};
    Ok(match operation {
        "persistentHash32" => (
            vec![Bytes32],
            Bytes32,
            crate::Expr::PersistentHash32 {
                value: byte_argument(0),
            },
        ),
        "persistentHashVector32" => {
            ensure!((1..=32).contains(&count), "control byte hash vector size");
            (
                vec![Bytes32; count],
                Bytes32,
                crate::Expr::PersistentHashVector32 {
                    values: (0..count).map(|index| *byte_argument(index)).collect(),
                },
            )
        }
        "persistentHashNative" => (
            vec![Native],
            Bytes32,
            crate::Expr::PersistentHashNative {
                value: byte_argument(0),
            },
        ),
        "persistentHashNativeVector" => {
            ensure!((1..=32).contains(&count), "control field hash vector size");
            (
                vec![Native; count],
                Bytes32,
                crate::Expr::PersistentHashNativeVector {
                    values: (0..count).map(|index| *byte_argument(index)).collect(),
                },
            )
        }
        "jubjubSchnorrChallenge" => schnorr_challenge(count)?,
        "transientHashNativeVector" => {
            return curve_operation(&format!("transientHashNativeVector:{count}"));
        }
        "persistentHashPoint" => (
            vec![JubjubPoint],
            Bytes32,
            crate::Expr::PersistentHashNativeVector {
                values: vec![
                    crate::Expr::JubjubCoordinate {
                        point: byte_argument(0),
                        index: 0,
                    },
                    crate::Expr::JubjubCoordinate {
                        point: byte_argument(0),
                        index: 1,
                    },
                ],
            },
        ),
        "reverseBytes32" => (
            vec![Bytes32],
            Bytes32,
            crate::Expr::ReverseBytes32 {
                value: byte_argument(0),
            },
        ),
        "nativeToBytes32" | "jubjubScalarToBytes32" | "jubjubPointToBytes32" => (
            vec![match operation {
                "nativeToBytes32" => Native,
                "jubjubScalarToBytes32" => ScalarType::JubjubScalar,
                _ => JubjubPoint,
            }],
            Bytes32,
            crate::Expr::ToBytes32 {
                value: byte_argument(0),
            },
        ),
        "degradeToNative" => (
            vec![Bytes32],
            Native,
            crate::Expr::BytesField {
                value: byte_argument(0),
                index: 1,
            },
        ),
        _ => bail!("unsupported control byte operation '{operation}'"),
    })
}

#[cfg(test)]
#[test]
fn strict_deserialize_control_frames() -> anyhow::Result<()> {
    let cases: Vec<Json> =
        serde_json::from_str(include_str!("../../../../tests/strict-deserialize.json"))?;
    let published: Json = serde_json::from_str(include_str!(
        "../../../../tests/compact/serialization-v0.json"
    ))?;
    let mut accepted = Vec::new();
    for row in &cases {
        let name = row["entry"].as_str().unwrap();
        if name.starts_with("struct") {
            continue;
        }
        let token = if name == "booleanPadded" {
            "Bool".to_string()
        } else {
            name[..1].to_uppercase() + &name[1..]
        };
        let source = published["cases"]
            .as_array()
            .unwrap()
            .iter()
            .find(|case| case["id"] == row["id"])
            .unwrap_or(row);
        let bytes = hex::decode(source["bytes"].as_str().unwrap())?;
        let op = format!("deserialize:{token}:{}", bytes.len());
        let run = |frame| evaluate_operation(bytes_operation(&op, 1)?, vec![Value::Bytes(frame)]);
        run(vec![0; bytes.len()])?;
        match run(bytes) {
            Ok(_) => accepted.push(&row["id"]),
            Err(error) => assert!(
                format!("{error:#}").contains("helper assertion failed"),
                "{error:#}"
            ),
        }
    }
    assert!(accepted.is_empty(), "{accepted:?}");
    Ok(())
}

#[test]
fn byte_operations_pin_argument_order_and_rejections() {
    let operation = bytes_operation("concatBytes:2:1", 2).unwrap();
    let bytes = evaluate_operation(
        operation,
        vec![Value::Bytes(vec![4, 5]), Value::Bytes(vec![3])],
    )
    .unwrap();
    assert_eq!(bytes, Value::Bytes(vec![4, 5, 3]));
    for (operation, count, reason) in [
        ("concatBytes:2:1", 1, "concatBytes argument count"),
        ("sliceBytes:2:1:3", 1, "sliceBytes bounds"),
        ("sha256:4", 2, "sha256 argument count"),
        ("persistentHashVector32", 0, "control byte hash vector size"),
    ] {
        assert_eq!(
            bytes_operation(operation, count).err().unwrap().to_string(),
            reason
        );
    }
}
