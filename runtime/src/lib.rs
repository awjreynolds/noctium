//! Native execution of the bounded Noctium plan schema. No process or JavaScript API.
use crate::aggregates::Schema;
use crate::root_layout::{
    LogicalDepth, MAX_FIELDS, SEGMENT, join_root, root_depth, root_field, root_keys, split_root,
};
use anyhow::{Context, Result, anyhow, bail, ensure};
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use base_crypto::hash::HashOutput;
use base_crypto::repr::BinaryHashRepr;
use coin_structure::coin::{
    Info as ShieldedCoinInfo, Nonce, PublicAddress, PublicKey, ShieldedTokenType, TokenType,
    UnshieldedTokenType, UserAddress,
};
use coin_structure::contract::ContractAddress;
use coin_structure::transfer::{Recipient, SenderEvidence};
use ledger::{construct::PreTranscript, structure::LedgerParameters};
use num_bigint::BigUint;
use onchain_runtime::result_mode::{GatherEvent, ResultModeGather};
use onchain_runtime::{
    context::QueryContext,
    ops::{Key, Op, VersionedLogItem},
    result_mode::ResultModeVerify,
    state::{ChargedState, StateValue},
    transcript::Transcript,
};
use serde::Deserialize;
use serde_json::Value as Json;
use sha2::{Digest, Sha256};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
};
use storage::{arena::Sp, db::InMemoryDB, storage::HashMap};
use transient_crypto::{
    curve::{EmbeddedFr, EmbeddedGroupAffine, Fr},
    fab::{AlignedValueExt, AlignmentExt, ValueReprAlignedValue},
    hash::transient_hash,
    merkle_tree::MerkleTree,
    proofs::{KeyLocation, ProofPreimage},
    repr::FieldRepr,
};

pub const LEDGER_REVISION: &str = "e95ea686c5c586be7607af360b24f8e296cf6114";
pub const ZKIR_REVISION: &str = profile::REVISION;
pub const MAX_HASH_TO_CURVE_FIELDS: usize = 1024;
pub const MAX_TRANSIENT_HASH_FIELDS: usize = 1024;
pub(crate) const MAX_SCHNORR_MESSAGE_FIELDS: usize = aggregates::MAX_SEQUENCE;
pub const MODULUS: &str =
    "52435875175126190479447740508185965837690552500527637822603658699938581184513";
pub type Db = InMemoryDB;
pub type Program = Vec<Op<ResultModeVerify, Db>>;

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Native(Fr),
    Bool(bool),
    UInt { number: BigUint, maximum: BigUint },
    Bytes(Vec<u8>),
    OpaqueBytes(Vec<u8>),
    BinaryKey(Vec<u8>),
    OpaqueString(String),
    JubjubScalar(EmbeddedFr),
    JubjubPoint(EmbeddedGroupAffine),
    Foreign(foreign::ForeignValue),
}
impl Value {
    fn field(&self) -> Result<Fr> {
        match self {
            Self::Native(n) => Ok(*n),
            _ => bail!("expected Native value"),
        }
    }
    fn boolean(&self) -> Result<bool> {
        match self {
            Self::Bool(b) => Ok(*b),
            _ => bail!("expected Bool value"),
        }
    }
    fn jubjub_scalar(&self) -> Result<EmbeddedFr> {
        match self {
            Self::JubjubScalar(value) => Ok(*value),
            _ => bail!("expected JubjubScalar value"),
        }
    }
    fn jubjub_point(&self) -> Result<EmbeddedGroupAffine> {
        match self {
            Self::JubjubPoint(value) => Ok(*value),
            _ => bail!("expected JubjubPoint value"),
        }
    }
}
pub fn canonical_field(text: &str) -> Result<Fr> {
    ensure!(
        !text.is_empty()
            && text.len() <= MODULUS.len()
            && text.bytes().all(|b| b.is_ascii_digit())
            && (text == "0" || !text.starts_with('0')),
        "Native input must be a canonical decimal string"
    );
    let n =
        BigUint::parse_bytes(text.as_bytes(), 10).ok_or_else(|| anyhow!("invalid Native input"))?;
    ensure!(
        n < BigUint::parse_bytes(MODULUS.as_bytes(), 10).unwrap(),
        "Native input out of range"
    );
    Fr::from_le_bytes(&n.to_bytes_le()).ok_or_else(|| anyhow!("invalid Native encoding"))
}
pub fn field_decimal(n: Fr) -> String {
    BigUint::from_bytes_le(&n.as_le_bytes()).to_str_radix(10)
}
pub fn field_value(n: Fr) -> AlignedValue {
    AlignedValue {
        value: FabValue(vec![n.into()]),
        alignment: Alignment::singleton(AlignmentAtom::Field),
    }
}
fn aligned_bytes(value: &Value) -> Result<AlignedValue> {
    value.validate()?;
    let Value::Bytes(bytes) = value else {
        bail!("expected bytes value")
    };
    Ok(AlignedValue {
        value: FabValue(vec![ValueAtom::from(bytes.as_slice())]),
        alignment: Alignment::singleton(AlignmentAtom::Bytes {
            length: bytes.len() as u32,
        }),
    })
}

fn aligned_opaque_bytes(value: &Value) -> Result<AlignedValue> {
    value.validate()?;
    if let Value::BinaryKey(bytes) = value {
        return aligned_compressed_atom(scalars::binary_key_atom(bytes)?);
    }
    let Value::OpaqueBytes(bytes) = value else {
        bail!("expected opaque bytes value")
    };
    aligned_compressed_atom(scalars::opaque_bytes_atom(bytes)?)
}

fn aligned_opaque_string(value: &Value) -> Result<AlignedValue> {
    value.validate()?;
    let Value::OpaqueString(text) = value else {
        bail!("expected opaque string value")
    };
    aligned_compressed_atom(scalars::opaque_string_atom(text)?)
}

fn aligned_compressed_atom(atom: ValueAtom) -> Result<AlignedValue> {
    AlignedValue::new(
        FabValue(vec![atom]),
        Alignment::singleton(AlignmentAtom::Compress),
    )
    .ok_or_else(|| anyhow!("invalid opaque compressed alignment"))
}

fn claim_hash_output(value: Value, label: &str) -> Result<HashOutput> {
    let Value::Bytes(bytes) = value else {
        bail!("{label} must be Bytes32")
    };
    ensure!(bytes.len() == 32, "{label} must be Bytes32");
    let bytes: [u8; 32] = bytes
        .try_into()
        .map_err(|_| anyhow!("{label} must be Bytes32"))?;
    Ok(HashOutput(bytes))
}

fn explicit_shielded_recipient(
    is_contract: &Expr,
    recipient: &Expr,
    env: &Environment,
) -> Result<Recipient> {
    let is_contract = evaluate(is_contract, env)?.boolean()?;
    let recipient = claim_hash_output(evaluate(recipient, env)?, "shielded recipient")?;
    Ok(if is_contract {
        Recipient::Contract(ContractAddress(recipient))
    } else {
        Recipient::User(PublicKey(recipient))
    })
}

fn byte_alignment_length(alignment: &str) -> Result<Option<usize>> {
    if alignment == "bytes32" {
        return Ok(Some(32));
    }
    let Some(length) = alignment.strip_prefix("bytes:") else {
        return Ok(None);
    };
    ensure!(
        !length.is_empty()
            && length.bytes().all(|byte| byte.is_ascii_digit())
            && (length == "0" || !length.starts_with('0')),
        "noncanonical byte alignment length"
    );
    let length = length.parse::<usize>()?;
    ensure!(
        length <= scalars::MAX_BYTE_SEQUENCE_OPERATION_LENGTH && length != 32,
        "byte alignment length outside the source limit"
    );
    Ok(Some(length))
}

pub(crate) fn byte_projection_bindings(name: &str, length: usize) -> Result<Vec<(String, String)>> {
    ensure!(
        length <= scalars::MAX_BYTE_SEQUENCE_OPERATION_LENGTH,
        "byte length exceeds compiler limit"
    );
    let chunks = length.div_ceil(31);
    (0..chunks)
        .map(|index| {
            let remainder = length % 31;
            let width = if index == 0 && remainder != 0 {
                remainder
            } else {
                31
            };
            let exclusive = BigUint::from(1u8) << (width * 8);
            Ok((
                format!("_noctium_bytes_{name}_{index}"),
                format!("UIntRange<{}>", exclusive.to_str_radix(10)),
            ))
        })
        .collect()
}

fn evaluated_bytes(value: &Expr, length: usize, env: &Environment) -> Result<Vec<u8>> {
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

/// A Bool or UInt in the byte width of its type, little-endian.
fn aligned_number(value: &Value, width: usize) -> Result<AlignedValue> {
    let atom = ValueAtom(value.field_encoding()?.as_le_bytes()).normalize();
    ensure!(
        width > 0 && atom.0.len() <= width,
        "value does not fit its byte width"
    );
    Ok(AlignedValue {
        value: FabValue(vec![atom]),
        alignment: Alignment::singleton(AlignmentAtom::Bytes {
            length: width as u32,
        }),
    })
}

fn aligned(value: &Value, alignment: &str) -> Result<AlignedValue> {
    if let Some(length) = byte_alignment_length(alignment)? {
        return match value {
            Value::Bytes(bytes) => {
                ensure!(bytes.len() == length, "byte alignment length mismatch");
                aligned_bytes(value)
            }
            Value::Native(_) | Value::Bool(_) | Value::UInt { .. } => aligned_number(value, length),
            _ => bail!("byte alignment requires bytes or a number"),
        };
    }
    match alignment {
        "compress" => match value {
            Value::OpaqueBytes(_) | Value::BinaryKey(_) => aligned_opaque_bytes(value),
            Value::OpaqueString(_) => aligned_opaque_string(value),
            _ => bail!("Compress alignment requires an opaque byte or string value"),
        },
        "nativeFields" if matches!(value, Value::JubjubPoint(_)) => aligned_curve(value),
        "field" if matches!(value, Value::JubjubScalar(_)) => aligned_curve(value),
        "field" => Ok(field_value(value.field_encoding()?)),
        "foreign" => match value {
            Value::Foreign(_) => aligned_curve(value),
            _ => bail!("foreign alignment requires a foreign value"),
        },
        "bit" => Ok(AlignedValue {
            value: FabValue(vec![ValueAtom(if value.boolean()? {
                vec![1]
            } else {
                vec![]
            })]),
            alignment: Alignment::singleton(AlignmentAtom::Bytes { length: 1 }),
        }),
        "u64" => {
            let Value::UInt { number, maximum } = value else {
                bail!("counter alignment requires UInt64")
            };
            ensure!(
                *maximum == BigUint::from(u64::MAX),
                "counter alignment requires UInt64"
            );
            let number =
                u64::try_from(number.clone()).map_err(|_| anyhow!("counter value exceeds u64"))?;
            Ok(number.into())
        }
        _ => bail!("unsupported alignment"),
    }
}
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(tag = "tag", rename_all = "lowercase", deny_unknown_fields)]
pub enum Expr {
    Constant {
        value: String,
    },
    #[serde(rename = "foreignConstant")]
    ForeignConstant {
        #[serde(rename = "type")]
        ty: String,
        encoding: Vec<String>,
    },
    #[serde(rename = "foreignUnary")]
    ForeignUnary {
        operation: String,
        value: Box<Expr>,
    },
    #[serde(rename = "foreignBinary")]
    ForeignBinary {
        operation: String,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    #[serde(rename = "foreignToBytes")]
    ForeignToBytes {
        value: Box<Expr>,
    },
    #[serde(rename = "foreignFromBytes")]
    ForeignFromBytes {
        #[serde(rename = "type")]
        ty: String,
        length: usize,
        value: Box<Expr>,
    },
    Bool {
        value: bool,
    },
    #[serde(rename = "opaqueEmpty")]
    OpaqueEmpty {
        #[serde(rename = "type")]
        ty: String,
    },
    Uint {
        maximum: String,
        value: String,
    },
    Uadd {
        left: Box<Expr>,
        right: Box<Expr>,
        maximum: String,
    },
    Usub {
        left: Box<Expr>,
        right: Box<Expr>,
        maximum: String,
    },
    Umul {
        left: Box<Expr>,
        right: Box<Expr>,
        maximum: String,
    },
    Sub {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Inv {
        value: Box<Expr>,
    },
    #[serde(rename = "toBytes32")]
    ToBytes32 {
        value: Box<Expr>,
    },
    #[serde(rename = "reverseBytes32")]
    ReverseBytes32 {
        value: Box<Expr>,
    },
    #[serde(rename = "bytesLiteral")]
    BytesLiteral {
        length: usize,
        values: Vec<u8>,
    },
    #[serde(rename = "reverseBytes")]
    ReverseBytes {
        length: usize,
        value: Box<Expr>,
    },
    Sha256 {
        length: usize,
        value: Box<Expr>,
    },
    Sha512 {
        length: usize,
        value: Box<Expr>,
    },
    #[serde(rename = "sha512Fab")]
    Sha512Fab {
        schema: Json,
        values: Vec<FabHashInput>,
    },
    #[serde(rename = "keccak256Fab")]
    Keccak256Fab {
        schema: Json,
        values: Vec<FabHashInput>,
    },
    #[serde(rename = "hashToCurveFab")]
    HashToCurveFab {
        schema: Json,
        values: Vec<FabHashInput>,
    },
    Keccak256 {
        length: usize,
        value: Box<Expr>,
    },
    #[serde(rename = "keccak256Secp256k1Point")]
    Keccak256Secp256k1Point {
        value: Box<Expr>,
    },
    #[serde(rename = "sliceBytes")]
    SliceBytes {
        length: usize,
        value: Box<Expr>,
        start: usize,
        end: usize,
    },
    #[serde(rename = "concatBytes")]
    ConcatBytes {
        #[serde(rename = "leftLength")]
        left_length: usize,
        #[serde(rename = "rightLength")]
        right_length: usize,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    #[serde(rename = "fromBytes32")]
    FromBytes32 {
        #[serde(rename = "type")]
        ty: String,
        value: Box<Expr>,
    },
    #[serde(rename = "fromBytes")]
    FromBytes {
        #[serde(rename = "type")]
        ty: String,
        length: usize,
        value: Box<Expr>,
    },
    Cast {
        #[serde(rename = "type")]
        ty: String,
        value: Box<Expr>,
    },
    Reference {
        name: String,
    },
    #[serde(rename = "byteAt")]
    ByteAt {
        value: Box<Expr>,
        index: usize,
    },
    #[serde(rename = "bytesField")]
    BytesField {
        value: Box<Expr>,
        index: usize,
    },
    #[serde(rename = "foreignEncodedField")]
    ForeignEncodedField {
        value: Box<Expr>,
        index: usize,
    },
    #[serde(rename = "persistentHash32")]
    PersistentHash32 {
        value: Box<Expr>,
    },
    #[serde(rename = "bytes32Literal")]
    Bytes32Literal {
        values: Vec<u8>,
    },
    #[serde(rename = "persistentHashVector32")]
    PersistentHashVector32 {
        values: Vec<Expr>,
    },
    #[serde(rename = "persistentHashNative")]
    PersistentHashNative {
        value: Box<Expr>,
    },
    #[serde(rename = "persistentHashNativeVector")]
    PersistentHashNativeVector {
        values: Vec<Expr>,
    },
    #[serde(rename = "persistentHashFab")]
    PersistentHashFab {
        schema: Json,
        values: Vec<FabHashInput>,
    },
    #[serde(rename = "persistentCommitFab")]
    PersistentCommitFab {
        schema: Json,
        opening: Box<Expr>,
        values: Vec<FabHashInput>,
    },
    #[serde(rename = "transientCommitFab")]
    TransientCommitFab {
        schema: Json,
        opening: Box<Expr>,
        values: Vec<FabHashInput>,
    },
    #[serde(rename = "transientHashFab")]
    TransientHashFab {
        schema: Json,
        values: Vec<FabHashInput>,
    },
    #[serde(rename = "transientHash")]
    TransientHash {
        values: Vec<TransientHashOperand>,
    },
    #[serde(rename = "hashToCurve")]
    HashToCurve {
        values: Vec<Expr>,
    },
    #[serde(rename = "jubjubScalarFromNative")]
    JubjubScalarFromNative {
        value: Box<Expr>,
    },
    #[serde(rename = "jubjubScalarToNative")]
    JubjubScalarToNative {
        value: Box<Expr>,
    },
    #[serde(rename = "jubjubMulGenerator")]
    JubjubMulGenerator {
        scalar: Box<Expr>,
    },
    #[serde(rename = "jubjubMul")]
    JubjubMul {
        point: Box<Expr>,
        scalar: Box<Expr>,
    },
    #[serde(rename = "jubjubAdd")]
    JubjubAdd {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    #[serde(rename = "jubjubNeg")]
    JubjubNeg {
        point: Box<Expr>,
    },
    #[serde(rename = "jubjubCoordinate")]
    JubjubCoordinate {
        point: Box<Expr>,
        index: usize,
    },
    #[serde(rename = "jubjubFromCoordinates")]
    JubjubFromCoordinates {
        x: Box<Expr>,
        y: Box<Expr>,
    },
    Let {
        name: String,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    Lets {
        bindings: Vec<(String, Expr)>,
        body: Box<Expr>,
    },
    #[serde(rename = "assertThen")]
    AssertThen {
        condition: Box<Expr>,
        body: Box<Expr>,
    },
    Add {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Mul {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Ult {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Eq {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    #[serde(rename = "boolAnd")]
    BoolAnd {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    #[serde(rename = "boolOr")]
    BoolOr {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    #[serde(rename = "boolXor")]
    BoolXor {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Select {
        condition: Box<Expr>,
        yes: Box<Expr>,
        no: Box<Expr>,
    },
    Poseidon2 {
        domain: String,
        left: Box<Expr>,
        right: Box<Expr>,
    },
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(tag = "tag", rename_all = "camelCase", deny_unknown_fields)]
pub enum FabHashInput {
    Bytes {
        length: usize,
        value: Box<Expr>,
    },
    Bool {
        value: Box<Expr>,
    },
    Uint {
        maximum: String,
        value: Box<Expr>,
    },
    EnumTag {
        id: String,
        maximum: String,
        value: Box<Expr>,
    },
    Native {
        value: Box<Expr>,
    },
    Curve {
        #[serde(rename = "type")]
        ty: String,
        value: Box<Expr>,
    },
}

pub type Environment = BTreeMap<String, Value>;

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(untagged)]
pub enum TransientHashOperand {
    OpaqueProjection(OpaqueProjection),
    Expression(Expr),
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(tag = "tag", deny_unknown_fields)]
pub enum OpaqueProjection {
    #[serde(rename = "opaqueProjection")]
    OpaqueProjection { value: Box<Expr> },
}

#[derive(Debug)]
struct UnboundReference(String);

impl std::fmt::Display for UnboundReference {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "unbound reference '{}'", self.0)
    }
}

impl std::error::Error for UnboundReference {}

fn unbound_reference(error: &anyhow::Error) -> Option<&str> {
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

/// The ledger alignment of each field of a curve value: a byte width, or none for a Field.
fn curve_field_widths(ty: &ScalarType) -> Result<Vec<Option<usize>>> {
    Ok(match ty {
        ScalarType::JubjubScalar => vec![None],
        ScalarType::JubjubPoint => vec![None, None],
        ScalarType::Foreign(ty) => ty.field_widths(),
        _ => bail!("unsupported curve alignment"),
    })
}

fn aligned_fab_curve_bytes(value: Fr, width: usize) -> Result<AlignedValue> {
    let bytes = BigUint::from_bytes_le(&value.as_le_bytes()).to_bytes_le();
    ensure!(
        bytes.len() <= width,
        "FAB curve limb exceeds its byte alignment"
    );
    AlignedValue::new(
        FabValue(vec![ValueAtom(bytes).normalize()]),
        Alignment::singleton(AlignmentAtom::Bytes {
            length: u32::try_from(width)?,
        }),
    )
    .ok_or_else(|| anyhow!("invalid FAB curve byte alignment"))
}

/// Encode a curve value as the ledger stores and hashes it.
fn aligned_curve(value: &Value) -> Result<AlignedValue> {
    value.validate()?;
    let fields = typed_scalar_fields(value)?;
    let widths = curve_field_widths(&value.scalar_type())?;
    ensure!(
        fields.len() == widths.len(),
        "curve alignment field count differs from native encoding"
    );
    let parts = fields
        .into_iter()
        .zip(widths)
        .map(|(field, width)| match width {
            None => Ok(field_value(field)),
            Some(width) => aligned_fab_curve_bytes(field, width),
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(AlignedValue::concat(&parts))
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
fn valid_transient_hash_size(values: &[TransientHashOperand]) -> bool {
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

fn unsigned_less_than(left: &Value, right: &Value) -> Result<Value> {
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
    let result = match expr {
        Expr::Uint { maximum, value } => scalars::unsigned_literal(maximum, value)?,
        Expr::Uadd {
            left,
            right,
            maximum,
        } => scalars::unsigned_arithmetic(
            scalars::UnsignedOp::Add,
            evaluate(left, env)?,
            evaluate(right, env)?,
            maximum,
        )?,
        Expr::Usub {
            left,
            right,
            maximum,
        } => scalars::unsigned_arithmetic(
            scalars::UnsignedOp::Sub,
            evaluate(left, env)?,
            evaluate(right, env)?,
            maximum,
        )
        .map_err(|error| match (&**left, &**right) {
            (Expr::Reference { name: a }, Expr::Reference { name: b })
                if error.to_string() == "unsigned subtraction underflow" =>
            {
                error.context(SubtractionGuard(format!("when {b} <= {a}")))
            }
            _ => error,
        })?,
        Expr::Umul {
            left,
            right,
            maximum,
        } => scalars::unsigned_arithmetic(
            scalars::UnsignedOp::Mul,
            evaluate(left, env)?,
            evaluate(right, env)?,
            maximum,
        )?,
        Expr::Let { name, value, body } => {
            let value = evaluate(value, env)?;
            let mut local = env.clone();
            local.insert(name.clone(), value);
            evaluate(body, &local)?
        }
        Expr::Lets { bindings, body } => {
            let mut local = env.clone();
            for (name, value) in bindings {
                let value = evaluate(value, &local)?;
                local.insert(name.clone(), value);
            }
            evaluate(body, &local)?
        }
        Expr::AssertThen { condition, body } => {
            ensure!(
                evaluate(condition, env)?.boolean()?,
                "helper assertion failed"
            );
            evaluate(body, env)?
        }
        Expr::Cast { ty, value } => evaluate(value, env)?.cast(&ScalarType::parse(ty)?)?,
        Expr::Sub { left, right } => {
            Value::Native(evaluate(left, env)?.field()? - evaluate(right, env)?.field()?)
        }
        Expr::Constant { value } => Value::Native(canonical_field(value)?),
        Expr::ForeignConstant { ty, encoding } => {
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
            Value::Foreign(foreign::ForeignValue::decode(ty, &encoded)?)
        }
        Expr::ForeignUnary { operation, value } => {
            let Value::Foreign(value) = evaluate(value, env)? else {
                bail!("foreign unary operation requires a foreign value")
            };
            Value::Foreign(value.unary(foreign::ForeignUnaryOp::parse(operation)?)?)
        }
        Expr::ForeignBinary {
            operation,
            left,
            right,
        } => {
            let Value::Foreign(left) = evaluate(left, env)? else {
                bail!("foreign binary operation requires foreign operands")
            };
            let Value::Foreign(right) = evaluate(right, env)? else {
                bail!("foreign binary operation requires foreign operands")
            };
            Value::Foreign(left.binary(foreign::ForeignBinaryOp::parse(operation)?, &right)?)
        }
        Expr::ForeignToBytes { value } => {
            let Value::Foreign(value) = evaluate(value, env)? else {
                bail!("foreign ToBytes requires a foreign value")
            };
            Value::Bytes(value.to_bytes()?)
        }
        Expr::ForeignFromBytes { ty, length, value } => {
            ensure!(
                *length <= scalars::MAX_BYTE_OPERATION_LENGTH,
                "byte length exceeds compiler limit"
            );
            let ScalarType::Foreign(ty) = ScalarType::parse(ty)? else {
                bail!("foreign FromBytes requires a foreign source type")
            };
            let Value::Bytes(bytes) = evaluate(value, env)? else {
                bail!("foreign FromBytes requires bytes")
            };
            ensure!(
                bytes.len() == *length,
                "foreign byte operand length mismatch"
            );
            Value::Foreign(foreign::ForeignValue::from_bytes_reducing(ty, &bytes)?)
        }
        Expr::Bool { value } => Value::Bool(*value),
        Expr::OpaqueEmpty { ty } => match ScalarType::parse(ty)? {
            ScalarType::OpaqueBytes => Value::OpaqueBytes(Vec::new()),
            ScalarType::OpaqueString => Value::OpaqueString(String::new()),
            _ => bail!("opaqueEmpty requires OpaqueBytes or OpaqueString"),
        },
        Expr::Reference { name } => env
            .get(name)
            .cloned()
            .ok_or_else(|| anyhow::Error::new(UnboundReference(name.clone())))?,
        Expr::ByteAt { value, index } => {
            let Value::Bytes(bytes) = evaluate(value, env)? else {
                bail!("byte projection requires bytes")
            };
            ensure!(
                bytes.len() <= scalars::MAX_BYTE_INDEX_LENGTH,
                "byte indexing exceeds compiler limit"
            );
            let byte = bytes
                .get(*index)
                .ok_or_else(|| anyhow!("byte index out of range"))?;
            Value::UInt {
                number: BigUint::from(*byte),
                maximum: BigUint::from(255u16),
            }
        }
        Expr::BytesField { value, index } => {
            let value = aligned_bytes(&evaluate(value, env)?)?;
            let mut fields = Vec::new();
            value.value_only_field_repr(&mut fields);
            Value::Native(
                *fields
                    .get(*index)
                    .ok_or_else(|| anyhow!("byte field index out of range"))?,
            )
        }
        Expr::ForeignEncodedField { value, index } => {
            let Value::Foreign(value) = evaluate(value, env)? else {
                bail!("foreign encoded field projection requires a foreign value")
            };
            let encoded = value.encode()?;
            Value::Native(
                *encoded
                    .get(*index)
                    .ok_or_else(|| anyhow!("foreign encoded field index out of range"))?,
            )
        }
        Expr::Bytes32Literal { values } => {
            ensure!(
                values.len() == 32,
                "Bytes32 literal must contain exactly 32 bytes"
            );
            Value::Bytes(values.clone())
        }
        Expr::BytesLiteral { length, values } => {
            ensure!(
                *length <= scalars::MAX_BYTE_LITERAL_LENGTH,
                "byte length exceeds compiler limit"
            );
            ensure!(values.len() == *length, "byte literal length mismatch");
            Value::Bytes(values.clone())
        }
        Expr::PersistentHash32 { value } => {
            persistent_hash(aligned(&evaluate(value, env)?, "bytes32")?)?
        }
        Expr::PersistentHashVector32 { values } => {
            ensure!(
                (1..=32).contains(&values.len()),
                "persistent hash vector must contain 1 to 32 Bytes32 values"
            );
            let parts = values
                .iter()
                .map(|value| aligned(&evaluate(value, env)?, "bytes32"))
                .collect::<Result<Vec<_>>>()?;
            persistent_hash(AlignedValue::concat(&parts))?
        }
        Expr::PersistentHashNative { value } => {
            persistent_hash(field_value(evaluate(value, env)?.field()?))?
        }
        Expr::PersistentHashNativeVector { values } => {
            ensure!(
                (1..=32).contains(&values.len()),
                "Native persistent hash vector must contain 1 to 32 fields"
            );
            let parts = values
                .iter()
                .map(|value| Ok(field_value(evaluate(value, env)?.field()?)))
                .collect::<Result<Vec<_>>>()?;
            persistent_hash(AlignedValue::concat(&parts))?
        }
        Expr::PersistentHashFab { schema, values } => persistent_hash_fab(schema, values, env)?,
        Expr::PersistentCommitFab {
            schema,
            opening,
            values,
        } => persistent_commit_fab(schema, opening, values, env)?,
        Expr::TransientCommitFab {
            schema,
            opening,
            values,
        } => transient_commit_fab(schema, opening, values, env)?,
        Expr::TransientHashFab { schema, values } => transient_hash_fab(schema, values, env)?,
        Expr::TransientHash { values } => {
            ensure!(
                valid_transient_hash_size(values),
                "transient hash field vector exceeds compiler limit"
            );
            let fields = values
                .iter()
                .map(|operand| match operand {
                    TransientHashOperand::Expression(value) => evaluate(value, env)?.field(),
                    TransientHashOperand::OpaqueProjection(
                        OpaqueProjection::OpaqueProjection { value },
                    ) => {
                        let value = evaluate(value, env)?;
                        let aligned = match &value {
                            Value::OpaqueBytes(_) | Value::BinaryKey(_) => {
                                aligned_opaque_bytes(&value)?
                            }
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
            Value::Native(transient_hash(&fields))
        }
        Expr::HashToCurve { values } => {
            ensure!(
                values.len() <= MAX_HASH_TO_CURVE_FIELDS,
                "hash-to-curve field vector exceeds compiler limit"
            );
            let fields = values
                .iter()
                .map(|value| evaluate(value, env)?.field())
                .collect::<Result<Vec<_>>>()?;
            Value::JubjubPoint(transient_crypto::hash::hash_to_curve(fields.as_slice()))
        }
        Expr::JubjubScalarFromNative { value } => {
            Value::JubjubScalar(jubjub::reduce_scalar(evaluate(value, env)?.field()?)?)
        }
        Expr::Inv { value } => match evaluate(value, env)? {
            Value::Native(value) => {
                ensure!(value != Fr::from(0u64), "cannot invert zero");
                Value::Native(Fr::from(1u64) / value)
            }
            Value::JubjubScalar(value) => {
                ensure!(value != EmbeddedFr::from(0u64), "cannot invert zero");
                Value::JubjubScalar(EmbeddedFr::from(1u64) / value)
            }
            _ => bail!("inverse requires Native or JubjubScalar"),
        },
        Expr::ToBytes32 { value } => Value::Bytes(match evaluate(value, env)? {
            Value::Native(value) => value.as_le_bytes(),
            Value::JubjubScalar(value) => value.as_le_bytes(),
            Value::JubjubPoint(value) => jubjub::to_bytes(value)?.to_vec(),
            _ => bail!("toBytes32 requires Native, JubjubScalar or JubjubPoint"),
        }),
        Expr::ReverseBytes32 { value } => {
            let Value::Bytes(mut bytes) = evaluate(value, env)? else {
                bail!("reverseBytes32 requires Bytes32")
            };
            ensure!(bytes.len() == 32, "reverseBytes32 requires 32 bytes");
            bytes.reverse();
            Value::Bytes(bytes)
        }
        Expr::ReverseBytes { length, value } => {
            let mut bytes = evaluated_sequence_bytes(value, *length, env)?;
            bytes.reverse();
            Value::Bytes(bytes)
        }
        Expr::Sha256 { length, value } => {
            let bytes = zeroize::Zeroizing::new(evaluated_operation_bytes(value, *length, env)?);
            Value::Bytes(Sha256::digest(bytes.as_slice()).to_vec())
        }
        Expr::Sha512 { length, value } => Value::Bytes(
            sha2::Sha512::digest(evaluated_operation_bytes(value, *length, env)?).to_vec(),
        ),
        Expr::Sha512Fab { schema, values } => {
            let preimage = zeroize::Zeroizing::new(
                ValueReprAlignedValue(aligned_fab_payload(
                    schema,
                    values,
                    env,
                    aggregates::MAX_FAB_OPERANDS,
                )?)
                .binary_vec(),
            );
            Value::Bytes(sha2::Sha512::digest(preimage.as_slice()).to_vec())
        }
        Expr::Keccak256Fab { schema, values } => {
            let preimage = zeroize::Zeroizing::new(
                ValueReprAlignedValue(aligned_fab_payload(
                    schema,
                    values,
                    env,
                    aggregates::MAX_FAB_OPERANDS,
                )?)
                .binary_vec(),
            );
            Value::Bytes(sha3::Keccak256::digest(preimage.as_slice()).to_vec())
        }
        Expr::HashToCurveFab { schema, values } => hash_to_curve_fab(schema, values, env)?,
        Expr::Keccak256 { length, value } => Value::Bytes(
            sha3::Keccak256::digest(evaluated_operation_bytes(value, *length, env)?).to_vec(),
        ),
        Expr::Keccak256Secp256k1Point { value } => {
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
            Value::Bytes(sha3::Keccak256::digest(preimage).to_vec())
        }
        Expr::SliceBytes {
            length,
            value,
            start,
            end,
        } => {
            ensure!(
                start <= end && *end <= *length,
                "byte slice bounds are invalid"
            );
            let bytes = evaluated_sequence_bytes(value, *length, env)?;
            Value::Bytes(bytes[*start..*end].to_vec())
        }
        Expr::ConcatBytes {
            left_length,
            right_length,
            left,
            right,
        } => {
            ensure!(
                left_length
                    .checked_add(*right_length)
                    .is_some_and(|length| length <= scalars::MAX_BYTE_SEQUENCE_OPERATION_LENGTH),
                "concatenated byte length exceeds compiler limit"
            );
            let mut bytes = evaluated_bytes(left, *left_length, env)?;
            bytes.extend(evaluated_bytes(right, *right_length, env)?);
            Value::Bytes(bytes)
        }
        Expr::FromBytes32 { ty, value } => {
            let Value::Bytes(bytes) = evaluate(value, env)? else {
                bail!("fromBytes32 requires Bytes32")
            };
            ensure!(bytes.len() == 32, "fromBytes32 requires 32 bytes");
            match ScalarType::parse(ty)? {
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
            }
        }
        Expr::FromBytes { ty, length, value } => {
            let value = evaluate(value, env)?;
            ensure!(
                *length <= scalars::MAX_BYTE_OPERATION_LENGTH,
                "byte length exceeds compiler limit"
            );
            let Value::Bytes(bytes) = value else {
                bail!("fromBytes requires bytes")
            };
            ensure!(bytes.len() == *length, "fromBytes operand length mismatch");
            match ScalarType::parse(ty)? {
                ScalarType::Native => {
                    let modulus = BigUint::parse_bytes(MODULUS.as_bytes(), 10).unwrap();
                    let number = BigUint::from_bytes_le(&bytes) % modulus;
                    Value::Native(canonical_field(&number.to_str_radix(10))?)
                }
                ScalarType::JubjubScalar => Value::JubjubScalar(jubjub::reduce_bytes(&bytes)?),
                _ => bail!("fromBytes requires Native or JubjubScalar"),
            }
        }
        Expr::JubjubScalarToNative { value } => Value::Native(jubjub::scalar_native(
            evaluate(value, env)?.jubjub_scalar()?,
        )?),
        Expr::JubjubMulGenerator { scalar } => Value::JubjubPoint(
            EmbeddedGroupAffine::generator() * evaluate(scalar, env)?.jubjub_scalar()?,
        ),
        Expr::JubjubMul { point, scalar } => Value::JubjubPoint(
            evaluate(point, env)?.jubjub_point()? * evaluate(scalar, env)?.jubjub_scalar()?,
        ),
        Expr::JubjubAdd { left, right } => Value::JubjubPoint(
            evaluate(left, env)?.jubjub_point()? + evaluate(right, env)?.jubjub_point()?,
        ),
        Expr::JubjubNeg { point } => Value::JubjubPoint(-evaluate(point, env)?.jubjub_point()?),
        Expr::JubjubCoordinate { point, index } => {
            let coordinates = jubjub::coordinates(evaluate(point, env)?.jubjub_point()?)?;
            Value::Native(
                *coordinates
                    .get(*index)
                    .ok_or_else(|| anyhow!("Jubjub coordinate index out of range"))?,
            )
        }
        Expr::JubjubFromCoordinates { x, y } => Value::JubjubPoint(jubjub::point(
            evaluate(x, env)?.field()?,
            evaluate(y, env)?.field()?,
        )?),
        Expr::Add { left, right } => {
            Value::Native(evaluate(left, env)?.field()? + evaluate(right, env)?.field()?)
        }
        Expr::Mul { left, right } => {
            Value::Native(evaluate(left, env)?.field()? * evaluate(right, env)?.field()?)
        }
        Expr::BoolAnd { left, right } => {
            let left = evaluate(left, env)?.boolean()?;
            let right = evaluate(right, env)?.boolean()?;
            Value::Bool(left && right)
        }
        Expr::BoolOr { left, right } => {
            let left = evaluate(left, env)?.boolean()?;
            let right = evaluate(right, env)?.boolean()?;
            Value::Bool(left || right)
        }
        Expr::BoolXor { left, right } => {
            let left = evaluate(left, env)?.boolean()?;
            let right = evaluate(right, env)?.boolean()?;
            Value::Bool(left ^ right)
        }
        Expr::Ult { left, right } => {
            unsigned_less_than(&evaluate(left, env)?, &evaluate(right, env)?)?
        }
        Expr::Eq { left, right } => {
            let a = evaluate(left, env)?;
            let b = evaluate(right, env)?;
            ensure!(a.scalar_type() == b.scalar_type(), "equality type mismatch");
            Value::Bool(a == b)
        }
        Expr::Select { condition, yes, no } => {
            let c = evaluate(condition, env)?.boolean()?;
            let a = evaluate(yes, env)?;
            let b = evaluate(no, env)?;
            ensure!(
                a.scalar_type() == b.scalar_type(),
                "selection type mismatch"
            );
            if c { a } else { b }
        }
        Expr::Poseidon2 {
            domain,
            left,
            right,
        } => Value::Native(transient_hash(&[
            canonical_field(domain)?,
            evaluate(left, env)?.field()?,
            evaluate(right, env)?.field()?,
        ])),
    };
    result.validate()?;
    Ok(result)
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Plan {
    #[serde(default)]
    pub(crate) continuations: Vec<assembly::continuation::Site>,
    #[serde(default)]
    pub target: Option<String>,
    #[serde(default)]
    pub target_profile: Option<Json>,
    #[serde(default)]
    pub opaque_bytes_codec: Option<String>,
    pub schema_version: u32,
    pub entrypoint: String,
    pub circuit: Circuit,
    pub state: Vec<StateDecl>,
    /// The cells that a migration reads. `state` then holds the cells that it writes.
    #[serde(default)]
    pub prior_state: Option<Vec<StateDecl>>,
    pub operations: Vec<Instruction>,
    pub reads: Vec<Read>,
    #[serde(default)]
    pub call_inputs: Vec<String>,
    #[serde(default)]
    pub returns: Vec<Output>,
    #[serde(default)]
    pub return_views: Vec<ReturnView>,
    #[serde(default)]
    pub constructor: Option<constructor::Constructor>,
}

pub(crate) const OPAQUE_BYTES_CODEC: &str = "suffix-01-v1";
pub(crate) const BINARY_KEY_CODEC: &str = "compact-key-v1";

fn binary_key_schema(schema: &Json) -> bool {
    if let Some(tree) = schema.get("tree") {
        return binary_key_schema(tree);
    }
    if let Some(set) = schema.get("set") {
        return json_uses_opaque_bytes(set);
    }
    schema.get("map").and_then(Json::as_array).is_some_and(|parts|
        matches!(parts.as_slice(), [key, value] if json_uses_opaque_bytes(key) || binary_key_schema(value)))
}

fn binary_value_schema(schema: &Json) -> bool {
    if let Some(tree) = schema.get("tree") {
        return binary_value_schema(tree);
    }
    if let Some(parts) = schema.get("map").and_then(Json::as_array) {
        return parts.get(1).is_some_and(binary_value_schema);
    }
    schema.get("set").is_none() && json_uses_opaque_bytes(schema)
}

fn codec_marker_cell(codec: Option<&str>) -> StateValue<Db> {
    if codec == Some(BINARY_KEY_CODEC) {
        StateValue::Cell(Sp::new(field_value(Fr::from(0x4e4f435449554d02u64))))
    } else {
        opaque_bytes_marker_cell()
    }
}

const OPAQUE_BYTES_STATE_MARKER: u64 = 0x4e4f435449554d01;

fn opaque_bytes_marker_cell() -> StateValue<Db> {
    StateValue::Cell(Sp::new(field_value(Fr::from(OPAQUE_BYTES_STATE_MARKER))))
}

pub(crate) fn validate_opaque_bytes_state(
    marker: Option<&str>,
    stored: bool,
    declared_slots: usize,
    state: &ChargedState<Db>,
) -> Result<()> {
    if !stored && marker.is_none() {
        return Ok(());
    }
    ensure!(
        matches!(marker, Some(OPAQUE_BYTES_CODEC | BINARY_KEY_CODEC)),
        "unsupported opaque byte codec"
    );
    if !stored {
        split_root(state.get_ref(), declared_slots)
            .context("opaque byte input-only state shape mismatch")?;
        return Ok(());
    }
    let StateValue::Array(root) = state.get_ref() else {
        bail!("opaque byte state requires a root array")
    };
    ensure!(
        declared_slots < SEGMENT,
        "opaque byte state exceeds its root limit"
    );
    ensure!(
        root.len() == declared_slots + 1,
        "opaque byte state lacks codec marker"
    );
    {
        ensure!(
            root.get(declared_slots) == Some(&codec_marker_cell(marker)),
            "opaque byte state codec marker mismatch"
        );
        Ok(())
    }
}

/// Validate OpaqueBytes state through the Plan that selected its layout.
pub(crate) fn validate_declared_opaque_bytes_state(
    plan: &Plan,
    state: &ChargedState<Db>,
) -> Result<()> {
    validate_opaque_bytes_codec(plan)?;
    validate_opaque_bytes_state(
        plan.opaque_bytes_codec.as_deref(),
        stored_opaque_bytes(&plan.state),
        plan.state.len(),
        state,
    )?;
    Ok(())
}

/// The number of root entries: the declared fields and the sidecar of opaque bytes.
pub(crate) fn root_entries(plan: &Plan) -> usize {
    plan.state.len() + usize::from(stored_opaque_bytes(&plan.state))
}

pub(crate) fn stored_opaque_bytes(state: &[StateDecl]) -> bool {
    state.iter().any(|decl| json_uses_opaque_bytes(&decl.kind))
}

pub(crate) fn json_uses_opaque_bytes(value: &Json) -> bool {
    match value {
        Json::String(name) => name == "OpaqueBytes",
        Json::Array(items) => items.iter().any(json_uses_opaque_bytes),
        Json::Object(fields) => fields.iter().any(|(name, item)| {
            (name == "opaqueBytes" && item == &Json::Bool(true)) || json_uses_opaque_bytes(item)
        }),
        _ => false,
    }
}

pub(crate) fn validate_opaque_bytes_codec_marker(marker: Option<&str>, uses: bool) -> Result<()> {
    ensure!(
        marker.is_none_or(|value| value == OPAQUE_BYTES_CODEC),
        "unsupported opaque byte codec"
    );
    ensure!(
        !uses || marker == Some(OPAQUE_BYTES_CODEC),
        "opaque byte plan lacks codec marker"
    );
    Ok(())
}

pub(crate) fn validate_opaque_bytes_codec(plan: &Plan) -> Result<()> {
    if plan.state.iter().any(|decl| binary_key_schema(&decl.kind)) {
        ensure!(
            plan.opaque_bytes_codec.as_deref() == Some(BINARY_KEY_CODEC),
            "binary key requires compact-key-v1"
        );
        ensure!(
            !plan
                .state
                .iter()
                .any(|decl| binary_value_schema(&decl.kind)),
            "binary key and suffix-coded value storage cannot share a plan"
        );
        return Ok(());
    }
    let uses = stored_opaque_bytes(&plan.state)
        || plan
            .circuit
            .inputs
            .iter()
            .any(|input| input.ty == "OpaqueBytes")
        || plan
            .circuit
            .outputs
            .iter()
            .any(|output| output.ty == "OpaqueBytes")
        || plan.reads.iter().any(|read| {
            read.ty == "OpaqueBytes" || read.schema.as_ref().is_some_and(json_uses_opaque_bytes)
        })
        || plan.returns.iter().any(|output| output.ty == "OpaqueBytes")
        || plan
            .return_views
            .iter()
            .any(|view| json_uses_opaque_bytes(&view.schema));
    validate_opaque_bytes_codec_marker(plan.opaque_bytes_codec.as_deref(), uses)?;
    ensure!(
        uses == plan.opaque_bytes_codec.is_some(),
        "opaque byte codec marker mismatch"
    );
    Ok(())
}
#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct ReturnView {
    pub name: String,
    pub schema: Json,
    pub fields: Vec<String>,
    #[serde(default, rename = "packedBytesFields")]
    pub packed_bytes_fields: Vec<PackedBytesReturnField>,
    #[serde(default, rename = "nominalUIntFields")]
    pub nominal_uint_fields: Vec<NominalUIntReturnField>,
}
#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PackedBytesReturnField {
    pub leaf_offset: usize,
    pub byte_length: usize,
    pub fields: Vec<String>,
    pub chunk_widths: Vec<usize>,
}
#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct NominalUIntReturnField {
    pub path: Vec<String>,
    pub name: String,
    pub maximum: String,
}
#[derive(Clone, Debug, Deserialize)]
pub struct Circuit {
    #[serde(skip)]
    diagnostics: Vec<(Expr, compiler_record::AssertionDiagnostic)>,
    pub inputs: Vec<Input>,
    #[serde(rename = "sharedBindings")]
    pub shared_bindings: Vec<(String, Expr)>,
    pub outputs: Vec<Output>,
}
#[derive(Clone, Debug, Deserialize)]
pub struct Input {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: String,
    pub visibility: String,
}
#[derive(Clone, Debug, Deserialize)]
pub struct Output {
    pub visibility: String,
    pub name: String,
    #[serde(rename = "type")]
    pub ty: String,
    pub expression: Expr,
}
#[derive(Clone, Debug, Deserialize)]
pub struct StateDecl {
    pub name: String,
    pub kind: Json,
    #[serde(default)]
    pub sealed: bool,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Read {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: String,
    #[serde(default)]
    pub guard: Option<Expr>,
    #[serde(default)]
    pub components: Vec<ReadComponent>,
    #[serde(default)]
    pub projections: Option<Vec<ReadComponent>>,
    #[serde(default)]
    pub schema: Option<Json>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum BalanceComparison {
    LessThan(Expr),
    GreaterThan(Expr),
}

impl BalanceComparison {
    fn limit(&self) -> &Expr {
        match self {
            Self::LessThan(limit) | Self::GreaterThan(limit) => limit,
        }
    }
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReadComponent {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: String,
}
fn aligned_expression<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> std::result::Result<Expr, D::Error> {
    use serde::de::Error;
    #[derive(Deserialize)]
    #[serde(untagged)]
    enum Operand {
        Scalar(Expr),
        Coordinates([Expr; 2]),
    }
    match Operand::deserialize(decoder)? {
        Operand::Scalar(expr) => Ok(expr),
        Operand::Coordinates(
            [
                Expr::JubjubCoordinate { point, index: 0 },
                Expr::JubjubCoordinate {
                    point: other,
                    index: 1,
                },
            ],
        ) if point == other => Ok(*point),
        Operand::Coordinates(_) => Err(D::Error::custom(
            "expected ordered coordinates of one Jubjub point",
        )),
    }
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PathPart {
    pub alignment: String,
    #[serde(alias = "expressions", deserialize_with = "aligned_expression")]
    pub expression: Expr,
}

/// A native counter immediate is either the historical numeric opcode
/// argument or a source-checked unsigned expression evaluated by the runtime.
#[derive(Clone, Debug, Deserialize)]
#[serde(untagged)]
pub enum ImmediateAmount {
    Literal(u32),
    Expression(Expr),
}

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum ShieldedClaimKind {
    Nullifier,
    Receive,
    Spend,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "op", rename_all = "lowercase", deny_unknown_fields)]
pub enum Instruction {
    Guarded {
        guard: Expr,
        operation: Box<Instruction>,
    },
    Dup,
    Checkpoint,
    Index {
        slot: u32,
        #[serde(rename = "pushPath")]
        push_path: bool,
        #[serde(default)]
        key: Option<PathPart>,
    },
    #[serde(rename = "indexPath")]
    IndexPath {
        slot: u32,
        #[serde(rename = "pushPath")]
        push_path: bool,
        keys: Vec<PathPart>,
    },
    #[serde(rename = "indexRecordPath")]
    IndexRecordPath {
        slot: u32,
        schema: Json,
        expressions: Vec<Expr>,
        #[serde(default)]
        keys: Vec<PathPart>,
    },
    New,
    Push {
        storage: bool,
        #[serde(alias = "expressions", deserialize_with = "aligned_expression")]
        expression: Expr,
        alignment: String,
    },
    #[serde(rename = "pushFields")]
    PushFields {
        storage: bool,
        expressions: Vec<Expr>,
        schema: Json,
    },
    Popeq {
        expression: Expr,
        alignment: String,
    },
    #[serde(rename = "popeqFields")]
    PopeqFields {
        expressions: Vec<Expr>,
        schema: Json,
    },
    Member,
    Insert {
        n: u8,
    },
    #[serde(rename = "listLength")]
    ListLength {
        slot: u32,
        keys: Vec<PathPart>,
        expression: Expr,
    },
    #[serde(rename = "mapSize")]
    MapSize {
        slot: u32,
        keys: Vec<PathPart>,
        expression: Expr,
    },
    #[serde(rename = "mapIsEmpty")]
    MapIsEmpty {
        slot: u32,
        keys: Vec<PathPart>,
        destination: String,
    },

    #[serde(rename = "merkleTreeIsFull")]
    MerkleTreeIsFull {
        slot: u32,
        #[serde(default)]
        keys: Vec<PathPart>,
        depth: u8,
        destination: String,
    },
    #[serde(rename = "merkleTreeCheckRoot")]
    MerkleTreeCheckRoot {
        slot: u32,
        #[serde(default)]
        keys: Vec<PathPart>,
        depth: u8,
        expected: Expr,
        destination: String,
    },
    #[serde(rename = "merkleTreeInsertHash")]
    MerkleTreeInsertHash {
        slot: u32,
        #[serde(default)]
        keys: Vec<PathPart>,
        depth: u8,
        hash: Expr,
    },
    #[serde(rename = "merkleTreeInsertHashIndex")]
    MerkleTreeInsertHashIndex {
        slot: u32,
        #[serde(default)]
        keys: Vec<PathPart>,
        depth: u8,
        hash: Expr,
        index: Expr,
    },
    #[serde(rename = "merkleTreeReset")]
    MerkleTreeReset {
        slot: u32,
        #[serde(default)]
        keys: Vec<PathPart>,
        depth: u8,
        #[serde(default, rename = "emptyHistory")]
        empty_history: bool,
    },
    #[serde(rename = "merkleTreeResetHistory")]
    MerkleTreeResetHistory {
        slot: u32,
        #[serde(default)]
        keys: Vec<PathPart>,
        depth: u8,
    },
    #[serde(rename = "listHead")]
    ListHead {
        slot: u32,
        keys: Vec<PathPart>,
        schema: Json,
        expressions: Vec<Expr>,
    },
    #[serde(rename = "listPushFront")]
    ListPushFront {
        slot: u32,
        keys: Vec<PathPart>,
        schema: Json,
        expressions: Vec<Expr>,
    },
    #[serde(rename = "listPopFront")]
    ListPopFront {
        slot: u32,
        keys: Vec<PathPart>,
    },
    #[serde(rename = "mapRemove")]
    MapRemove {
        slot: u32,
        keys: Vec<PathPart>,
    },
    #[serde(rename = "mapRemoveRecord")]
    MapRemoveRecord {
        slot: u32,
        #[serde(default)]
        keys: Vec<PathPart>,
        schema: Json,
        expressions: Vec<Expr>,
    },
    #[serde(rename = "listReset")]
    ListReset {
        slot: u32,
        keys: Vec<PathPart>,
    },
    #[serde(rename = "addImmediate")]
    AddImmediate {
        amount: ImmediateAmount,
    },
    #[serde(rename = "subImmediate")]
    SubImmediate {
        amount: ImmediateAmount,
    },
    #[serde(rename = "claimcontractcall")]
    ClaimContractCall {
        address: Expr,
        #[serde(rename = "entryPointHash")]
        entry_point_hash: Expr,
        commitment: Expr,
    },
    #[serde(rename = "claimShielded")]
    ClaimShielded {
        kind: ShieldedClaimKind,
        digest: Expr,
    },
    #[serde(rename = "mintShielded")]
    MintShielded {
        domain: Expr,
        amount: Expr,
    },
    #[serde(rename = "mintUnshielded")]
    MintUnshielded {
        domain: Expr,
        amount: Expr,
    },
    #[serde(rename = "incUnshieldedOutputs", rename_all = "camelCase")]
    IncUnshieldedOutputs {
        color: Expr,
        amount: Expr,
        is_unshielded: Expr,
    },
    #[serde(rename = "incUnshieldedInputs", rename_all = "camelCase")]
    IncUnshieldedInputs {
        color: Expr,
        amount: Expr,
        is_unshielded: Expr,
    },
    #[serde(rename = "claimUnshieldedCoinSpend", rename_all = "camelCase")]
    ClaimUnshieldedCoinSpend {
        color: Expr,
        amount: Expr,
        is_unshielded: Expr,
        is_contract: Expr,
        recipient: Expr,
    },
    #[serde(rename = "receiveShielded")]
    ReceiveShielded {
        nonce: Expr,
        color: Expr,
        amount: Expr,
        commitment: Expr,
    },
    #[serde(rename = "spendShieldedInput", rename_all = "camelCase")]
    SpendShieldedInput {
        nonce: Expr,
        color: Expr,
        amount: Expr,
        nullifier: Expr,
    },
    #[serde(rename = "outputShielded", rename_all = "camelCase")]
    OutputShielded {
        nonce: Expr,
        color: Expr,
        amount: Expr,
        is_contract: Expr,
        recipient: Expr,
        commitment: Expr,
    },
    #[serde(rename = "requireContractCaller")]
    RequireContractCaller {
        address: Expr,
    },
    #[serde(rename = "readCaller", rename_all = "camelCase")]
    ReadCaller {
        present: String,
        is_contract: String,
        contract_address: String,
        user_address: String,
    },
    #[serde(rename = "readContractAddress")]
    ReadContractAddress {
        destination: String,
    },
    #[serde(rename = "readTokenBalance", rename_all = "camelCase")]
    ReadTokenBalance {
        destination: String,
        color: Expr,
        is_unshielded: Expr,
        comparison: Option<BalanceComparison>,
    },
    #[serde(rename = "emitEvent")]
    EmitEvent {
        tag: u8,
        payload: Expr,
    },
    #[serde(rename = "blockTimeCompare")]
    BlockTimeCompare {
        destination: String,
        before: bool,
        deadline: Expr,
    },
    #[serde(rename = "numberedInsert")]
    NumberedInsert {
        slot: u32,
        key: PathPart,
        advance: bool,
    },
    #[serde(rename = "counterRaiseTo")]
    CounterRaiseTo {
        slot: u32,
        keys: Vec<PathPart>,
        threshold: Expr,
    },
    #[serde(rename = "counterLowerTo")]
    CounterLowerTo {
        slot: u32,
        keys: Vec<PathPart>,
        threshold: Expr,
    },
    #[serde(rename = "counterLessThan")]
    CounterLessThan {
        slot: u32,
        keys: Vec<PathPart>,
        threshold: Expr,
        destination: String,
    },
}

fn evaluate_immediate_amount(amount: &ImmediateAmount, env: &Environment) -> Result<u32> {
    match amount {
        ImmediateAmount::Literal(amount) => Ok(*amount),
        ImmediateAmount::Expression(expression) => {
            let Value::UInt { number, maximum } = evaluate(expression, env)? else {
                bail!("counter adjustment amount must be unsigned")
            };
            ensure!(
                maximum <= BigUint::from(u32::MAX),
                "counter adjustment amount must be bounded by UInt32"
            );
            u32::try_from(number).map_err(|_| anyhow!("counter adjustment amount exceeds u32"))
        }
    }
}

fn event_payload_length(tag: u8) -> Result<usize> {
    match tag {
        0 => Ok(32),
        1 => Ok(578),
        2 => Ok(81),
        3 => Ok(49),
        4 | 5 => Ok(145),
        6 => Ok(80),
        7 => Ok(113),
        8 | 9 => Ok(0),
        10 => Ok(288),
        _ => bail!("unsupported native event tag"),
    }
}

/// The fields of each key of a path, from the root Array to the last map key.
fn path_key_field_counts(plan: &Plan, slot: u32, keys: &[PathPart]) -> Result<Vec<usize>> {
    let types = map_path_key_types(plan, slot, keys.len())?;
    let mut counts = vec![3; root_depth(plan.state.len())];
    for (part, ty) in keys.iter().zip(types) {
        ensure!(
            part.alignment == stored_alignment(&ty).as_ref(),
            "map path key alignment mismatch"
        );
        counts.push(ledger_key_aligned_field_count(&ty));
    }
    Ok(counts)
}

fn path_field_count(plan: &Plan, slot: u32, keys: &[PathPart]) -> Result<usize> {
    Ok(1 + path_key_field_counts(plan, slot, keys)?
        .iter()
        .sum::<usize>())
}

/// The groups that open the parents of a path and push its last key.
fn last_key_field_counts(path: &[usize]) -> Vec<usize> {
    let (last, parents) = path.split_last().expect("a path has a root key");
    if parents.is_empty() {
        vec![2 + last]
    } else {
        vec![1 + parents.iter().sum::<usize>(), 2 + last]
    }
}

fn numbered_key(plan: &Plan, slot: u32) -> Result<Option<ScalarType>> {
    plan.state
        .get(slot as usize)
        .context("state slot out of range")?
        .kind
        .get("tree")
        .and_then(|s| s.get("numberedSet"))
        .map(ledger_key_type)
        .transpose()
}

fn counter_schema(plan: &Plan, slot: u32, depth: usize) -> Result<bool> {
    if numbered_key(plan, slot)?.is_some() {
        return Ok(depth == 1);
    }
    Ok(tree_schema_at_path(plan, slot, depth)?.get("counter") == Some(&Json::Bool(true)))
}

fn counter_path_field_count(plan: &Plan, slot: u32, keys: &[PathPart]) -> Result<usize> {
    let fields = path_field_count(plan, slot, keys)?;
    ensure!(
        counter_schema(plan, slot, keys.len())?,
        "counter comparison path schema mismatch"
    );
    Ok(fields)
}

fn validate_counter_adjustment_path<'a>(
    plan: &Plan,
    previous_index: Option<&'a (u32, Vec<AlignedValue>)>,
) -> Result<&'a (u32, Vec<AlignedValue>)> {
    let previous_index = previous_index
        .ok_or_else(|| anyhow!("counter adjustment requires a complete index path"))?;
    let (slot, keys) = previous_index;
    ensure!(
        counter_schema(plan, *slot, keys.len())?,
        "counter adjustment path schema mismatch"
    );
    Ok(previous_index)
}

pub(crate) fn ledger_key_type(value: &Json) -> Result<ScalarType> {
    let ty = ScalarType::parse(
        value
            .as_str()
            .ok_or_else(|| anyhow!("invalid ledger key schema"))?,
    )?;
    validate_storage_scalar_type(&ty)?;

    Ok(ty)
}

fn ledger_key_aligned_field_count(ty: &ScalarType) -> usize {
    match ty {
        ScalarType::JubjubPoint => 5,
        ScalarType::Bytes32 => 4,
        ScalarType::Bytes(length) => 2 + length.div_ceil(31),
        ScalarType::Foreign(ty) => 1 + 2 * ty.native_type().encoded_len(),
        _ => 3,
    }
}

fn validate_ledger_key_value(ty: &ScalarType, value: &Value) -> Result<()> {
    validate_storage_scalar_type(ty)?;
    value.validate()?;
    // Impact projects Bool and UInt keys into Native fields. Check the
    // declared domain even when the expression has already been projected.
    match ty {
        ScalarType::Bool => {
            bool::try_from(value.field_encoding()?)
                .map_err(|_| anyhow!("noncanonical Bool map key"))?;
        }
        ScalarType::UInt(_) => {
            value
                .cast(ty)
                .context("map key outside declared UInt range")?;
        }
        ScalarType::Bytes(_)
        | ScalarType::Bytes32
        | ScalarType::OpaqueBytes
        | ScalarType::JubjubPoint
        | ScalarType::JubjubScalar
        | ScalarType::OpaqueString => {
            ensure!(value.scalar_type() == *ty, "map key type mismatch");
        }
        _ => {}
    }
    if matches!(ty, ScalarType::Foreign(_)) || matches!(value, Value::Foreign(_)) {
        ensure!(value.scalar_type() == *ty, "map key type mismatch");
    }
    Ok(())
}

fn foreign_key_projection<'a>(expressions: &'a [Expr], ty: &ScalarType) -> Result<&'a Expr> {
    let ScalarType::Foreign(ty) = ty else {
        bail!("foreign key projections require a foreign type")
    };
    ensure!(
        expressions.len() == ty.native_type().encoded_len(),
        "typed foreign key field count mismatch"
    );
    let mut source = None;
    for (expected_index, expression) in expressions.iter().enumerate() {
        let Expr::ForeignEncodedField { value, index } = expression else {
            bail!("foreign key fields must use canonical foreign projections")
        };
        ensure!(
            *index == expected_index,
            "foreign key projections are not in canonical order"
        );
        if let Some(source) = source {
            ensure!(
                value.as_ref() == source,
                "foreign key projections use different source values"
            );
        } else {
            source = Some(value.as_ref());
        }
    }
    source.ok_or_else(|| anyhow!("foreign key requires encoded fields"))
}

fn projected_key_type(plan: &Plan, slot: u32, parents: usize) -> Result<Option<ScalarType>> {
    let kind = &plan
        .state
        .get(slot as usize)
        .context("state slot out of range")?
        .kind;
    if parents == 1 && numbered_key(plan, slot)?.is_some() {
        return Ok(None);
    }
    let schema = if kind.get("tree").is_some() {
        tree_schema_at_path(plan, slot, parents)?
    } else {
        kind
    };
    let key = schema.get("set").or_else(|| schema.get("map")?.get(0));
    match key {
        Some(key)
            if matches!(
                key.as_str(),
                Some("OpaqueString" | "OpaqueBytes" | "JubjubPoint" | "JubjubScalar")
            ) =>
        {
            Ok(Some(ledger_key_type(key)?))
        }
        _ => Ok(None),
    }
}

fn validate_typed_key_pushes(plan: &Plan) -> Result<()> {
    let mut previous_index = None;
    for operation in &plan.operations {
        let (instruction, guard) = match operation {
            Instruction::Guarded { guard, operation } => (operation.as_ref(), Some(guard)),
            operation => (operation, None),
        };
        match instruction {
            Instruction::Index {
                slot, key: None, ..
            } => previous_index = Some((*slot, 0, guard)),
            Instruction::IndexPath { slot, keys, .. } => {
                previous_index = Some((*slot, keys.len(), guard))
            }
            Instruction::Push {
                storage: false,
                expression,
                alignment,
            } => {
                if let Some((slot, parents, index_guard)) = previous_index.take()
                    && let Some(ty) = projected_key_type(plan, slot, parents)?
                {
                    ensure!(
                        index_guard == guard,
                        "typed key guard differs from its indexed path"
                    );
                    ensure!(
                        alignment == stored_alignment(&ty).as_ref(),
                        "typed key alignment mismatch"
                    );
                    ensure!(
                        (ty == ScalarType::JubjubScalar)
                            == matches!(expression, Expr::JubjubScalarToNative { .. }),
                        "scalar key differs from its indexed path"
                    );
                } else {
                    ensure!(
                        alignment != "nativeFields",
                        "point key requires an indexed path"
                    );
                }
            }
            Instruction::PushFields {
                storage: false,
                expressions,
                schema,
                ..
            } => {
                if let Some(name) = typed_scalar_schema_token(schema) {
                    let ty = ScalarType::parse(name)?;
                    if matches!(&ty, ScalarType::Foreign(_)) {
                        foreign_key_projection(expressions, &ty)?;
                        let (slot, parents, index_guard) =
                            previous_index.take().ok_or_else(|| {
                                anyhow!("foreign map key push requires an indexed path")
                            })?;
                        ensure!(
                            index_guard == guard,
                            "foreign map key guard differs from its indexed path"
                        );
                        let expected = map_path_key_types(plan, slot, parents + 1)?
                            .pop()
                            .ok_or_else(|| anyhow!("invalid foreign map key schema"))?;
                        ensure!(
                            expected == ty,
                            "foreign map key type differs from state schema"
                        );
                    } else {
                        previous_index = None;
                    }
                } else {
                    previous_index = None;
                }
            }
            _ => previous_index = None,
        }
    }
    Ok(())
}

fn impact_field_counts(instruction: &Instruction, plan: &Plan) -> Result<Vec<usize>> {
    Ok(match instruction {
        Instruction::ListLength { slot, keys, .. } => {
            vec![1, path_field_count(plan, *slot, keys)?, 4, 4]
        }
        Instruction::MapSize { slot, keys, .. } => {
            validate_map_size_path(plan, *slot, keys.len())?;
            vec![1, path_field_count(plan, *slot, keys)?, 1, 4]
        }
        Instruction::MapIsEmpty { slot, keys, .. } => {
            validate_map_size_path(plan, *slot, keys.len())?;
            vec![1, path_field_count(plan, *slot, keys)?, 1, 5, 1, 4]
        }

        Instruction::MerkleTreeIsFull {
            slot, keys, depth, ..
        } => {
            ensure_merkle_tree_depth(plan, *slot, keys, *depth)?;
            vec![1, path_field_count(plan, *slot, keys)?, 4, 5, 1, 1, 4]
        }
        Instruction::MerkleTreeCheckRoot {
            slot, keys, depth, ..
        } => {
            let historic = ensure_merkle_tree_depth(plan, *slot, keys, *depth)?;
            let path = path_field_count(plan, *slot, keys)?;
            if historic {
                vec![1, path, 4, 5, 1, 4]
            } else {
                vec![1, path, 4, 1, 5, 1, 4]
            }
        }
        Instruction::MerkleTreeInsertHash {
            slot, keys, depth, ..
        } => {
            let historic = ensure_merkle_tree_depth(plan, *slot, keys, *depth)?;
            let path = path_field_count(plan, *slot, keys)?;
            let mut groups = vec![path, 4, 1, 4, 6, 1, 1, 4, 2, 1];
            if historic {
                groups.extend([4, 1, 4, 1, 2, 1, 1]);
            }
            groups
        }
        Instruction::MerkleTreeInsertHashIndex {
            slot, keys, depth, ..
        } => {
            let historic = ensure_merkle_tree_depth(plan, *slot, keys, *depth)?;
            let path = path_field_count(plan, *slot, keys)?;
            let mut groups = vec![path, 4, 5, 6, 1, 4, 5, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1];
            if historic {
                groups.extend([4, 1, 4, 1, 2, 1]);
            }
            groups.push(1);
            groups
        }
        Instruction::MerkleTreeReset {
            slot,
            keys,
            depth,
            empty_history,
        } => {
            let historic =
                ensure_merkle_tree_reset_mode(plan, *slot, keys, *depth, *empty_history)?;
            let default_fields =
                1 + merkle_tree_default_state(*depth, historic, *empty_history).field_size();
            let mut counts = last_key_field_counts(&path_key_field_counts(plan, *slot, keys)?);
            counts.extend([default_fields, 1]);
            counts
        }
        Instruction::MerkleTreeResetHistory { slot, keys, depth } => {
            ensure!(
                ensure_merkle_tree_depth(plan, *slot, keys, *depth)?,
                "resetHistory requires a historic MerkleTree"
            );
            vec![path_field_count(plan, *slot, keys)?, 5, 2, 1, 4, 1, 2, 1]
        }
        Instruction::ListHead {
            slot,
            keys,
            schema,
            expressions,
        }
        | Instruction::ListPushFront {
            slot,
            keys,
            schema,
            expressions,
        } => {
            let (popeq_width, push_width) =
                match list_operation_scalar_type(plan, *slot, keys, schema)? {
                    Some(ty) => {
                        ensure!(
                            expressions.len() == 1,
                            "scalar List operation requires one expression"
                        );
                        (
                            list_scalar_popeq_impact_width(&ty),
                            list_scalar_push_impact_width(&ty),
                        )
                    }
                    None => {
                        let parsed = checked_list_record_schema(schema)?;
                        ensure!(
                            expressions.len() == parsed.fields.len(),
                            "list record expression count mismatch"
                        );
                        (parsed.popeq_impact_width(), parsed.push_impact_width())
                    }
                };
            let path = path_field_count(plan, *slot, keys)?;
            if matches!(instruction, Instruction::ListHead { .. }) {
                vec![1, path, 4, popeq_width]
            } else {
                vec![path, 1, 4, 2, push_width + 3, 1, 5, 1, 1, 1, 5, 1, 1]
            }
        }
        Instruction::ListPopFront { slot, keys } => {
            vec![path_field_count(plan, *slot, keys)?, 1, 4, 1, 2, 4, 1]
        }
        Instruction::MapRemove { slot, keys } => {
            ensure!(!keys.is_empty(), "map removal requires a key");
            let mut counts = last_key_field_counts(&path_key_field_counts(plan, *slot, keys)?);
            counts.extend([1, 1]);
            counts
        }
        Instruction::MapRemoveRecord {
            slot,
            keys,
            schema,
            expressions,
        } => {
            let expected = record_removal_key_schema(plan, *slot, keys)?;
            ensure!(
                expected == Some(schema),
                "record key removal differs from state schema"
            );
            let record = checked_record_key_schema(schema)?;
            ensure!(
                expressions.len() == record.fields.len(),
                "record Set key expression count mismatch"
            );
            vec![
                path_field_count(plan, *slot, keys)?,
                record.push_impact_width(),
                1,
                1,
            ]
        }
        Instruction::ListReset { slot, keys } => {
            let mut counts = last_key_field_counts(&path_key_field_counts(plan, *slot, keys)?);
            counts.extend([8, 1]);
            counts
        }
        Instruction::ClaimContractCall { .. } => vec![1, 4, 1, 1, 11, 2, 2, 1, 1],
        Instruction::ClaimShielded { .. }
        | Instruction::ReceiveShielded { .. }
        | Instruction::SpendShieldedInput { .. }
        | Instruction::OutputShielded { .. } => shielded::CLAIM_FIELD_COUNTS.to_vec(),
        Instruction::MintShielded { .. } | Instruction::MintUnshielded { .. } => {
            MINT_FIELD_COUNTS.to_vec()
        }
        Instruction::IncUnshieldedOutputs { .. } | Instruction::IncUnshieldedInputs { .. } => {
            token_accumulation_fields(11).to_vec()
        }
        Instruction::ClaimUnshieldedCoinSpend { .. } => token_accumulation_fields(19).to_vec(),
        Instruction::RequireContractCaller { .. } => vec![1, 4, 10],
        Instruction::ReadCaller { .. } => vec![1, 4, 1, 1, 5, 1, 2, 5, 1, 2, 2, 1, 13, 12],
        Instruction::ReadContractAddress { .. } => vec![1, 4, 5],
        Instruction::ReadTokenBalance { comparison, .. } => {
            let mut counts = vec![1, 4, 1, 11, 1, 2, 1, 5, 2, 10];
            match comparison {
                None => counts.push(4),
                Some(BalanceComparison::LessThan(_)) => counts.extend([5, 1, 4]),
                Some(BalanceComparison::GreaterThan(_)) => {
                    counts.insert(0, 5);
                    counts.extend([1, 4]);
                }
            }
            counts
        }
        Instruction::EmitEvent { tag, .. } => {
            vec![13 + event_payload_length(*tag)?.div_ceil(31), 1]
        }
        Instruction::BlockTimeCompare { before, .. } => {
            if *before {
                vec![1, 4, 5, 1, 4]
            } else {
                vec![5, 1, 4, 1, 4]
            }
        }
        Instruction::NumberedInsert { slot, key, advance } => {
            let ty = numbered_key(plan, *slot)?.context("expected NumberedSet state")?;
            ensure!(
                key.alignment == stored_alignment(&ty).as_ref(),
                "NumberedSet key alignment mismatch"
            );
            let width = 2 + ledger_key_aligned_field_count(&ty);
            let mut groups = vec![
                path_field_count(plan, *slot, &[])?,
                1,
                4,
                width,
                1,
                2,
                4,
                width,
                1,
                4,
                1,
                1,
            ];
            if *advance {
                groups.extend([4, 2, 1]);
            }
            groups.push(1);
            groups
        }
        Instruction::CounterRaiseTo { slot, keys, .. }
        | Instruction::CounterLowerTo { slot, keys, .. } => {
            vec![
                counter_path_field_count(plan, *slot, keys)?,
                5,
                1,
                1,
                1,
                2,
                1,
                1,
                1,
            ]
        }
        Instruction::CounterLessThan { slot, keys, .. } => {
            vec![1, counter_path_field_count(plan, *slot, keys)?, 5, 1, 4]
        }
        _ => vec![impact_field_count(instruction, plan)?],
    })
}

/// Number of transcript fields in one statically scheduled Impact group.
/// Inactive guarded writes use only this shape metadata, never their payloads.
fn impact_field_count(instruction: &Instruction, plan: &Plan) -> Result<usize> {
    let value_fields = |alignment: &str| -> Result<usize> {
        match alignment {
            "field" | "bit" | "u64" | "compress" => Ok(1),
            _ => match byte_alignment_length(alignment)? {
                Some(length) => Ok(length.div_ceil(31)),
                None => bail!("unsupported alignment"),
            },
        }
    };
    Ok(match instruction {
        Instruction::AddImmediate { .. } | Instruction::SubImmediate { .. } => 2,
        Instruction::ClaimContractCall { .. } => 24,
        Instruction::ClaimShielded { .. }
        | Instruction::ReceiveShielded { .. }
        | Instruction::SpendShieldedInput { .. }
        | Instruction::OutputShielded { .. } => shielded::CLAIM_FIELD_COUNTS.iter().sum(),
        Instruction::MintShielded { .. } | Instruction::MintUnshielded { .. } => {
            impact_field_counts(instruction, plan)?.into_iter().sum()
        }
        Instruction::IncUnshieldedOutputs { .. }
        | Instruction::IncUnshieldedInputs { .. }
        | Instruction::ClaimUnshieldedCoinSpend { .. } => {
            impact_field_counts(instruction, plan)?.into_iter().sum()
        }
        Instruction::RequireContractCaller { .. } => 15,
        Instruction::ReadCaller { .. } => impact_field_counts(instruction, plan)?.into_iter().sum(),
        Instruction::ReadContractAddress { .. } => 10,
        Instruction::ReadTokenBalance { .. } => {
            impact_field_counts(instruction, plan)?.into_iter().sum()
        }
        Instruction::BlockTimeCompare { .. } => 15,
        Instruction::NumberedInsert { .. }
        | Instruction::CounterRaiseTo { .. }
        | Instruction::CounterLowerTo { .. }
        | Instruction::CounterLessThan { .. } => {
            impact_field_counts(instruction, plan)?.into_iter().sum()
        }
        Instruction::EmitEvent { .. } => impact_field_counts(instruction, plan)?.into_iter().sum(),
        Instruction::Dup
        | Instruction::Checkpoint
        | Instruction::Member
        | Instruction::Insert { .. }
        | Instruction::New => 1,
        Instruction::Index {
            slot, key: None, ..
        } => path_field_count(plan, *slot, &[])?,
        Instruction::Index {
            slot,
            key: Some(key),
            ..
        } => {
            let key_type = map_key_type(plan, *slot)?;
            ensure!(
                key.alignment == stored_alignment(&key_type).as_ref(),
                "map key alignment mismatch"
            );
            path_field_count(plan, *slot, &[])? + ledger_key_aligned_field_count(&key_type)
        }
        Instruction::IndexPath { slot, keys, .. } => path_field_count(plan, *slot, keys)?,
        Instruction::IndexRecordPath {
            slot,
            schema,
            expressions,
            keys,
        } => {
            let record = checked_record_key_schema(schema)?;
            ensure!(
                expressions.len() == record.fields.len(),
                "record Map index expression count mismatch"
            );
            path_field_count(plan, *slot, keys)? + record.popeq_impact_width() - 1
        }
        Instruction::ListLength { .. }
        | Instruction::MapSize { .. }
        | Instruction::MapIsEmpty { .. }
        | Instruction::MerkleTreeIsFull { .. }
        | Instruction::MerkleTreeCheckRoot { .. }
        | Instruction::MerkleTreeInsertHash { .. }
        | Instruction::MerkleTreeInsertHashIndex { .. }
        | Instruction::MerkleTreeReset { .. }
        | Instruction::MerkleTreeResetHistory { .. }
        | Instruction::ListHead { .. }
        | Instruction::ListPushFront { .. }
        | Instruction::ListPopFront { .. }
        | Instruction::ListReset { .. }
        | Instruction::MapRemove { .. }
        | Instruction::MapRemoveRecord { .. } => {
            impact_field_counts(instruction, plan)?.into_iter().sum()
        }
        Instruction::Push {
            alignment,
            storage: false,
            ..
        } if alignment == "nativeFields" => 7,
        Instruction::Push { alignment, .. } => 4 + value_fields(alignment)?,
        Instruction::Popeq { alignment, .. } => 3 + value_fields(alignment)?,
        Instruction::PushFields {
            expressions,
            schema,
            storage,
        } => {
            if let Some(name) = typed_scalar_schema_token(schema) {
                let ty = ScalarType::parse(name)?;
                ensure!(
                    expressions.len() == typed_scalar_field_count(&ty)?,
                    "aligned value expression count mismatch"
                );
                3 + 2 * expressions.len()
            } else {
                let schema = if *storage {
                    checked_cell_operation_record_schema(schema)?
                } else {
                    checked_record_key_schema(schema)?
                };
                ensure!(
                    expressions.len() == schema.fields.len(),
                    "aligned value expression count mismatch"
                );
                schema.push_impact_width()
            }
        }
        Instruction::PopeqFields {
            expressions,
            schema,
        } => {
            if let Some(name) = typed_scalar_schema_token(schema) {
                let ty = ScalarType::parse(name)?;
                ensure!(
                    expressions.len() == typed_scalar_field_count(&ty)?,
                    "aligned value expression count mismatch"
                );
                2 + 2 * expressions.len()
            } else {
                let schema = checked_cell_operation_record_schema(schema)?;
                ensure!(
                    expressions.len() == schema.fields.len(),
                    "aligned value expression count mismatch"
                );
                schema.popeq_impact_width()
            }
        }
        Instruction::Guarded { .. } => bail!("nested guarded native operation is unsupported"),
    })
}

fn map_key_type(plan: &Plan, slot: u32) -> Result<ScalarType> {
    map_path_key_types(plan, slot, 1)?
        .pop()
        .ok_or_else(|| anyhow!("invalid map key schema"))
}

const MINT_FIELD_COUNTS: [usize; 16] = [1, 4, 6, 1, 1, 1, 5, 1, 1, 2, 1, 1, 2, 1, 1, 1];

fn token_accumulation_fields(key_push: usize) -> [usize; 16] {
    [1, 4, key_push, 1, 1, 1, 5, 1, 1, 2, 1, 1, 2, 1, 1, 1]
}

fn reject_unqualified_foreign_storage(ty: &ScalarType) -> Result<()> {
    ensure!(
        !matches!(ty, ScalarType::Foreign(_)),
        "foreign ledger storage is unsupported"
    );
    Ok(())
}

fn scalar_storage_type_at_path(plan: &Plan, slot: u32, depth: usize) -> Result<ScalarType> {
    let state = plan
        .state
        .get(slot as usize)
        .ok_or_else(|| anyhow!("state slot out of range"))?;
    let declared = if state.kind.get("tree").is_some() {
        tree_schema_at_path(plan, slot, depth)?
            .get("scalar")
            .and_then(Json::as_str)
            .ok_or_else(|| anyhow!("typed tree path does not select a scalar leaf"))?
    } else if let Some(ty) = state.kind.get("cell").and_then(Json::as_str) {
        ensure!(depth == 0, "typed cell path schema mismatch");
        ty
    } else if let Some(types) = state.kind.get("map").and_then(Json::as_array) {
        ensure!(
            depth == 1 && types.len() == 2,
            "typed map path schema mismatch"
        );
        types[1]
            .as_str()
            .ok_or_else(|| anyhow!("invalid map value schema"))?
    } else {
        bail!("typed ledger values require a scalar cell or map value")
    };
    let ty = ScalarType::parse(declared)?;
    validate_storage_scalar_type(&ty)?;
    Ok(ty)
}

fn validate_storage_scalar_type(ty: &ScalarType) -> Result<()> {
    ensure!(
        ty.bytes_length()
            .is_none_or(|length| length <= scalars::MAX_BYTE_OPERATION_LENGTH),
        "ledger byte type exceeds the storage limit"
    );
    Ok(())
}

const MAX_OPAQUE_STRING_MAP_DEPTH: usize = 3;

fn validate_scalar_storage_type(
    plan: &Plan,
    slot: u32,
    depth: usize,
    ty: &ScalarType,
) -> Result<()> {
    ensure!(
        scalar_storage_type_at_path(plan, slot, depth)? == *ty,
        "typed ledger type differs from state schema"
    );
    if *ty == ScalarType::OpaqueString {
        let state = plan
            .state
            .get(slot as usize)
            .ok_or_else(|| anyhow!("state slot out of range"))?;
        if state.kind.get("cell").and_then(Json::as_str) == Some("OpaqueString") {
            ensure!(depth == 0, "OpaqueString Cell path schema mismatch");
        } else {
            ensure!(
                (1..=MAX_OPAQUE_STRING_MAP_DEPTH).contains(&depth)
                    && state.kind.get("tree").is_some()
                    && map_path_key_types(plan, slot, depth)?
                        .iter()
                        .all(|key| *key == ScalarType::Bytes32),
                "OpaqueString requires a Bytes32-keyed Map leaf at depth one through three"
            );
        }
    }
    Ok(())
}

fn skipped_index_path(plan: &Plan, read_index: usize, guard: &Expr) -> Option<(u32, usize)> {
    let Instruction::Guarded {
        guard: index_guard,
        operation,
    } = plan.operations.get(read_index.checked_sub(1)?)?
    else {
        return None;
    };
    if index_guard != guard {
        return None;
    }
    match operation.as_ref() {
        Instruction::Index { slot, key, .. } => Some((*slot, usize::from(key.is_some()))),
        Instruction::IndexPath { slot, keys, .. } => Some((*slot, keys.len())),
        _ => None,
    }
}

/// The field that a pushed key selects for a write to the root. Such a write pushes its
/// slot, then a value or an empty collection, and inserts one level.
fn root_write_slot(plan: &Plan, operation_index: usize) -> Option<u32> {
    let operation = |offset: usize| {
        plan.operations
            .get(operation_index + offset)
            .map(|operation| unguarded_operation(operation).0)
    };
    let Some(Instruction::Push {
        storage: false,
        expression: Expr::Constant { value },
        alignment,
    }) = operation(0)
    else {
        return None;
    };
    let inserted = match operation(2) {
        Some(Instruction::New) => operation(3),
        other => other,
    };
    if alignment != "bytes:1" || !matches!(inserted, Some(Instruction::Insert { n: 1 })) {
        return None;
    }
    value.parse().ok()
}

/// Whether an insertion of one level ends a write that names its field: a root write, or a
/// change of a root Counter, which opens the path of its field.
fn inserts_named_field(plan: &Plan, insert_index: usize) -> bool {
    let start = |distance: usize| insert_index.checked_sub(distance);
    let writes = [2, 3]
        .into_iter()
        .filter_map(start)
        .any(|index| root_write_slot(plan, index).is_some());
    let counter =
        start(2).is_some_and(
            |index| match unguarded_operation(&plan.operations[index]).0 {
                Instruction::Index {
                    push_path: true,
                    key: None,
                    ..
                } => true,
                Instruction::IndexPath {
                    push_path: true,
                    keys,
                    ..
                } => keys.is_empty(),
                _ => false,
            },
        );
    writes || counter
}

fn direct_root_storage_slot(
    plan: &Plan,
    operation_index: usize,
    guard: Option<&Expr>,
) -> Result<Option<u32>> {
    let Some(insert_operation) = operation_index
        .checked_add(1)
        .and_then(|index| plan.operations.get(index))
    else {
        return Ok(None);
    };
    let (insert_operation, insert_guard) = unguarded_operation(insert_operation);
    if !matches!(insert_operation, Instruction::Insert { n: 1 }) {
        return Ok(None);
    }
    ensure!(
        insert_guard == guard,
        "Cell insertion guard differs from its write"
    );
    let Some(index_operation) = operation_index
        .checked_sub(1)
        .and_then(|index| plan.operations.get(index))
    else {
        return Ok(None);
    };
    let (index_operation, index_guard) = unguarded_operation(index_operation);
    let Instruction::Push {
        storage: false,
        expression: Expr::Constant { value },
        alignment,
    } = index_operation
    else {
        return Ok(None);
    };
    if alignment != "bytes:1" {
        return Ok(None);
    }
    ensure!(
        index_guard == guard,
        "Cell index guard differs from its write"
    );
    let slot = value
        .parse::<u32>()
        .map_err(|_| anyhow!("root Cell index is not a canonical slot"))?;
    Ok(Some(slot))
}

/// The declared type of the root Cell that this operation writes, if it writes one.
fn root_cell_type(
    plan: &Plan,
    operation_index: usize,
    guard: Option<&Expr>,
) -> Result<Option<ScalarType>> {
    let Some(slot) = direct_root_storage_slot(plan, operation_index, guard)? else {
        return Ok(None);
    };
    let declaration = plan
        .state
        .get(slot as usize)
        .ok_or_else(|| anyhow!("state slot out of range"))?;
    let name = declaration.kind.get("cell").and_then(Json::as_str);
    name.map(ScalarType::parse).transpose()
}

/// Refuse a write whose stored form differs from the declared type of its root Cell.
fn validate_root_cell_write(
    plan: &Plan,
    operation_index: usize,
    guard: Option<&Expr>,
    alignment: &str,
) -> Result<()> {
    if let Some(ty) = root_cell_type(plan, operation_index, guard)? {
        ensure!(
            alignment == stored_alignment(&ty)
                || ty == ScalarType::OpaqueBytes && alignment == "field",
            "Cell write alignment differs from the declared type"
        );
    }
    Ok(())
}

fn opaque_compressed_storage_path(
    plan: &Plan,
    operation_index: usize,
    guard: Option<&Expr>,
    ty: &ScalarType,
) -> Result<(u32, usize)> {
    let insert_operation = operation_index
        .checked_add(1)
        .and_then(|index| plan.operations.get(index))
        .ok_or_else(|| anyhow!("opaque write has no adjacent insertion"))?;
    let (insert_operation, insert_guard) = unguarded_operation(insert_operation);
    ensure!(
        insert_guard == guard,
        "opaque insertion guard differs from its write"
    );
    if matches!(insert_operation, Instruction::Insert { n: 1 }) {
        let slot = direct_root_storage_slot(plan, operation_index, guard)?
            .ok_or_else(|| anyhow!("opaque Cell write requires a constant root Cell slot"))?;
        ensure!(
            plan.state
                .get(slot as usize)
                .and_then(|state| state.kind.get("cell"))
                .and_then(Json::as_str)
                .is_some(),
            "opaque Cell write does not select a root Cell"
        );
        validate_scalar_storage_type(plan, slot, 0, ty)?;
        return Ok((slot, 0));
    }

    let key_operation = operation_index
        .checked_sub(1)
        .and_then(|index| plan.operations.get(index))
        .ok_or_else(|| anyhow!("opaque write has no indexed key push"))?;
    let (key_operation, key_guard) = unguarded_operation(key_operation);
    ensure!(
        key_guard == guard,
        "opaque key push guard differs from its write"
    );
    let Instruction::Push {
        storage: false,
        expression: _,
        alignment: key_alignment,
    } = key_operation
    else {
        bail!("opaque write requires an adjacent non-storage key push")
    };
    ensure!(
        key_alignment == "bytes32",
        "opaque map key push must use Bytes32 alignment"
    );

    let path_operation = operation_index
        .checked_sub(2)
        .and_then(|index| plan.operations.get(index))
        .ok_or_else(|| anyhow!("opaque write has no adjacent indexed path"))?;
    let (path_operation, path_guard) = unguarded_operation(path_operation);
    ensure!(
        path_guard == guard,
        "opaque indexed path guard differs from its write"
    );
    let Instruction::IndexPath {
        slot,
        push_path: true,
        keys,
    } = path_operation
    else {
        bail!("opaque write requires an adjacent indexed storage path")
    };
    let depth = keys.len() + 1;
    let max_depth = if *ty == ScalarType::OpaqueString {
        MAX_OPAQUE_STRING_MAP_DEPTH
    } else {
        2
    };
    ensure!(
        depth <= max_depth
            && map_path_key_types(plan, *slot, depth)?
                .iter()
                .all(|key| *key == ScalarType::Bytes32),
        "opaque storage requires a Bytes32-keyed Map path with depth at most {max_depth}"
    );
    ensure!(
        matches!(insert_operation, Instruction::Insert { n } if usize::from(*n) == depth + 1),
        "opaque Map value push must be followed by an insertion at its indexed depth"
    );
    validate_scalar_storage_type(plan, *slot, depth, ty)?;
    Ok((*slot, depth))
}

fn map_path_key_types(plan: &Plan, slot: u32, count: usize) -> Result<Vec<ScalarType>> {
    ensure!(count < 16, "map path exceeds native index limit");
    let state = plan
        .state
        .get(slot as usize)
        .ok_or_else(|| anyhow!("state slot out of range"))?;
    if count == 0 {
        return Ok(Vec::new());
    }
    if let Some(key) = numbered_key(plan, slot)? {
        let index = ScalarType::parse("UIntRange<256>")?;
        return match count {
            1 => Ok(vec![index]),
            2 => Ok(vec![index, key]),
            _ => bail!("invalid NumberedSet path"),
        };
    }
    if let Some(mut schema) = state.kind.get("tree") {
        let mut types = Vec::with_capacity(count);
        for index in 0..count {
            if let Some(key) = schema.get("set") {
                ensure!(index + 1 == count, "a set key must end its path");
                types.push(ledger_key_type(key)?);
                break;
            }
            let parts = schema
                .get("map")
                .and_then(Json::as_array)
                .filter(|parts| parts.len() == 2)
                .ok_or_else(|| anyhow!("map path exceeds declared schema"))?;
            types.push(ledger_key_type(&parts[0])?);
            schema = &parts[1];
        }
        return Ok(types);
    }
    ensure!(count == 1, "scalar map has no nested path");
    let parts = state
        .kind
        .get("map")
        .and_then(Json::as_array)
        .filter(|parts| parts.len() == 2)
        .ok_or_else(|| anyhow!("invalid map key schema"))?;
    Ok(vec![ledger_key_type(&parts[0])?])
}

fn validate_tree_schema(schema: &Json, depth: usize, bytes32_parents: bool) -> Result<()> {
    ensure!(depth <= 16, "state tree exceeds native path limit");
    let fields = schema
        .as_object()
        .ok_or_else(|| anyhow!("invalid state tree schema"))?;
    if fields.contains_key("merkleTree") {
        ensure!(
            (1..=12).contains(&depth),
            "invalid nested MerkleTree path depth"
        );
        checked_merkle_tree_schema(schema)?;
        return Ok(());
    }
    ensure!(fields.len() == 1, "invalid state tree schema");
    if let Some(key) = fields.get("numberedSet") {
        ensure!(depth == 0, "NumberedSet requires a root declaration");
        ledger_key_type(key)?;
        return Ok(());
    }
    if fields.get("counter") == Some(&Json::Bool(true)) {
        return Ok(());
    }
    if let Some(element) = fields.get("list") {
        let parts = element
            .as_object()
            .ok_or_else(|| anyhow!("invalid list element schema"))?;
        ensure!(parts.len() == 1, "invalid list element schema");
        if let Some(ty) = parts.get("scalar").and_then(Json::as_str) {
            let ty = validate_tree_scalar_type(ty)?;
            ensure!(
                ty != ScalarType::OpaqueString || depth == 0 || (depth <= 2 && bytes32_parents),
                "OpaqueString Lists require a root or up to two Bytes32 Map keys"
            );
            return Ok(());
        }
        checked_list_record_schema(
            parts
                .get("composite")
                .ok_or_else(|| anyhow!("List requires a scalar or record element"))?,
        )?;
        return Ok(());
    }
    if let Some(ty) = fields.get("scalar").and_then(Json::as_str) {
        ensure!(
            validate_tree_scalar_type(ty)? != ScalarType::OpaqueString
                || ((1..=MAX_OPAQUE_STRING_MAP_DEPTH).contains(&depth) && bytes32_parents),
            "OpaqueString requires a Bytes32-keyed Map leaf at depth one through three"
        );
        return Ok(());
    }
    if let Some(schema) = fields.get("composite") {
        if depth == 0 {
            checked_root_cell_record_schema(schema)?;
        } else if depth == 1 {
            checked_cell_record_schema(schema)?;
        } else {
            // Scalar-key nested Maps store typed records as values. Their
            // fixed-width byte fields use the normal typed-record layout.
            // Keep the narrower check for record-key Maps below, where the
            // native nested map value representation has a separate limit.
            checked_typed_record_schema(schema)?;
        }
        return Ok(());
    }
    if let Some(key) = fields.get("set") {
        if let Some(record) = key
            .as_object()
            .filter(|object| object.len() == 1)
            .and_then(|object| object.get("composite"))
        {
            ensure!(
                depth + 1 < 16,
                "record Set path exceeds native insertion depth"
            );
            checked_record_key_schema(record)?;
        } else {
            ledger_key_type(key)?;
        }
        return Ok(());
    }
    let parts = fields
        .get("map")
        .and_then(Json::as_array)
        .filter(|parts| parts.len() == 2)
        .ok_or_else(|| anyhow!("invalid state tree map schema"))?;
    if let Some(record) = ordinary_record_key_schema(&parts[0]) {
        let value = parts[1]
            .as_object()
            .filter(|value| value.len() == 1)
            .ok_or_else(|| anyhow!("invalid record-key Map value schema"))?;
        let scalar_value_type = value.get("scalar").and_then(Json::as_str);
        if let Some(value_type) = scalar_value_type {
            ensure!(
                !matches!(value_type, "OpaqueBytes" | "OpaqueString"),
                "opaque Map values require a Bytes32 key"
            );
        } else if let Some(value_record) = value.get("composite") {
            ensure!(
                is_record_schema(value_record),
                "record-key Maps require an ordinary typed record value"
            );
            checked_cell_record_schema(value_record)?;
        } else {
            bail!("record-key Maps require a scalar or record value")
        }
        ensure!(
            depth + 2 < 16,
            "record-key Map insertion depth exceeds native insertion depth"
        );
        checked_record_key_schema(record)?;
        return validate_tree_schema(&parts[1], depth + 1, false);
    }
    let key_type = ledger_key_type(&parts[0])?;
    validate_tree_schema(
        &parts[1],
        depth + 1,
        bytes32_parents && key_type == ScalarType::Bytes32,
    )
}

fn validate_record_cell(plan: &Plan, slot: u32, operation_schema: &Json) -> Result<()> {
    let schema = tree_schema_at_path(plan, slot, 0)?;
    let record = schema
        .as_object()
        .filter(|object| object.len() == 1)
        .and_then(|object| object.get("composite"))
        .ok_or_else(|| anyhow!("record write requires a root composite Cell"))?;
    if plan.state[slot as usize].sealed {
        bail!("record Cell is sealed");
    }
    ensure!(
        record == operation_schema,
        "record Cell write differs from state schema"
    );
    checked_root_cell_record_schema(record)?;
    Ok(())
}

fn validate_tree_scalar_type(ty: &str) -> Result<ScalarType> {
    let ty = ScalarType::parse(ty)?;
    validate_storage_scalar_type(&ty)?;
    if !matches!(&ty, ScalarType::Foreign(_)) {
        reject_unqualified_foreign_storage(&ty)?;
    }
    Ok(ty)
}

struct RecordField {
    name: Option<String>,
    ty: ScalarType,
}

struct CheckedRecordSchema {
    fields: Vec<RecordField>,
    aggregate: Option<aggregates::Schema>,
}

impl CheckedRecordSchema {
    fn alignment_atoms(&self) -> usize {
        self.fields
            .iter()
            .map(|field| {
                if field.ty == ScalarType::JubjubPoint {
                    2
                } else {
                    1
                }
            })
            .sum()
    }

    fn field_values(&self) -> usize {
        self.fields
            .iter()
            .map(|field| scalar_payload_field_count(&field.ty))
            .sum()
    }

    fn push_impact_width(&self) -> usize {
        3 + self.alignment_atoms() + self.field_values()
    }

    fn popeq_impact_width(&self) -> usize {
        2 + self.alignment_atoms() + self.field_values()
    }
}

fn record_projection_bindings(name: &str, ty: &ScalarType) -> Result<Vec<(String, String)>> {
    if let Some(length) = ty.bytes_length() {
        ensure!(
            length <= scalars::MAX_BYTE_OPERATION_LENGTH,
            "record byte field exceeds the storage limit"
        );
        return byte_projection_bindings(name, length);
    }
    Ok(match ty {
        ScalarType::JubjubPoint => (0..2)
            .map(|index| {
                (
                    format!("_noctium_jubjub_read_{name}_{index}"),
                    "Native".into(),
                )
            })
            .collect(),
        _ => Vec::new(),
    })
}

fn bind_record_values(
    read: &Read,
    schema: &CheckedRecordSchema,
    values: &[Value],
    env: &mut Environment,
) -> Result<Vec<String>> {
    ensure!(
        read.components.len() == schema.fields.len() && values.len() == schema.fields.len(),
        "record binding field count mismatch"
    );
    let mut produced = Vec::new();
    for ((component, field), value) in read.components.iter().zip(&schema.fields).zip(values) {
        ensure!(
            ScalarType::parse(&component.ty)? == field.ty && value.scalar_type() == field.ty,
            "record binding type mismatch"
        );
        ensure!(
            !env.contains_key(&component.name),
            "record component shadows an existing value"
        );
        env.insert(component.name.clone(), value.clone());
        produced.push(component.name.clone());

        let projections = record_projection_bindings(&component.name, &field.ty)?;
        if projections.is_empty() {
            continue;
        }
        let mut encoded = Vec::new();
        match value {
            Value::Bytes(_) => aligned_bytes(value)?.value_only_field_repr(&mut encoded),
            Value::JubjubPoint(point) => encoded.extend(jubjub::coordinates(*point)?),
            _ => bail!("record projection type mismatch"),
        }
        ensure!(
            projections.len() == encoded.len(),
            "record projection field count mismatch"
        );
        for ((name, ty), field_value) in projections.into_iter().zip(encoded) {
            ensure!(
                !env.contains_key(&name),
                "record projection shadows an existing value"
            );
            env.insert(
                name.clone(),
                input_value(&ty, &Json::String(field_decimal(field_value)))?,
            );
            produced.push(name);
        }
    }
    Ok(produced)
}

fn valid_record_identifier(value: &str, qualified: bool) -> bool {
    let segments = if qualified {
        value.split('.').collect::<Vec<_>>()
    } else {
        vec![value]
    };
    !segments.is_empty()
        && segments.iter().all(|segment| {
            let mut chars = segment.chars();
            chars
                .next()
                .is_some_and(|first| first == '_' || first.is_ascii_alphabetic())
                && chars.all(|ch| ch == '_' || ch.is_ascii_alphanumeric())
        })
}

fn record_type_name(ty: &ScalarType) -> Result<Cow<'static, str>> {
    Ok(match ty {
        ScalarType::Native => "Native".into(),
        ScalarType::Bool => "Bool".into(),
        ScalarType::Bytes32 => "Bytes<32>".into(),
        ScalarType::Bytes(length) => format!("Bytes<{length}>").into(),
        ScalarType::UInt(maximum) => format!("UIntRange<{}>", maximum + 1u8).into(),
        ScalarType::JubjubPoint => "JubjubPoint".into(),
        ScalarType::JubjubScalar => "JubjubScalar".into(),
        ScalarType::OpaqueBytes => "OpaqueBytes".into(),
        ScalarType::OpaqueString => "OpaqueString".into(),
        _ => bail!("unsupported mixed record field type"),
    })
}

fn nested_list_aggregate_fields(json: &Json) -> Result<Vec<RecordField>> {
    fn scalar_type(layout: &Json) -> Result<ScalarType> {
        ensure!(
            layout.get("kind").and_then(Json::as_str) == Some("scalar"),
            "nested List record fields must be Native, Bool, or bounded UInt scalars"
        );
        let leaf = layout
            .get("leaf")
            .ok_or_else(|| anyhow!("nested List record scalar is missing its leaf"))?;
        match leaf.get("kind").and_then(Json::as_str) {
            Some("native") => Ok(ScalarType::Native),
            Some("bool") => Ok(ScalarType::Bool),
            Some("uint") => {
                let maximum = leaf
                    .get("maximum")
                    .and_then(Json::as_str)
                    .ok_or_else(|| anyhow!("nested List UInt leaf is missing its maximum"))?;
                let maximum = BigUint::parse_bytes(maximum.as_bytes(), 10)
                    .ok_or_else(|| anyhow!("nested List UInt leaf has an invalid maximum"))?;
                ScalarType::parse(&format!("UIntRange<{}>", maximum + 1u8))
            }
            _ => bail!("nested List record fields must be Native, Bool, or bounded UInt scalars"),
        }
    }

    let layout = json
        .get("layout")
        .ok_or_else(|| anyhow!("aggregate List record is missing its layout"))?;
    ensure!(
        layout.get("kind").and_then(Json::as_str) == Some("struct"),
        "nested List record must have a struct root"
    );
    let fields = layout
        .get("fields")
        .and_then(Json::as_array)
        .ok_or_else(|| anyhow!("aggregate List record fields are missing"))?;
    let mut result = Vec::new();
    let mut has_nested_record = false;

    for field in fields {
        let child = field
            .get("layout")
            .ok_or_else(|| anyhow!("aggregate List record field is missing its layout"))?;
        match child.get("kind").and_then(Json::as_str) {
            Some("scalar") => result.push(RecordField {
                name: None,
                ty: scalar_type(child)?,
            }),
            Some("struct") => {
                has_nested_record = true;
                let nested_fields = child
                    .get("fields")
                    .and_then(Json::as_array)
                    .ok_or_else(|| anyhow!("nested List record fields are missing"))?;
                ensure!(
                    !nested_fields.is_empty(),
                    "nested List record must contain at least one field"
                );
                for nested_field in nested_fields {
                    let leaf = nested_field
                        .get("layout")
                        .ok_or_else(|| anyhow!("nested List record field is missing its layout"))?;
                    result.push(RecordField {
                        name: None,
                        ty: scalar_type(leaf)?,
                    });
                }
            }
            _ => bail!("nested List records support one level of Native/Bool/UInt fields"),
        }
    }

    ensure!(
        has_nested_record && !result.is_empty(),
        "List record extension requires one nested record with Native/Bool/UInt fields"
    );
    Ok(result)
}

fn nested_root_cell_aggregate_fields(
    json: &Json,
    schema: &aggregates::Schema,
) -> Result<Vec<RecordField>> {
    fn field_name(field: &Json) -> Result<&str> {
        let name = field
            .get("name")
            .and_then(Json::as_str)
            .ok_or_else(|| anyhow!("nested Cell record field is missing its name"))?;
        ensure!(
            valid_record_identifier(name, false),
            "nested Cell record field has an invalid name"
        );
        Ok(name)
    }

    fn field_type(layout: &Json, leaf_types: &[String], offset: &mut usize) -> Result<ScalarType> {
        match layout.get("kind").and_then(Json::as_str) {
            Some("scalar") => {
                let leaf_type = leaf_types
                    .get(*offset)
                    .ok_or_else(|| anyhow!("nested Cell record leaf count mismatch"))?;
                *offset += 1;
                let ty = ScalarType::parse(leaf_type)?;
                ensure!(
                    matches!(
                        ty,
                        ScalarType::Native | ScalarType::Bool | ScalarType::UInt(_)
                    ),
                    "nested Cell records support only Native, bounded UInt, and Bool scalar leaves"
                );
                Ok(ty)
            }
            Some("bytes") => {
                let length = layout
                    .get("length")
                    .and_then(Json::as_u64)
                    .and_then(|length| usize::try_from(length).ok())
                    .ok_or_else(|| anyhow!("nested Cell record byte length is missing"))?;
                ensure!(
                    length <= scalars::MAX_BYTE_OPERATION_LENGTH,
                    "nested Cell record byte field exceeds the storage limit"
                );
                let end = offset
                    .checked_add(length)
                    .ok_or_else(|| anyhow!("nested Cell record leaf count overflow"))?;
                ensure!(
                    leaf_types.get(*offset..end).is_some_and(|types| {
                        types.iter().all(|leaf_type| leaf_type == "Native")
                    }),
                    "nested Cell record byte leaves differ from its layout"
                );
                *offset = end;
                Ok(if length == 32 {
                    ScalarType::Bytes32
                } else {
                    ScalarType::Bytes(length)
                })
            }
            _ => bail!("nested Cell records support one level of named scalar or Bytes fields"),
        }
    }

    let layout = json
        .get("layout")
        .ok_or_else(|| anyhow!("nested Cell record is missing its layout"))?;
    ensure!(
        layout.get("kind").and_then(Json::as_str) == Some("struct"),
        "nested Cell record must have a struct root"
    );
    let fields = layout
        .get("fields")
        .and_then(Json::as_array)
        .ok_or_else(|| anyhow!("nested Cell record fields are missing"))?;
    let leaf_types = schema.leaf_types()?;
    let mut leaf_offset = 0usize;
    let mut record_fields = Vec::new();
    let mut has_nested_record = false;
    let mut names = BTreeSet::new();
    for field in fields {
        let root_name = field_name(field)?;
        let child = field
            .get("layout")
            .ok_or_else(|| anyhow!("nested Cell record field is missing its layout"))?;
        match child.get("kind").and_then(Json::as_str) {
            Some("scalar" | "bytes") => {
                ensure!(
                    names.insert(root_name.to_owned()),
                    "nested Cell record has colliding physical field names"
                );
                record_fields.push(RecordField {
                    name: Some(root_name.to_owned()),
                    ty: field_type(child, &leaf_types, &mut leaf_offset)?,
                });
            }
            Some("struct") => {
                has_nested_record = true;
                let nested_fields = child
                    .get("fields")
                    .and_then(Json::as_array)
                    .filter(|fields| !fields.is_empty())
                    .ok_or_else(|| anyhow!("nested Cell record must contain fields"))?;
                for nested_field in nested_fields {
                    let nested_name = field_name(nested_field)?;
                    let leaf = nested_field
                        .get("layout")
                        .ok_or_else(|| anyhow!("nested Cell record field is missing its layout"))?;
                    let physical_name = format!("{root_name}_{nested_name}");
                    ensure!(
                        names.insert(physical_name.clone()),
                        "nested Cell record has colliding physical field names"
                    );
                    record_fields.push(RecordField {
                        name: Some(physical_name),
                        ty: field_type(leaf, &leaf_types, &mut leaf_offset)?,
                    });
                }
            }
            _ => bail!("nested Cell records support one level of named scalar or Bytes fields"),
        }
    }
    ensure!(
        has_nested_record && !record_fields.is_empty(),
        "root Cell extension requires one nested record with scalar leaves"
    );
    ensure!(
        leaf_offset == leaf_types.len(),
        "nested Cell record leaf count mismatch"
    );
    Ok(record_fields)
}

fn checked_record_schema(json: &Json) -> Result<CheckedRecordSchema> {
    checked_record_schema_fields(json, RecordScope::Legacy)
}

fn checked_record_key_schema(json: &Json) -> Result<CheckedRecordSchema> {
    checked_record_schema_fields(json, RecordScope::Key)
}

fn checked_typed_record_schema(json: &Json) -> Result<CheckedRecordSchema> {
    checked_record_schema_fields(json, RecordScope::Typed)
}

fn checked_cell_record_schema(json: &Json) -> Result<CheckedRecordSchema> {
    checked_record_schema_fields(json, RecordScope::Cell)
}

fn checked_root_cell_record_schema(json: &Json) -> Result<CheckedRecordSchema> {
    checked_record_schema_fields(json, RecordScope::RootCell)
}

fn checked_cell_operation_record_schema(json: &Json) -> Result<CheckedRecordSchema> {
    if json.get("schemaVersion").is_some() {
        return checked_root_cell_record_schema(json);
    }
    checked_cell_record_schema(json)
}

enum RecordScope {
    Key,
    Legacy,
    Typed,
    List,
    Cell,
    RootCell,
}

fn checked_list_record_schema(json: &Json) -> Result<CheckedRecordSchema> {
    checked_record_schema_fields(json, RecordScope::List)
}

fn checked_record_schema_fields(json: &Json, scope: RecordScope) -> Result<CheckedRecordSchema> {
    if json.get("schemaVersion").is_some() {
        let schema = aggregates::Schema::from_json(&serde_json::to_vec(json)?)?;
        ensure!(
            schema.counts().leaves > 0,
            "record requires nonempty scalar leaves"
        );
        let fields: Vec<RecordField> = if schema.native_field_only() {
            (0..schema.counts().leaves)
                .map(|_| RecordField {
                    name: None,
                    ty: ScalarType::Native,
                })
                .collect()
        } else {
            match scope {
                RecordScope::List => {
                    let fields = nested_list_aggregate_fields(json)?;
                    let leaf_types = schema.leaf_types()?;
                    ensure!(
                        fields.len() == leaf_types.len(),
                        "nested List record leaf count mismatch"
                    );
                    for (field, leaf_type) in fields.iter().zip(leaf_types) {
                        ensure!(
                            record_type_name(&field.ty)?.as_ref() == leaf_type,
                            "nested List record leaf types differ from its layout"
                        );
                    }
                    fields
                }
                RecordScope::RootCell => nested_root_cell_aggregate_fields(json, &schema)?,
                _ => {
                    bail!("record requires Native leaves or a nested Native/Bool/UInt List record")
                }
            }
        };
        return Ok(CheckedRecordSchema {
            fields,
            aggregate: Some(schema),
        });
    }

    let object = json
        .as_object()
        .ok_or_else(|| anyhow!("invalid mixed record schema"))?;
    ensure!(
        object.len() == 2 && object.contains_key("id") && object.contains_key("fields"),
        "invalid mixed record schema"
    );
    let id = object
        .get("id")
        .and_then(Json::as_str)
        .ok_or_else(|| anyhow!("invalid mixed record identity"))?;
    ensure!(
        valid_record_identifier(id, true),
        "invalid mixed record identity"
    );
    let fields = object
        .get("fields")
        .and_then(Json::as_array)
        .filter(|fields| !fields.is_empty() && fields.len() <= aggregates::MAX_LEAVES)
        .ok_or_else(|| anyhow!("invalid mixed record fields"))?;
    let mut names = BTreeSet::new();
    let mut checked = Vec::with_capacity(fields.len());
    for field in fields {
        let field = field
            .as_object()
            .ok_or_else(|| anyhow!("invalid mixed record field"))?;
        ensure!(
            field.len() == 2 && field.contains_key("name") && field.contains_key("type"),
            "invalid mixed record field"
        );
        let name = field
            .get("name")
            .and_then(Json::as_str)
            .ok_or_else(|| anyhow!("invalid mixed record field name"))?;
        ensure!(
            valid_record_identifier(name, false) && names.insert(name.to_owned()),
            "invalid or duplicate mixed record field name"
        );
        let ty_name = field
            .get("type")
            .and_then(Json::as_str)
            .ok_or_else(|| anyhow!("invalid mixed record field type"))?;
        let ty = ScalarType::parse(ty_name)?;
        if matches!(
            &scope,
            RecordScope::Key | RecordScope::Typed | RecordScope::Cell
        ) {
            validate_storage_scalar_type(&ty)?;
        }
        let admitted = match &ty {
            ScalarType::Native | ScalarType::Bytes32 | ScalarType::JubjubPoint => true,
            ScalarType::JubjubScalar | ScalarType::OpaqueString | ScalarType::OpaqueBytes => {
                matches!(scope, RecordScope::Key)
            }
            ScalarType::Bool | ScalarType::UInt(_) => !matches!(scope, RecordScope::Legacy),
            ScalarType::Bytes(_) => matches!(
                scope,
                RecordScope::Key | RecordScope::Typed | RecordScope::Cell | RecordScope::RootCell
            ),
            _ => false,
        };
        ensure!(
            admitted && record_type_name(&ty)?.as_ref() == ty_name,
            "unsupported or noncanonical mixed record field type"
        );
        checked.push(RecordField {
            name: Some(name.to_owned()),
            ty,
        });
    }
    Ok(CheckedRecordSchema {
        fields: checked,
        aggregate: None,
    })
}

fn validate_record_values(schema: &CheckedRecordSchema, values: &[Value]) -> Result<()> {
    ensure!(
        values.len() == schema.fields.len(),
        "record field count mismatch"
    );
    for (field, value) in schema.fields.iter().zip(values) {
        ensure!(
            value.scalar_type() == field.ty,
            "record field type mismatch"
        );
        value.validate()?;
    }
    if let Some(aggregate) = &schema.aggregate {
        let mut leaves = Vec::with_capacity(aggregate.counts().leaves);
        for value in values {
            match value {
                Value::Bool(value) => leaves.push(Json::Bool(*value)),
                Value::UInt { number, .. } => leaves.push(Json::String(number.to_str_radix(10))),
                Value::Bytes(bytes) => leaves.extend(
                    bytes
                        .iter()
                        .map(|byte| Json::String(u64::from(*byte).to_string())),
                ),
                _ => leaves.push(Json::String(field_decimal(value.field()?))),
            }
        }
        ensure!(
            leaves.len() == aggregate.counts().leaves,
            "aggregate record leaf count mismatch"
        );
        aggregate.from_leaf_json(&leaves)?;
    }
    Ok(())
}

fn unguarded_operation(operation: &Instruction) -> (&Instruction, Option<&Expr>) {
    match operation {
        Instruction::Guarded { guard, operation } => (operation, Some(guard)),
        operation => (operation, None),
    }
}

fn is_record_schema(schema: &Json) -> bool {
    schema.get("schemaVersion").is_some()
        || schema
            .as_object()
            .is_some_and(|object| object.contains_key("id") && object.contains_key("fields"))
}

fn ordinary_record_key_schema(key: &Json) -> Option<&Json> {
    let descriptor = key.as_object().filter(|object| object.len() == 1)?;
    descriptor.get("composite")
}

fn ordinary_record_set_schema(plan: &Plan, slot: u32) -> Option<&Json> {
    ordinary_record_key_schema(tree_schema_at_path(plan, slot, 0).ok()?.get("set")?)
}

fn ordinary_record_set_schema_at_path<'a>(
    plan: &'a Plan,
    slot: u32,
    keys: &[PathPart],
) -> Result<Option<&'a Json>> {
    ensure!(
        keys.len() + 1 < 16,
        "record Set path exceeds native insertion depth"
    );
    path_field_count(plan, slot, keys)?;
    let selected = tree_schema_at_path(plan, slot, keys.len())?;
    let Some(key) = selected.get("set") else {
        return Ok(None);
    };
    ordinary_record_key_schema(key)
        .map(Some)
        .ok_or_else(|| anyhow!("selected Set is not an ordinary record Set"))
}

fn indexed_record_collection_schema<'a>(
    plan: &'a Plan,
    slot: u32,
    keys: &[PathPart],
) -> Result<Option<&'a Json>> {
    if !keys.is_empty() {
        let selected = tree_schema_at_path(plan, slot, keys.len())?;
        if selected.get("map").is_some() {
            return ordinary_record_map_schema_at_path(plan, slot, keys, false);
        }
        return ordinary_record_set_schema_at_path(plan, slot, keys);
    }
    Ok(record_collection_key_schema(plan, slot))
}

fn ordinary_record_map_parts_at_path<'a>(
    plan: &'a Plan,
    slot: u32,
    keys: &[PathPart],
) -> Result<Option<&'a [Json]>> {
    path_field_count(plan, slot, keys)?;
    Ok(tree_schema_at_path(plan, slot, keys.len())?
        .get("map")
        .and_then(Json::as_array)
        .filter(|parts| parts.len() == 2)
        .map(Vec::as_slice))
}

fn ordinary_record_map_schema_at_path<'a>(
    plan: &'a Plan,
    slot: u32,
    keys: &[PathPart],
    scalar_value_only: bool,
) -> Result<Option<&'a Json>> {
    let Some(parts) = ordinary_record_map_parts_at_path(plan, slot, keys)? else {
        return Ok(None);
    };
    let value = parts[1]
        .as_object()
        .filter(|descriptor| descriptor.len() == 1);
    let Some(value) = value else {
        return Ok(None);
    };
    let scalar_value = value.get("scalar").and_then(Json::as_str).is_some();
    let record_value = value.get("composite").is_some_and(is_record_schema);
    if scalar_value || (!scalar_value_only && record_value) {
        Ok(ordinary_record_key_schema(&parts[0]))
    } else {
        Ok(None)
    }
}

fn ordinary_record_map_schema(plan: &Plan, slot: u32) -> Option<&Json> {
    ordinary_record_map_schema_at_path(plan, slot, &[], false)
        .ok()
        .flatten()
}

fn record_collection_key_schema(plan: &Plan, slot: u32) -> Option<&Json> {
    ordinary_record_set_schema(plan, slot).or_else(|| ordinary_record_map_schema(plan, slot))
}

fn record_removal_key_schema<'a>(
    plan: &'a Plan,
    slot: u32,
    keys: &[PathPart],
) -> Result<Option<&'a Json>> {
    if keys.is_empty() {
        return Ok(record_collection_key_schema(plan, slot));
    }
    if tree_schema_at_path(plan, slot, keys.len())?
        .get("map")
        .is_some()
    {
        ordinary_record_map_schema_at_path(plan, slot, keys, false)
    } else {
        ordinary_record_set_schema_at_path(plan, slot, keys)
    }
}

fn validate_record_operation_schemas(plan: &Plan) -> Result<()> {
    for (index, operation) in plan.operations.iter().enumerate() {
        let (operation, guard) = unguarded_operation(operation);
        match operation {
            Instruction::PushFields {
                storage: false,
                schema,
                ..
            } if is_record_schema(schema) => {
                let indexed_collection = if let Some(previous) = index
                    .checked_sub(1)
                    .and_then(|previous| plan.operations.get(previous))
                {
                    let (previous, path_guard) = unguarded_operation(previous);
                    if let Instruction::IndexPath { slot, keys, .. } = previous {
                        indexed_record_collection_schema(plan, *slot, keys)?
                            .map(|expected| (expected, path_guard))
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some((expected, path_guard)) = indexed_collection {
                    ensure!(
                        expected == schema && path_guard == guard,
                        "record key differs from its indexed schema or guard"
                    );
                    checked_record_key_schema(schema)?;
                    if let Some(previous) = index
                        .checked_sub(1)
                        .and_then(|previous| plan.operations.get(previous))
                    {
                        let (previous, _) = unguarded_operation(previous);
                        if let Instruction::IndexPath { slot, keys, .. } = previous {
                            if !keys.is_empty()
                                && ordinary_record_map_schema_at_path(plan, *slot, keys, true)?
                                    == Some(schema)
                            {
                                if let Some((
                                    Instruction::Push { storage: true, .. },
                                    value_guard,
                                )) = plan.operations.get(index + 1).map(unguarded_operation)
                                {
                                    let (insert, insert_guard) = plan
                                        .operations
                                        .get(index + 2)
                                        .map(unguarded_operation)
                                        .ok_or_else(|| {
                                            anyhow!("nested record Map write has no insertion")
                                        })?;
                                    ensure!(
                                        value_guard == guard
                                            && insert_guard == guard
                                            && matches!(insert, Instruction::Insert { n } if usize::from(*n) == keys.len() + 2),
                                        "nested record Map insertion depth or guard differs from its indexed path"
                                    );
                                }
                            }
                        }
                    }
                } else {
                    checked_record_schema(schema)?;
                }
            }
            Instruction::MapRemoveRecord {
                slot, keys, schema, ..
            } => {
                let expected = record_removal_key_schema(plan, *slot, keys)?;
                ensure!(
                    expected == Some(schema),
                    "record key removal differs from state schema"
                );
                checked_record_key_schema(schema)?;
            }
            Instruction::IndexRecordPath {
                slot, schema, keys, ..
            } => {
                ensure!(
                    ordinary_record_map_schema_at_path(plan, *slot, keys, false)? == Some(schema),
                    "record Map index differs from state schema"
                );
                let (read, read_guard) = plan
                    .operations
                    .get(index + 1)
                    .map(unguarded_operation)
                    .ok_or_else(|| anyhow!("record Map index is missing its read"))?;
                ensure!(
                    matches!(
                        read,
                        Instruction::Popeq { .. } | Instruction::PopeqFields { .. }
                    ) && read_guard == guard,
                    "record Map index and read guards differ"
                );
                checked_record_key_schema(schema)?;
                let map_parts = ordinary_record_map_parts_at_path(plan, *slot, keys)?;
                let parts = map_parts
                    .as_ref()
                    .ok_or_else(|| anyhow!("record Map index differs from state schema"))?;
                let value = &parts[1];
                match read {
                    Instruction::Popeq { .. } => ensure!(
                        value.get("scalar").and_then(Json::as_str).is_some(),
                        "record Map scalar read requires a scalar value"
                    ),
                    Instruction::PopeqFields { schema, .. } if is_record_schema(schema) => {
                        ensure!(
                            value.get("composite") == Some(schema),
                            "record Map read differs from state schema"
                        );
                        checked_typed_record_schema(schema)?;
                    }
                    Instruction::PopeqFields { .. } => ensure!(
                        value.get("scalar").and_then(Json::as_str).is_some(),
                        "record Map typed read requires a scalar or record value"
                    ),
                    _ => unreachable!("record Map read kind was checked above"),
                }
            }
            Instruction::PushFields {
                storage: true,
                schema,
                ..
            } if is_record_schema(schema) => {
                let key_operation = index
                    .checked_sub(1)
                    .and_then(|index| plan.operations.get(index))
                    .ok_or_else(|| anyhow!("record write has no final map key"))?;
                let (key_operation, key_guard) = unguarded_operation(key_operation);
                if let Some((Instruction::Insert { n: 1 }, insert_guard)) =
                    plan.operations.get(index + 1).map(unguarded_operation)
                {
                    ensure!(
                        key_guard == guard && insert_guard == guard,
                        "record Cell write guards differ"
                    );
                    let Instruction::Push {
                        storage: false,
                        expression: Expr::Constant { value },
                        alignment,
                    } = key_operation
                    else {
                        bail!("record Cell write requires a constant root slot");
                    };
                    let slot = value
                        .parse::<u32>()
                        .map_err(|_| anyhow!("invalid record Cell slot"))?;
                    ensure!(
                        alignment == "bytes:1" && value == &slot.to_string(),
                        "record Cell slot must be a canonical byte"
                    );
                    validate_record_cell(plan, slot, schema)?;
                    continue;
                }
                checked_typed_record_schema(schema)?;
                let path_operation = index
                    .checked_sub(2)
                    .and_then(|index| plan.operations.get(index))
                    .ok_or_else(|| anyhow!("record write has no indexed map path"))?;
                let (path_operation, path_guard) = unguarded_operation(path_operation);
                ensure!(
                    key_guard == guard && path_guard == guard,
                    "record write guard differs from its indexed path"
                );
                ensure!(
                    matches!(
                        key_operation,
                        Instruction::Push { storage: false, .. }
                            | Instruction::PushFields { storage: false, .. }
                    ),
                    "record write has an invalid final map key"
                );
                let Instruction::IndexPath {
                    slot,
                    keys,
                    push_path: true,
                } = path_operation
                else {
                    bail!("record write has no indexed map path")
                };
                ensure!(
                    tree_schema_at_path(plan, *slot, keys.len() + 1)?.get("composite")
                        == Some(schema),
                    "record write differs from state schema"
                );
                let (insert, insert_guard) = plan
                    .operations
                    .get(index + 1)
                    .map(unguarded_operation)
                    .ok_or_else(|| anyhow!("record write has no map insertion"))?;
                let expected_depth = keys.len() + 2;
                ensure!(
                    matches!(insert, Instruction::Insert { n } if usize::from(*n) == expected_depth)
                        && insert_guard == guard,
                    "record Map value insertion depth or guard differs from its indexed path"
                );
            }
            Instruction::PopeqFields { schema, .. } if is_record_schema(schema) => {
                let path_operation = index
                    .checked_sub(1)
                    .and_then(|index| plan.operations.get(index))
                    .ok_or_else(|| anyhow!("record read has no indexed path"))?;
                let (path_operation, path_guard) = unguarded_operation(path_operation);
                ensure!(
                    path_guard == guard,
                    "record read guard differs from its indexed path"
                );
                match path_operation {
                    Instruction::IndexPath {
                        slot,
                        keys,
                        push_path: false,
                    } => {
                        if keys.is_empty() {
                            checked_root_cell_record_schema(schema)?;
                        } else {
                            checked_typed_record_schema(schema)?;
                        }
                        ensure!(
                            tree_schema_at_path(plan, *slot, keys.len())?.get("composite")
                                == Some(schema),
                            "record read differs from state schema"
                        );
                    }
                    Instruction::IndexRecordPath {
                        slot,
                        schema: key_schema,
                        keys,
                        ..
                    } => {
                        ensure!(
                            ordinary_record_map_schema_at_path(plan, *slot, keys, false,)?
                                == Some(key_schema),
                            "record Map read key differs from state schema"
                        );
                        ensure!(
                            ordinary_record_map_parts_at_path(plan, *slot, keys)?
                                .as_ref()
                                .and_then(|parts| parts[1].get("composite"))
                                == Some(schema),
                            "record Map read differs from state schema"
                        );
                        checked_typed_record_schema(schema)?;
                    }
                    _ => bail!("record read has no indexed path"),
                }
            }
            Instruction::ListHead {
                slot,
                keys,
                schema,
                expressions,
            }
            | Instruction::ListPushFront {
                slot,
                keys,
                schema,
                expressions,
            } => {
                if list_operation_scalar_type(plan, *slot, keys, schema)?.is_some() {
                    ensure!(
                        expressions.len() == 1,
                        "scalar List operation requires one expression"
                    );
                } else {
                    checked_list_record_schema(schema)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn record_values_from_json(schema: &CheckedRecordSchema, json: &Json) -> Result<Vec<Value>> {
    let values = if let Some(aggregate) = &schema.aggregate {
        let leaves = aggregate.flatten_leaves_json(&serde_json::to_vec(json)?)?;
        ensure!(
            leaves.len() == aggregate.counts().leaves,
            "aggregate record leaf count mismatch"
        );
        let mut offset = 0usize;
        let mut values = Vec::with_capacity(schema.fields.len());
        for field in &schema.fields {
            let width = field.ty.bytes_length().unwrap_or(1);
            let end = offset
                .checked_add(width)
                .ok_or_else(|| anyhow!("aggregate record leaf count overflow"))?;
            let field_leaves = leaves
                .get(offset..end)
                .ok_or_else(|| anyhow!("aggregate record leaf count mismatch"))?;
            let value = if field.ty.bytes_length().is_some() {
                let bytes = field_leaves
                    .iter()
                    .map(|leaf| {
                        leaf.as_str()
                            .and_then(|value| value.parse::<u8>().ok())
                            .ok_or_else(|| anyhow!("aggregate record byte leaf is invalid"))
                    })
                    .collect::<Result<Vec<_>>>()?;
                Value::Bytes(bytes)
            } else {
                input_value(record_type_name(&field.ty)?.as_ref(), &field_leaves[0])?
            };
            values.push(value);
            offset = end;
        }
        ensure!(
            offset == leaves.len(),
            "aggregate record leaf count mismatch"
        );
        values
    } else {
        let object = json
            .as_object()
            .ok_or_else(|| anyhow!("mixed record value must be an object"))?;
        ensure!(
            object.len() == schema.fields.len(),
            "mixed record value field count mismatch"
        );
        schema
            .fields
            .iter()
            .map(|field| {
                let name = field
                    .name
                    .as_deref()
                    .ok_or_else(|| anyhow!("mixed record field lacks a name"))?;
                let value = object
                    .get(name)
                    .ok_or_else(|| anyhow!("mixed record value is missing a field"))?;
                input_value(record_type_name(&field.ty)?.as_ref(), value)
            })
            .collect::<Result<Vec<_>>>()?
    };
    validate_record_values(schema, &values)?;
    Ok(values)
}

fn record_values_from_expressions(
    schema: &CheckedRecordSchema,
    expressions: &[Expr],
    env: &Environment,
) -> Result<Vec<Value>> {
    ensure!(
        expressions.len() == schema.fields.len(),
        "record expression count mismatch"
    );
    let values = expressions
        .iter()
        .map(|expression| evaluate(expression, env))
        .collect::<Result<Vec<_>>>()?;
    validate_record_values(schema, &values)?;
    Ok(values)
}

fn aligned_record_value(schema: &CheckedRecordSchema, values: &[Value]) -> Result<AlignedValue> {
    validate_record_values(schema, values)?;
    let parts = values
        .iter()
        .map(aligned_storage_cell)
        .collect::<Result<Vec<_>>>()?;
    Ok(AlignedValue::concat(parts.iter()))
}

fn decode_map_key(value: &AlignedValue, name: &str, alignment: &str) -> Result<Value> {
    if name == "OpaqueBytes" {
        let [atom] = value.value.0.as_slice() else {
            bail!("invalid binary key atom count")
        };
        let key = Value::BinaryKey(atom.0.clone());
        ensure!(
            aligned_opaque_bytes(&key)? == *value,
            "binary key alignment mismatch"
        );
        return Ok(key);
    }
    decode_state_cell(value, name, alignment)
}

fn decode_record_value(schema: &CheckedRecordSchema, value: &AlignedValue) -> Result<Vec<Value>> {
    decode_record_parts(schema, value, decode_state_cell)
}

fn decode_record_key(schema: &CheckedRecordSchema, value: &AlignedValue) -> Result<Vec<Value>> {
    decode_record_parts(schema, value, decode_map_key)
}

fn decode_record_parts(
    schema: &CheckedRecordSchema,
    value: &AlignedValue,
    decode: fn(&AlignedValue, &str, &str) -> Result<Value>,
) -> Result<Vec<Value>> {
    let defaults = schema
        .fields
        .iter()
        .map(|field| inactive_read_value(record_type_name(&field.ty)?.as_ref()))
        .collect::<Result<Vec<_>>>()?;
    let templates = defaults
        .iter()
        .map(aligned_storage_cell)
        .collect::<Result<Vec<_>>>()?;
    let expected = AlignedValue::concat(templates.iter());
    ensure!(
        value.alignment == expected.alignment && value.value.0.len() == expected.value.0.len(),
        "record cell alignment mismatch"
    );
    ensure!(
        value.alignment.fits(&value.value),
        "record cell encoding mismatch"
    );
    let mut offset: usize = 0;
    let mut values = Vec::with_capacity(schema.fields.len());
    for (field, template) in schema.fields.iter().zip(templates) {
        let end = offset
            .checked_add(template.value.0.len())
            .ok_or_else(|| anyhow!("record atom count overflow"))?;
        let part = AlignedValue {
            value: FabValue(value.value.0[offset..end].to_vec()),
            alignment: template.alignment,
        };
        offset = end;
        values.push(decode(
            &part,
            record_type_name(&field.ty)?.as_ref(),
            &stored_alignment(&field.ty),
        )?);
    }
    ensure!(
        offset == value.value.0.len(),
        "record cell atom count mismatch"
    );
    validate_record_values(schema, &values)?;
    Ok(values)
}

pub(crate) fn default_record_value(schema: &Json) -> Result<Json> {
    let schema = checked_root_cell_record_schema(schema)?;
    if let Some(aggregate) = schema.aggregate {
        let leaves = aggregate
            .leaf_types()?
            .into_iter()
            .map(|ty| {
                if ty == "Bool" {
                    Json::Bool(false)
                } else {
                    Json::String("0".into())
                }
            })
            .collect::<Vec<_>>();
        return Ok(serde_json::from_slice(&aggregate.from_leaf_json(&leaves)?)?);
    }
    let fields = schema
        .fields
        .into_iter()
        .map(|field| {
            let name = field
                .name
                .ok_or_else(|| anyhow!("mixed record field lacks a name"))?;
            let value = inactive_read_value(record_type_name(&field.ty)?.as_ref())?.public_json();
            Ok((name, value))
        })
        .collect::<Result<serde_json::Map<_, _>>>()?;
    Ok(Json::Object(fields))
}

fn typed_scalar_schema_token(schema: &Json) -> Option<&str> {
    let name = schema.as_str()?;
    is_typed_scalar(&ScalarType::parse(name).ok()?).then_some(name)
}

fn is_typed_scalar(ty: &ScalarType) -> bool {
    match ty {
        ScalarType::JubjubScalar | ScalarType::JubjubPoint => true,
        ScalarType::Foreign(_) => true,
        _ => false,
    }
}

fn typed_scalar_field_count(ty: &ScalarType) -> Result<usize> {
    Ok(match ty {
        ScalarType::JubjubScalar => 1,
        ScalarType::JubjubPoint => 2,
        ScalarType::Foreign(ty) => ty.native_type().encoded_len(),
        _ => bail!("unsupported typed storage scalar"),
    })
}

fn typed_scalar_fields(value: &Value) -> Result<Vec<Fr>> {
    Ok(match value {
        Value::JubjubScalar(value) => vec![jubjub::scalar_native(*value)?],
        Value::JubjubPoint(value) => jubjub::coordinates(*value)?.to_vec(),
        Value::Foreign(value) => value.encode()?,
        _ => bail!("expected typed storage scalar"),
    })
}

fn decode_typed_scalar(ty: &ScalarType, fields: &[Fr]) -> Result<Value> {
    Ok(match ty {
        ScalarType::JubjubScalar => {
            ensure!(fields.len() == 1, "JubjubScalar storage requires one field");
            Value::JubjubScalar(jubjub::scalar(&field_decimal(fields[0]))?)
        }
        ScalarType::JubjubPoint => {
            ensure!(fields.len() == 2, "JubjubPoint storage requires two fields");
            Value::JubjubPoint(jubjub::point(fields[0], fields[1])?)
        }
        ScalarType::Foreign(ty) => Value::Foreign(foreign::ForeignValue::decode(*ty, fields)?),
        _ => bail!("unsupported typed storage scalar"),
    })
}

fn aligned_storage_cell(value: &Value) -> Result<AlignedValue> {
    match value {
        Value::Bytes(_) => aligned_bytes(value),
        Value::OpaqueBytes(_) | Value::BinaryKey(_) => aligned_opaque_bytes(value),
        Value::OpaqueString(_) => aligned_opaque_string(value),
        Value::JubjubScalar(_) | Value::JubjubPoint(_) => aligned_curve(value),
        Value::Foreign(_) => aligned_curve(value),
        _ => match value.scalar_type().stored_width() {
            Some(width) => aligned_number(value, width),
            None => aligned(value, "field"),
        },
    }
}

fn aligned_fields(fields: &[Fr]) -> AlignedValue {
    let fields: Vec<_> = fields.iter().copied().map(field_value).collect();
    AlignedValue::concat(fields.iter())
}

fn aligned_call_inputs(plan: &Plan, env: &Environment) -> Result<AlignedValue> {
    let values = plan
        .call_inputs
        .iter()
        .map(|name| {
            env.get(name)
                .ok_or_else(|| anyhow!("native call input is missing"))
        })
        .collect::<Result<Vec<_>>>()?;
    aligned_call_values(values.into_iter())
}

fn record_component_names(
    read: &Read,
    expressions: &[Expr],
    schema: &Json,
    checked: &CheckedRecordSchema,
) -> Result<()> {
    ensure!(
        read.ty == "Composite"
            && read.schema.as_ref() == Some(schema)
            && read.components.len() == checked.fields.len()
            && expressions.len() == read.components.len()
            && read.projections.is_none(),
        "record read schema mismatch"
    );
    let mut names = BTreeSet::new();
    for ((component, field), expression) in
        read.components.iter().zip(&checked.fields).zip(expressions)
    {
        let component_type = ScalarType::parse(&component.ty)?;
        let expected_name = checked
            .aggregate
            .as_ref()
            .and_then(|_| field.name.as_ref())
            .map(|name| format!("{}_{}", read.name, name));
        ensure!(
            component_type == field.ty
                && component.ty == record_type_name(&field.ty)?.as_ref()
                && expected_name
                    .as_deref()
                    .is_none_or(|expected| component.name == expected)
                && names.insert(component.name.as_str()),
            "invalid record read component"
        );
        ensure!(
            matches!(expression, Expr::Reference { name } if name == &component.name),
            "record read expression differs from source component"
        );
    }
    Ok(())
}

fn validate_byte_read_projections(read: &Read, ty: &ScalarType) -> Result<()> {
    let length = ty
        .bytes_length()
        .ok_or_else(|| anyhow!("byte read requires a byte scalar"))?;
    ensure!(
        length <= scalars::MAX_BYTE_OPERATION_LENGTH,
        "byte read exceeds the storage limit"
    );
    ensure!(
        read.schema.is_none() && read.components.is_empty(),
        "byte read has record projections"
    );
    let expected = byte_projection_bindings(&read.name, length)?;
    let projections = read
        .projections
        .as_ref()
        .ok_or_else(|| anyhow!("byte read is missing its projections"))?;
    ensure!(
        projections.len() == expected.len()
            && projections
                .iter()
                .zip(expected)
                .all(|(actual, (name, ty))| actual.name == name && actual.ty == ty),
        "byte read projections differ from its declared length"
    );
    Ok(())
}

fn validate_jubjub_point_read_projections(read: &Read) -> Result<()> {
    ensure!(
        read.schema.is_none() && read.components.is_empty(),
        "JubjubPoint read has record metadata"
    );
    let projections = read
        .projections
        .as_ref()
        .ok_or_else(|| anyhow!("JubjubPoint read is missing its projections"))?;
    ensure!(
        projections.len() == 2
            && projections.iter().enumerate().all(|(index, projection)| {
                projection.name == format!("_noctium_jubjub_read_{}_{}", read.name, index)
                    && projection.ty == "Native"
            }),
        "JubjubPoint read projections differ from its coordinates"
    );
    Ok(())
}

fn bind_list_scalar_read(
    read: &Read,
    expression: &Expr,
    ty_name: &str,
    guard: Option<&Expr>,
    active: bool,
    value: Value,
    env: &mut Environment,
) -> Result<PreparationRead> {
    let ty = ScalarType::parse(ty_name)?;
    ensure!(
        matches!(expression, Expr::Reference { name } if name == &read.name)
            && read.ty == ty_name
            && read.guard.as_ref() == guard
            && read.components.is_empty()
            && read.schema.is_none()
            && value.scalar_type() == ty,
        "scalar List read schema mismatch"
    );
    value.validate()?;
    ensure!(
        !env.contains_key(&read.name),
        "scalar List read shadows an existing value"
    );
    env.insert(read.name.clone(), value.clone());
    let mut produced = vec![read.name.clone()];

    let projections = if ty.bytes_length().is_some() {
        validate_byte_read_projections(read, &ty)?;
        byte_projection_bindings(&read.name, ty.bytes_length().unwrap())?
    } else if ty == ScalarType::JubjubPoint {
        validate_jubjub_point_read_projections(read)?;
        (0..2)
            .map(|index| {
                (
                    format!("_noctium_jubjub_read_{}_{}", read.name, index),
                    "Native".to_owned(),
                )
            })
            .collect()
    } else {
        ensure!(
            read.projections.is_none(),
            "scalar List read has unexpected projections"
        );
        Vec::new()
    };

    if !projections.is_empty() {
        let encoded = match &value {
            Value::Bytes(_) => {
                let mut fields = Vec::new();
                aligned_bytes(&value)?.value_only_field_repr(&mut fields);
                fields
            }
            Value::JubjubPoint(point) => jubjub::coordinates(*point)?.to_vec(),
            _ => bail!("scalar List projection type mismatch"),
        };
        ensure!(
            projections.len() == encoded.len(),
            "scalar List projection field count mismatch"
        );
        for ((name, projection_ty), field) in projections.into_iter().zip(encoded) {
            ensure!(
                !env.contains_key(&name),
                "scalar List projection shadows an existing value"
            );
            env.insert(
                name.clone(),
                input_value(&projection_ty, &Json::String(field_decimal(field)))?,
            );
            produced.push(name);
        }
    }

    Ok(read_event(read, active, env, produced))
}

/// The alignment of a scalar in a Cell, a Map key or value, a Set or a List.
pub(crate) fn stored_alignment(ty: &ScalarType) -> Cow<'static, str> {
    match ty {
        ScalarType::Bytes32 => Cow::Borrowed("bytes32"),
        ScalarType::Bytes(length) => Cow::Owned(format!("bytes:{length}")),
        ScalarType::OpaqueBytes | ScalarType::OpaqueString => Cow::Borrowed("compress"),
        ScalarType::JubjubPoint => Cow::Borrowed("nativeFields"),
        ScalarType::Foreign(_) => Cow::Borrowed("foreign"),
        _ => match ty.stored_width() {
            Some(width) => Cow::Owned(format!("bytes:{width}")),
            None => Cow::Borrowed("field"),
        },
    }
}
fn inactive_read_value(ty: &str) -> Result<Value> {
    let ty = ScalarType::parse(ty)?;
    validate_storage_scalar_type(&ty)?;
    Ok(match ty {
        ScalarType::Native => Value::Native(Fr::from(0u64)),
        ScalarType::Bool => Value::Bool(false),
        ScalarType::UInt(maximum) => Value::UInt {
            number: BigUint::from(0u8),
            maximum,
        },
        ScalarType::Bytes32 => Value::Bytes(vec![0; 32]),
        ScalarType::Bytes(length) => Value::Bytes(vec![0; length]),
        ScalarType::OpaqueBytes => Value::OpaqueBytes(Vec::new()),
        ScalarType::OpaqueString => Value::OpaqueString(String::new()),
        ScalarType::JubjubScalar => Value::JubjubScalar(jubjub::scalar("0")?),
        ScalarType::JubjubPoint => {
            Value::JubjubPoint(jubjub::point(Fr::from(0u64), Fr::from(1u64))?)
        }
        ScalarType::Foreign(ty) => Value::Foreign(foreign::ForeignValue::zero(ty)?),
    })
}
#[derive(Clone, Deserialize)]
pub struct Config {
    #[serde(deserialize_with = "deserialize_unique_config_map")]
    pub inputs: BTreeMap<String, Json>,
    #[serde(deserialize_with = "deserialize_unique_config_map")]
    pub state: BTreeMap<String, Json>,
    #[serde(rename = "negativeCases", default)]
    pub negative_cases: Vec<NegativeCase>,
    #[serde(rename = "replayReason", default)]
    pub replay_reason: RejectionReason,
}

fn deserialize_unique_config_map<'de, D>(
    deserializer: D,
) -> Result<BTreeMap<String, Json>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct UniqueMap;

    impl<'de> serde::de::Visitor<'de> for UniqueMap {
        type Value = BTreeMap<String, Json>;

        fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter.write_str("an object with unique member names")
        }

        fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
        where
            A: serde::de::MapAccess<'de>,
        {
            let mut values = BTreeMap::new();
            while let Some(key) = map.next_key::<String>()? {
                let std::collections::btree_map::Entry::Vacant(entry) = values.entry(key) else {
                    return Err(serde::de::Error::custom("duplicate configuration member"));
                };
                entry.insert(map.next_value()?);
            }
            Ok(values)
        }
    }

    deserializer.deserialize_map(UniqueMap)
}

/// Private decoding errors retain locations, never parser messages or values.
pub fn parse_private_config(bytes: &[u8]) -> Result<Config> {
    serde_json::from_slice(bytes).map_err(|error| {
        anyhow!(
            "invalid private configuration (line {}, column {})",
            error.line(),
            error.column()
        )
    })
}
#[derive(Clone, Copy, Default, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RejectionReason {
    #[default]
    Circuit,
    StateTranscript,
}

#[derive(Clone, Deserialize)]
pub struct NegativeCase {
    #[serde(default)]
    pub reason: RejectionReason,
    pub name: String,
    #[serde(deserialize_with = "deserialize_unique_config_map")]
    pub inputs: BTreeMap<String, Json>,
}

#[cfg(test)]
mod private_config_tests {
    use super::*;

    #[test]
    fn rejects_duplicate_decoded_config_map_names() {
        let cases: &[&[u8]] = &[
            br#"{"inputs":{"left":"1","left":"2"},"state":{}}"#,
            br#"{"inputs":{},"state":{"total":"0","\u0074otal":"1"}}"#,
            br#"{"inputs":{},"state":{},"negativeCases":[{"name":"retry","inputs":{"left":"1","\u006ceft":"2"}}]}"#,
            br#"{"inputs":{"SECRET_KEY":"SECRET_VALUE","SECRET_KEY":"SECRET_VALUE"},"state":{}}"#,
        ];
        for bytes in cases {
            let error = parse_private_config(bytes)
                .err()
                .expect("a duplicate member must fail before preparation");
            let diagnostic = format!("{error:?}");
            assert!(diagnostic.starts_with("invalid private configuration (line 1, column "));
            assert!(!diagnostic.contains("SECRET_KEY"));
            assert!(!diagnostic.contains("SECRET_VALUE"));
            assert!(!diagnostic.contains("duplicate configuration member"));
            assert_eq!(error.chain().count(), 1);
        }
    }

    #[test]
    fn accepts_unique_names_in_any_order() {
        let config = parse_private_config(
            br#"{"inputs":{"right":"2","expected":"3","\u006ceft":"1"},"state":{"total":"0"}}"#,
        )
        .unwrap();
        assert_eq!(
            config.inputs.keys().map(String::as_str).collect::<Vec<_>>(),
            ["expected", "left", "right"]
        );
        assert_eq!(config.inputs["left"].as_str(), Some("1"));
        assert_eq!(config.state["total"].as_str(), Some("0"));
        assert!(config.negative_cases.is_empty());
    }
}

fn input_value(ty: &str, json: &Json) -> Result<Value> {
    match ScalarType::parse(ty)? {
        ScalarType::Native => Ok(Value::Native(canonical_field(
            json.as_str()
                .ok_or_else(|| anyhow!("Native input requires decimal string"))?,
        )?)),
        ScalarType::Bool => Ok(Value::Bool(
            json.as_bool()
                .ok_or_else(|| anyhow!("Bool input requires boolean"))?,
        )),
        ScalarType::UInt(maximum) => Ok(Value::UInt {
            number: canonical_unsigned(
                json.as_str()
                    .ok_or_else(|| anyhow!("unsigned input requires decimal string"))?,
                &maximum,
            )?,
            maximum,
        }),
        bytes_type @ (ScalarType::Bytes32 | ScalarType::Bytes(_)) => {
            let object = json
                .as_object()
                .ok_or_else(|| anyhow!("expected bytes object"))?;
            ensure!(
                object.len() == 2 && object.get("kind").and_then(Json::as_str) == Some("bytes"),
                "invalid bytes object"
            );
            let values = object
                .get("values")
                .and_then(Json::as_array)
                .ok_or_else(|| anyhow!("expected bytes array"))?;
            ensure!(
                values.len() == bytes_type.bytes_length().unwrap(),
                "byte input length mismatch"
            );
            let bytes = values
                .iter()
                .map(|value| {
                    value
                        .as_u64()
                        .and_then(|value| u8::try_from(value).ok())
                        .ok_or_else(|| anyhow!("expected canonical byte integer"))
                })
                .collect::<Result<Vec<_>>>()?;
            Ok(Value::Bytes(bytes))
        }
        ScalarType::OpaqueBytes => {
            let object = json
                .as_object()
                .ok_or_else(|| anyhow!("expected opaque byte object"))?;
            ensure!(
                object.len() == 2
                    && object.get("kind").and_then(Json::as_str) == Some("opaqueBytes"),
                "invalid opaque byte object"
            );
            let values = object
                .get("values")
                .and_then(Json::as_array)
                .ok_or_else(|| anyhow!("expected opaque byte array"))?;
            ensure!(
                values.len() <= scalars::MAX_OPAQUE_BYTES_LENGTH,
                "opaque byte value exceeds native limit"
            );
            let bytes = values
                .iter()
                .map(|value| {
                    value
                        .as_u64()
                        .and_then(|value| u8::try_from(value).ok())
                        .ok_or_else(|| anyhow!("expected canonical opaque byte integer"))
                })
                .collect::<Result<Vec<_>>>()?;
            let value = Value::OpaqueBytes(bytes);
            value.validate()?;
            Ok(value)
        }
        ScalarType::OpaqueString => {
            let object = json
                .as_object()
                .ok_or_else(|| anyhow!("expected opaque string object"))?;
            ensure!(
                object.len() == 2
                    && object.get("kind").and_then(Json::as_str) == Some("opaqueString"),
                "invalid opaque string object"
            );
            let text = object
                .get("value")
                .and_then(Json::as_str)
                .ok_or_else(|| anyhow!("expected opaque UTF-8 string value"))?;
            ensure!(
                text.len() <= scalars::MAX_OPAQUE_STRING_LENGTH,
                "opaque string exceeds byte limit"
            );
            let value = Value::OpaqueString(text.to_owned());
            value.validate()?;
            Ok(value)
        }
        ScalarType::JubjubScalar => {
            let object = json
                .as_object()
                .ok_or_else(|| anyhow!("expected JubjubScalar object"))?;
            ensure!(
                object.len() == 2
                    && object.get("kind").and_then(Json::as_str) == Some("jubjubScalar"),
                "invalid JubjubScalar object"
            );
            let value = object
                .get("value")
                .and_then(Json::as_str)
                .ok_or_else(|| anyhow!("JubjubScalar requires canonical decimal value"))?;
            Ok(Value::JubjubScalar(jubjub::scalar(value)?))
        }
        ScalarType::JubjubPoint => {
            let object = json
                .as_object()
                .ok_or_else(|| anyhow!("expected JubjubPoint object"))?;
            ensure!(
                object.len() == 3
                    && object.get("kind").and_then(Json::as_str) == Some("jubjubPoint"),
                "invalid JubjubPoint object"
            );
            let x = canonical_field(
                object
                    .get("x")
                    .and_then(Json::as_str)
                    .ok_or_else(|| anyhow!("JubjubPoint requires canonical x coordinate"))?,
            )?;
            let y = canonical_field(
                object
                    .get("y")
                    .and_then(Json::as_str)
                    .ok_or_else(|| anyhow!("JubjubPoint requires canonical y coordinate"))?,
            )?;
            Ok(Value::JubjubPoint(jubjub::point(x, y)?))
        }
        ScalarType::Foreign(ty) => {
            let object = json
                .as_object()
                .ok_or_else(|| anyhow!("expected foreign value object"))?;
            ensure!(
                object.len() == 3
                    && object.get("kind").and_then(Json::as_str) == Some("foreign")
                    && object.get("type").and_then(Json::as_str) == Some(ty.source_name()),
                "invalid foreign value object"
            );
            let values = object
                .get("bytes")
                .and_then(Json::as_array)
                .ok_or_else(|| anyhow!("expected foreign byte array"))?;
            ensure!(
                values.len() == ty.byte_len(),
                "foreign byte length mismatch"
            );
            let bytes = values
                .iter()
                .map(|value| {
                    value
                        .as_u64()
                        .and_then(|value| u8::try_from(value).ok())
                        .ok_or_else(|| anyhow!("expected canonical foreign byte"))
                })
                .collect::<Result<Vec<_>>>()?;
            Ok(Value::Foreign(foreign::ForeignValue::from_bytes(
                ty, &bytes,
            )?))
        }
    }
}
fn validate_circuit_input_byte_scope(input: &Input) -> Result<()> {
    ensure!(
        matches!(input.visibility.as_str(), "public" | "private"),
        "unsupported input visibility"
    );
    let ty = ScalarType::parse(&input.ty)?;
    ensure!(
        ty.bytes_length()
            .is_none_or(|length| length <= scalars::MAX_PACKED_INPUT_LENGTH),
        "fixed byte input exceeds the native input limit"
    );
    Ok(())
}

fn validate_environment_schema(plan: &Plan) -> Result<()> {
    ensure!(plan.continuations.is_empty(), "typed call requires continuation preparation");
    validate_opaque_bytes_codec(plan)?;
    ensure!(plan.schema_version == 2, "unsupported plan schema");
    ensure!(
        profile::validate_plan(plan.target.as_deref(), plan.target_profile.as_ref()),
        "plan target differs from linked native profile"
    );
    ensure!(!plan.entrypoint.is_empty(), "missing entrypoint");
    let names: BTreeSet<_> = plan
        .circuit
        .inputs
        .iter()
        .map(|input| input.name.as_str())
        .collect();
    ensure!(
        names.len() == plan.circuit.inputs.len(),
        "duplicate input name"
    );
    for input in &plan.circuit.inputs {
        validate_circuit_input_byte_scope(input)?;
    }
    call_input_header(&plan.circuit.inputs, &plan.call_inputs)?;
    validate_record_operation_schemas(plan)?;
    validate_typed_key_pushes(plan)?;
    let mut output_names = BTreeSet::new();
    for output in &plan.circuit.outputs {
        ensure!(
            output.visibility == "public",
            "unsupported output visibility"
        );
        ensure!(
            !output.name.is_empty()
                && !names.contains(output.name.as_str())
                && output_names.insert(output.name.as_str()),
            "output shadows an existing name"
        );
        ScalarType::parse(&output.ty)?;
    }
    let mut shared_names = BTreeSet::new();
    for (name, _) in &plan.circuit.shared_bindings {
        ensure!(
            !name.is_empty()
                && !names.contains(name.as_str())
                && !output_names.contains(name.as_str())
                && shared_names.insert(name.as_str()),
            "shared binding shadows an existing name"
        );
    }
    for output in &plan.circuit.outputs {
        let mut local = BTreeSet::new();
        let mut expression = &output.expression;
        loop {
            match expression {
                Expr::Let { name, body, .. } => {
                    local.insert(name.as_str());
                    expression = body;
                }
                Expr::Lets { bindings, body } => {
                    local.extend(bindings.iter().map(|(name, _)| name.as_str()));
                    expression = body;
                }
                Expr::Cast { value, .. } | Expr::AssertThen { body: value, .. } => {
                    expression = value;
                }
                Expr::Reference { name } => {
                    ensure!(
                        names.contains(name.as_str())
                            || output_names.contains(name.as_str())
                            || shared_names.contains(name.as_str())
                            || local.contains(name.as_str()),
                        "unbound circuit output reference"
                    );
                    break;
                }
                _ => break,
            }
        }
    }
    ensure!(plan.returns.len() <= 256, "too many call returns");
    validate_return_views_specs(
        &plan.return_views,
        plan.returns.iter().map(|output| {
            (
                output.name.as_str(),
                output.ty.as_str(),
                output.visibility.as_str(),
            )
        }),
    )?;
    Ok(())
}

fn call_byte_input_fields(name: &str, length: usize) -> impl Iterator<Item = (String, u64)> + '_ {
    let chunks = length.div_ceil(31);
    (0..chunks).map(move |index| {
        let width = (length - (chunks - 1 - index) * 31).min(31);
        (format!("{name}_call_chunk_{index}"), (width * 8) as u64)
    })
}

fn call_input_header(inputs: &[Input], call_inputs: &[String]) -> Result<Vec<(String, Json)>> {
    ensure!(call_inputs.len() <= 256, "too many native call inputs");
    let native = Json::String("Scalar<BLS12-381>".into());
    let mut names = BTreeSet::new();
    let mut header = Vec::new();
    let mut field_count = 0;
    for name in call_inputs {
        ensure!(
            !name.is_empty() && names.insert(name.as_str()),
            "invalid native call input list"
        );
        let input = inputs
            .iter()
            .find(|input| input.name == *name)
            .ok_or_else(|| anyhow!("native call input is not declared by the circuit"))?;
        ensure!(
            input.visibility == "private",
            "native call inputs must name private circuit inputs"
        );
        let ty = ScalarType::parse(&input.ty)?;
        field_count += ty.call_return_fields();
        ensure!(field_count <= 256, "too many native call argument fields");
        if let Some(length) = ty.bytes_length() {
            header.extend(
                call_byte_input_fields(name, length)
                    .map(|(field, _)| (format!("%input_{field}"), native.clone())),
            );
        } else {
            match ty {
                ScalarType::JubjubPoint => {
                    for axis in ["x", "y"] {
                        header.push((format!("%input_{name}_{axis}"), native.clone()));
                    }
                }
                ScalarType::Foreign(ty) => {
                    header.push((
                        format!("%input_{name}"),
                        serde_json::to_value(ty.native_type())?,
                    ));
                }
                _ => header.push((format!("%input_{name}"), native.clone())),
            }
        }
    }
    ensure!(
        header
            .iter()
            .map(|(name, _)| name)
            .collect::<BTreeSet<_>>()
            .len()
            == header.len(),
        "native call argument projections collide"
    );
    Ok(header)
}

fn validate_call_input_header_json(expected: &[(String, Json)], circuit: &Json) -> Result<()> {
    let inputs = match circuit.get("inputs") {
        Some(Json::Array(inputs)) => inputs.as_slice(),
        None if expected.is_empty() => &[],
        _ => bail!("invalid native circuit input header"),
    };
    ensure!(
        inputs.len() == expected.len(),
        "native circuit input header mismatch"
    );
    for (header, (name, ty)) in inputs.iter().zip(expected) {
        let object = header
            .as_object()
            .ok_or_else(|| anyhow!("invalid native circuit input header"))?;
        ensure!(
            object.len() == 2
                && object.get("name").and_then(Json::as_str) == Some(name.as_str())
                && object.get("type") == Some(ty),
            "native circuit inputs do not match declared call inputs"
        );
    }
    Ok(())
}

fn call_input_names(metadata: &Json) -> Result<Vec<String>> {
    match metadata.get("callInputs") {
        None => Ok(Vec::new()),
        Some(Json::Array(inputs)) if inputs.len() <= 256 => inputs
            .iter()
            .map(|input| {
                input
                    .as_str()
                    .map(str::to_owned)
                    .ok_or_else(|| anyhow!("native call input name must be a string"))
            })
            .collect(),
        _ => bail!("invalid native call input list"),
    }
}

pub(crate) fn validate_call_inputs_json(plan: &Json, circuit: &Json) -> Result<()> {
    let call_inputs = call_input_names(plan)?;
    let inputs = plan
        .get("circuit")
        .and_then(|value| value.get("inputs"))
        .and_then(Json::as_array)
        .ok_or_else(|| anyhow!("invalid plan circuit inputs"))?
        .iter()
        .map(|input| {
            Ok(Input {
                name: input
                    .get("name")
                    .and_then(Json::as_str)
                    .ok_or_else(|| anyhow!("invalid plan input name"))?
                    .to_owned(),
                ty: input
                    .get("type")
                    .and_then(Json::as_str)
                    .ok_or_else(|| anyhow!("invalid plan input type"))?
                    .to_owned(),
                visibility: input
                    .get("visibility")
                    .and_then(Json::as_str)
                    .ok_or_else(|| anyhow!("invalid plan input visibility"))?
                    .to_owned(),
            })
        })
        .collect::<Result<Vec<_>>>()?;
    for input in &inputs {
        validate_circuit_input_byte_scope(input)?;
    }
    validate_call_input_header_json(&call_input_header(&inputs, &call_inputs)?, circuit)
}

fn validate_return_views_specs<'a>(
    views: &[ReturnView],
    returns: impl IntoIterator<Item = (&'a str, &'a str, &'a str)>,
) -> Result<BTreeSet<String>> {
    ensure!(views.len() <= 256, "too many composite return views");
    let mut physical = BTreeMap::new();
    let mut logical_names = BTreeSet::new();
    let mut total_fields = 0usize;
    for (index, (name, ty, visibility)) in returns.into_iter().enumerate() {
        ensure!(
            visibility == "public" && !name.is_empty() && logical_names.insert(name),
            "invalid call return declaration"
        );
        let scalar = ScalarType::parse(ty)?;
        total_fields = total_fields
            .checked_add(scalar.call_return_fields())
            .ok_or_else(|| anyhow!("too many native call return fields"))?;
        ensure!(total_fields <= 256, "too many native call return fields");
        physical.insert(name, (index, ty));
    }

    let mut grouped = BTreeSet::new();
    for view in views {
        ensure!(
            !view.name.is_empty()
                && view.name.len() <= 4096
                && logical_names.insert(view.name.as_str())
                && view.fields.len() <= 256,
            "invalid or colliding composite return view"
        );
        let schema_bytes = serde_json::to_vec(&view.schema)?;
        let schema = Schema::from_json(&schema_bytes)?;
        let leaf_types = schema.leaf_types()?;
        let byte_ranges = schema.byte_leaf_ranges()?;
        let mut reduction = 0usize;
        let mut previous_end = None;
        let mut packed_names = BTreeSet::new();
        for packed in &view.packed_bytes_fields {
            ensure!(
                packed.byte_length > 0,
                "packed byte return range is outside its schema"
            );
            ensure!(
                packed.byte_length <= leaf_types.len() && packed.leaf_offset <= leaf_types.len(),
                "packed byte return range is outside its schema"
            );
            let packed_end = packed
                .leaf_offset
                .checked_add(packed.byte_length)
                .ok_or_else(|| anyhow!("packed byte return range overflows its schema"))?;
            ensure!(
                packed_end <= leaf_types.len(),
                "packed byte return range is outside its schema"
            );
            let chunks = packed.byte_length.div_ceil(31);
            let high_width = packed.byte_length - 31 * (chunks - 1);
            let expected_widths = std::iter::once(high_width)
                .chain(std::iter::repeat_n(31, chunks - 1))
                .collect::<Vec<_>>();
            ensure!(
                packed.chunk_widths == expected_widths
                    && packed.fields.len() == expected_widths.len(),
                "packed byte return has invalid FAB chunk widths"
            );
            ensure!(
                byte_ranges.contains(&(packed.leaf_offset, packed.byte_length)),
                "packed byte return range does not select byte leaves"
            );
            ensure!(
                previous_end.is_none_or(|end| end <= packed.leaf_offset),
                "packed byte returns overlap or are out of logical order"
            );
            previous_end = Some(packed_end);
            ensure!(
                packed
                    .fields
                    .iter()
                    .all(|field| packed_names.insert(field.as_str())),
                "packed byte return field is repeated"
            );
            let position = view
                .fields
                .iter()
                .position(|field| field == &packed.fields[0])
                .ok_or_else(|| anyhow!("packed byte return references a missing field"))?;
            ensure!(
                view.fields.get(position..position + packed.fields.len())
                    == Some(packed.fields.as_slice()),
                "packed byte return chunks must be contiguous"
            );
            reduction = reduction
                .checked_add(packed.byte_length - packed.fields.len())
                .ok_or_else(|| anyhow!("packed byte return reduction overflow"))?;
        }
        ensure!(
            reduction <= schema.counts().leaves
                && schema.counts().leaves - reduction == view.fields.len(),
            "composite return field count differs from its schema"
        );
        let packed = view
            .packed_bytes_fields
            .iter()
            .map(|field| (field.leaf_offset, field))
            .collect::<BTreeMap<_, _>>();
        let mut logical_index = 0usize;
        let mut physical_index = 0usize;
        let mut physical_types = BTreeMap::new();
        while logical_index < leaf_types.len() {
            if let Some(field) = packed.get(&logical_index) {
                ensure!(
                    view.fields
                        .get(physical_index..physical_index + field.fields.len())
                        == Some(field.fields.as_slice()),
                    "packed byte return fields do not follow logical schema order"
                );
                for name in &field.fields {
                    physical_types.insert(name.as_str(), "Native");
                }
                logical_index += field.byte_length;
                physical_index += field.fields.len();
            } else {
                let field = view
                    .fields
                    .get(physical_index)
                    .ok_or_else(|| anyhow!("composite return field is missing"))?;
                let expected_type = match leaf_types[logical_index].as_str() {
                    "OpaqueBytes" | "OpaqueString" => leaf_types[logical_index].as_str(),
                    _ => "Native",
                };
                physical_types.insert(field.as_str(), expected_type);
                logical_index += 1;
                physical_index += 1;
            }
        }
        ensure!(
            physical_index == view.fields.len(),
            "composite return mapping did not consume all physical fields"
        );
        let mut nominal_paths = BTreeSet::new();
        for nominal_field in &view.nominal_uint_fields {
            ensure!(
                !nominal_field.name.is_empty(),
                "missing nominal UInt return identity"
            );
            ensure!(
                nominal_paths.insert(nominal_field.path.as_slice()),
                "duplicate nominal UInt return field path"
            );
            let schema_maximum = schema.uint_leaf_maximum(&nominal_field.path)?;
            ensure!(
                schema_maximum.to_str_radix(10) == nominal_field.maximum,
                "nominal UInt return field maximum differs from its checked schema"
            );
        }
        let mut previous_index = None;
        for field in &view.fields {
            let (index, ty) = physical
                .get(field.as_str())
                .ok_or_else(|| anyhow!("composite return references an unknown field"))?;
            ensure!(
                physical_types.get(field.as_str()).copied() == Some(*ty)
                    && grouped.insert(field.clone()),
                "composite return field type differs from its qualified schema"
            );
            ensure!(
                previous_index.is_none_or(|previous| previous < *index),
                "composite return fields are out of order"
            );
            previous_index = Some(*index);
        }
    }
    Ok(grouped)
}

pub(crate) fn validate_return_views_json(plan: &Json) -> Result<()> {
    let views = match plan.get("returnViews") {
        None => Vec::new(),
        Some(value) => serde_json::from_value::<Vec<ReturnView>>(value.clone())?,
    };
    let returns = match plan.get("returns") {
        None => &[][..],
        Some(Json::Array(values)) => values.as_slice(),
        _ => bail!("invalid call return schema"),
    };
    let returns = returns
        .iter()
        .map(|output| {
            Ok((
                output["name"]
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid call return name"))?,
                output["type"]
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid call return type"))?,
                output["visibility"]
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid call return visibility"))?,
            ))
        })
        .collect::<Result<Vec<_>>>()?;
    validate_return_views_specs(&views, returns)?;
    Ok(())
}

fn plan_input_value(plan: &Plan, ty: &str, json: &Json) -> Result<Value> {
    let value = input_value(ty, json)?;
    if plan.opaque_bytes_codec.as_deref() == Some(BINARY_KEY_CODEC) {
        binary_key_value(value)
    } else {
        Ok(value)
    }
}

fn parse_input_environment(
    plan: &Plan,
    inputs: &BTreeMap<String, Json>,
    allow_missing_private: bool,
) -> Result<Environment> {
    validate_environment_schema(plan)?;
    let names: BTreeSet<_> = plan
        .circuit
        .inputs
        .iter()
        .map(|input| input.name.as_str())
        .collect();
    ensure!(
        inputs.keys().all(|name| names.contains(name.as_str())),
        "input schema mismatch (missing or unknown input)"
    );
    let mut env = BTreeMap::new();
    for input in &plan.circuit.inputs {
        ensure!(
            matches!(input.visibility.as_str(), "public" | "private"),
            "unsupported input visibility"
        );
        ScalarType::parse(&input.ty)?;
        if let Some(value) = inputs.get(&input.name) {
            let parsed = plan_input_value(plan, &input.ty, value)
                .with_context(|| format!("invalid input '{}'", input.name))?;
            env.insert(input.name.clone(), parsed);
        } else {
            ensure!(
                allow_missing_private && input.visibility == "private",
                "input schema mismatch (missing or unknown input)"
            );
        }
    }
    Ok(env)
}

fn evaluate_circuit_outputs(plan: &Plan, env: &mut Environment) -> Result<()> {
    validate_shared_binding_environment(plan, env)?;
    let shared_bindings =
        if plan.circuit.outputs.is_empty() || plan.circuit.shared_bindings.is_empty() {
            Vec::new()
        } else {
            evaluate_shared_bindings(plan, env)?
        };
    let mut local = if shared_bindings.is_empty() {
        None
    } else {
        Some(circuit_output_environment(env, &shared_bindings)?)
    };
    for o in &plan.circuit.outputs {
        let v = evaluate(&o.expression, local.as_ref().unwrap_or(env))?;
        ensure!(
            v.scalar_type() == ScalarType::parse(&o.ty)?,
            "output type mismatch"
        );
        env.insert(o.name.clone(), v.clone());
        if let Some(local) = &mut local {
            local.insert(o.name.clone(), v);
        }
    }
    Ok(())
}

pub fn environment(plan: &Plan, inputs: &BTreeMap<String, Json>) -> Result<Environment> {
    let mut env = parse_input_environment(plan, inputs, false)?;
    evaluate_circuit_outputs(plan, &mut env)?;
    Ok(env)
}
pub fn create_state(plan: &Plan, config: &BTreeMap<String, Json>) -> Result<ChargedState<Db>> {
    validate_opaque_bytes_codec(plan)?;
    ensure!(
        plan.state.len() <= MAX_FIELDS,
        "contract state has too many fields"
    );
    ensure!(
        !stored_opaque_bytes(&plan.state) || plan.state.len() < SEGMENT,
        "opaque byte state exceeds native root limit"
    );
    ensure!(
        config.len() == plan.state.len(),
        "initial state schema mismatch"
    );
    let mut values = Vec::new();
    for d in &plan.state {
        let value = config
            .get(&d.name)
            .ok_or_else(|| anyhow!("missing initial state cell"))?;
        if d.kind.get("merkleTree").is_some() {
            let (depth, historic) = checked_merkle_tree_schema(&d.kind)?;
            ensure!(
                value.as_array().is_some_and(Vec::is_empty),
                "initial MerkleTree must be explicitly empty"
            );
            values.push(merkle_tree_default_state(depth, historic, false));
        } else if d.kind.get("opaqueString") == Some(&Json::Bool(true)) {
            values.push(StateValue::Cell(Sp::new(constructor::opaque_string(
                value,
            )?)));
        } else if let Some(ty) = d.kind.get("cell").and_then(Json::as_str) {
            validate_storage_scalar_type(&ScalarType::parse(ty)?)?;
            let value = input_value(ty, value)?;
            values.push(StateValue::Cell(Sp::new(aligned_storage_cell(&value)?)));
        } else if let Some(types) = d.kind.get("map").and_then(Json::as_array) {
            ensure!(
                types.len() == 2
                    && types
                        .iter()
                        .all(|t| t.as_str().is_some_and(|t| ScalarType::parse(t).is_ok())),
                "unsupported map schema"
            );
            ledger_key_type(&types[0])?;
            let value_type = types[1]
                .as_str()
                .ok_or_else(|| anyhow!("invalid map value schema"))?;
            validate_storage_scalar_type(&ScalarType::parse(value_type)?)?;
            ensure!(
                value.as_array().is_some_and(|a| a.is_empty()),
                "initial map must be explicitly empty"
            );
            values.push(StateValue::Map(Default::default()));
        } else if let Some(schema) = d.kind.get("tree") {
            validate_tree_schema(schema, 0, true)?;
            if schema.get("numberedSet").is_some() {
                ensure!(
                    value.as_array().is_some_and(Vec::is_empty),
                    "initial NumberedSet must be empty"
                );
                values.push(StateValue::Array(
                    vec![
                        StateValue::Cell(Sp::new(0u64.into())),
                        StateValue::Map(Default::default()),
                    ]
                    .into(),
                ));
            } else if schema.get("list").is_some() {
                ensure!(
                    value.as_array().is_some_and(Vec::is_empty),
                    "initial list must be empty"
                );
                values.push(empty_native_list());
            } else if schema.get("counter") == Some(&Json::Bool(true)) {
                values.push(StateValue::Cell(Sp::new(aligned(
                    &input_value("UIntRange<18446744073709551616>", value)?,
                    "u64",
                )?)));
            } else if let Some(ty) = schema.get("scalar").and_then(Json::as_str) {
                values.push(StateValue::Cell(Sp::new(aligned_storage_cell(
                    &input_value(ty, value)?,
                )?)));
            } else if let Some(schema) = schema.get("composite") {
                let schema = checked_root_cell_record_schema(schema)?;
                let fields = record_values_from_json(&schema, value)?;
                values.push(StateValue::Cell(Sp::new(aligned_record_value(
                    &schema, &fields,
                )?)));
            } else {
                ensure!(
                    value.as_array().is_some_and(|items| items.is_empty()),
                    "initial map tree must be explicitly empty"
                );
                values.push(StateValue::Map(Default::default()));
            }
        } else {
            bail!("unsupported state kind");
        }
    }
    if stored_opaque_bytes(&plan.state) {
        values.push(codec_marker_cell(plan.opaque_bytes_codec.as_deref()));
    }
    let state = ChargedState::new(join_root(values));
    Ok(state)
}

fn checked_merkle_tree_schema(schema: &Json) -> Result<(u8, bool)> {
    let fields = schema
        .as_object()
        .ok_or_else(|| anyhow!("invalid MerkleTree schema"))?;
    let historic = match fields.get("historic") {
        None if fields.len() == 1 => false,
        Some(Json::Bool(historic)) if fields.len() == 2 => *historic,
        _ => bail!("invalid MerkleTree schema"),
    };
    let depth = fields
        .get("merkleTree")
        .and_then(Json::as_u64)
        .ok_or_else(|| anyhow!("invalid MerkleTree schema"))?;
    ensure!(
        (2..=32).contains(&depth),
        "MerkleTree depth must be between 2 and 32"
    );
    Ok((depth.try_into()?, historic))
}

fn ensure_merkle_tree_depth(plan: &Plan, slot: u32, keys: &[PathPart], depth: u8) -> Result<bool> {
    ensure!(keys.len() <= 12, "MerkleTree path exceeds 12 keys");
    let schema = if keys.is_empty() {
        &plan
            .state
            .get(slot as usize)
            .ok_or_else(|| anyhow!("state slot out of range"))?
            .kind
    } else {
        tree_schema_at_path(plan, slot, keys.len())?
    };
    let (declared_depth, historic) = checked_merkle_tree_schema(schema)?;
    ensure!(
        declared_depth == depth,
        "MerkleTree operation depth differs from state schema"
    );
    Ok(historic)
}

fn ensure_merkle_tree_reset_mode(
    plan: &Plan,
    slot: u32,
    keys: &[PathPart],
    depth: u8,
    empty_history: bool,
) -> Result<bool> {
    let historic = ensure_merkle_tree_depth(plan, slot, keys, depth)?;
    ensure!(
        !empty_history || (!keys.is_empty() && historic),
        "emptyHistory requires a nested historic MerkleTree"
    );
    Ok(historic)
}

fn merkle_tree_default_state(depth: u8, historic: bool, empty_history: bool) -> StateValue<Db> {
    let mut values = vec![
        StateValue::BoundedMerkleTree(MerkleTree::<(), Db>::blank(depth)),
        StateValue::Cell(Sp::new(0u64.into())),
    ];
    if historic {
        let history = if empty_history {
            HashMap::default()
        } else {
            [(field_value(Fr::from(0u64)), StateValue::Null)]
                .into_iter()
                .collect()
        };
        values.push(StateValue::Map(history));
    }
    StateValue::Array(values.into())
}

type HistoricRoots = HashMap<AlignedValue, StateValue<Db>, Db>;

fn merkle_tree_parts(
    state: &StateValue<Db>,
    depth: u8,
    historic: bool,
) -> Result<(&MerkleTree<(), Db>, u64, Option<&HistoricRoots>)> {
    let StateValue::Array(node) = state else {
        bail!("MerkleTree state must be an array");
    };
    ensure!(
        node.len() == 2 + usize::from(historic),
        "MerkleTree state has an invalid shape"
    );
    let Some(StateValue::BoundedMerkleTree(tree)) = node.get(0) else {
        bail!("MerkleTree state is missing its bounded tree");
    };
    ensure!(
        tree.height() == depth,
        "MerkleTree height differs from state schema"
    );
    let Some(StateValue::Cell(count)) = node.get(1) else {
        bail!("MerkleTree state is missing its insertion count");
    };
    let Value::UInt { number, .. } =
        decode_state_cell(count, "UIntRange<18446744073709551616>", "u64")?
    else {
        bail!("MerkleTree count must be UInt64");
    };
    let count: u64 = number.try_into()?;
    ensure!(
        count <= 1u64 << depth,
        "MerkleTree count exceeds its capacity"
    );
    let history = if historic {
        let Some(StateValue::Map(history)) = node.get(2) else {
            bail!("historic MerkleTree state is missing its root map");
        };
        let current = tree
            .root()
            .context("MerkleTree state has an unrehashed root")?
            .0;
        let has_current_root = history
            .get(&field_value(current))
            .is_some_and(|entry| matches!(*entry, StateValue::Null));
        ensure!(
            has_current_root || (history.is_empty() && count == 0 && current == Fr::from(0u64)),
            "historic MerkleTree root map is missing its current root"
        );
        Some(history)
    } else {
        None
    };
    Ok((tree, count, history))
}

fn read_state_value(
    plan: &Plan,
    context: &QueryContext<Db>,
    slot: u32,
    keys: &[AlignedValue],
) -> Result<StateValue<Db>> {
    let mut cell =
        Sp::new(root_field(context.state.get_ref(), plan.state.len(), slot as usize)?.clone());
    for (depth, key) in keys.iter().enumerate() {
        cell = match &*cell {
            StateValue::Map(map) => map
                .get(key)
                .ok_or_else(|| anyhow!("missing map path key"))?,
            StateValue::Array(parts)
                if depth == 0 && parts.len() == 2 && numbered_key(plan, slot)?.is_some() =>
            {
                let index = if key == &AlignedValue::from(0u8) {
                    0
                } else {
                    ensure!(
                        key == &AlignedValue::from(1u8),
                        "invalid NumberedSet component"
                    );
                    1
                };
                Sp::new(
                    parts
                        .get(index)
                        .context("missing NumberedSet component")?
                        .clone(),
                )
            }
            _ => bail!("state path does not address a map"),
        };
    }
    Ok((*cell).clone())
}

fn read_state_aligned(
    plan: &Plan,
    context: &QueryContext<Db>,
    slot: u32,
    keys: &[AlignedValue],
) -> Result<AlignedValue> {
    let StateValue::Cell(ref value) = read_state_value(plan, context, slot, keys)? else {
        bail!("expected state cell")
    };
    Ok((**value).clone())
}

fn read_state_cell(
    plan: &Plan,
    context: &QueryContext<Db>,
    slot: u32,
    keys: &[AlignedValue],
    ty: &str,
    alignment: &str,
) -> Result<Value> {
    let stored = read_state_aligned(plan, context, slot, keys)?;
    decode_state_cell(&stored, ty, alignment)
}

fn decode_state_cell(value: &AlignedValue, ty: &str, alignment: &str) -> Result<Value> {
    ensure!(
        value.alignment.fits(&value.value),
        "state cell encoding mismatch"
    );
    let parsed = ScalarType::parse(ty)?;
    validate_storage_scalar_type(&parsed)?;
    let decoded = if matches!(parsed, ScalarType::OpaqueBytes | ScalarType::OpaqueString) {
        ensure!(
            alignment == "compress",
            "opaque read requires Compress alignment"
        );
        ensure!(
            value.alignment == Alignment::singleton(AlignmentAtom::Compress),
            "opaque state cell alignment mismatch"
        );
        ensure!(value.value.0.len() == 1, "invalid opaque atom count");
        let atom = &value.value.0[0];
        let decoded = if parsed == ScalarType::OpaqueBytes {
            Value::OpaqueBytes(scalars::decode_opaque_bytes_atom(atom)?)
        } else {
            scalars::validate_opaque_string_atom(atom)?;
            Value::OpaqueString(String::from_utf8(atom.0.clone())?)
        };
        decoded.validate()?;
        decoded
    } else if let Some(length) = parsed.bytes_length() {
        ensure!(
            byte_alignment_length(alignment)? == Some(length),
            "byte state read alignment mismatch"
        );
        ensure!(
            value.alignment
                == Alignment::singleton(AlignmentAtom::Bytes {
                    length: length as u32,
                }),
            "byte state cell alignment mismatch"
        );
        ensure!(value.value.0.len() == 1, "invalid byte state atom count");
        let atom = value.value.0.first().expect("one atom checked");
        ensure!(atom.0.len() <= length, "byte state cell length mismatch");
        let mut bytes = atom.0.clone();
        bytes.resize(length, 0);
        Value::Bytes(bytes)
    } else {
        ensure!(
            matches!(alignment, "bit" | "u64") || alignment == stored_alignment(&parsed),
            "state read alignment differs from its type"
        );
        let mut fields = Vec::new();
        value.value_only_field_repr(&mut fields);
        match &parsed {
            ScalarType::Native => {
                ensure!(fields.len() == 1, "expected scalar state cell");
                Value::Native(fields[0])
            }
            ScalarType::Bool => {
                ensure!(fields.len() == 1, "expected scalar state cell");
                Value::Bool(
                    bool::try_from(fields[0]).map_err(|_| anyhow!("noncanonical state bool"))?,
                )
            }
            ScalarType::UInt(_) => {
                ensure!(fields.len() == 1, "expected scalar state cell");
                input_value(ty, &Json::String(field_decimal(fields[0])))?
            }
            ScalarType::Bytes32
            | ScalarType::Bytes(_)
            | ScalarType::OpaqueBytes
            | ScalarType::OpaqueString => {
                unreachable!("decoded above")
            }
            ScalarType::JubjubScalar | ScalarType::JubjubPoint => {
                decode_typed_scalar(&parsed, &fields)?
            }
            ScalarType::Foreign(_) => decode_typed_scalar(&parsed, &fields)?,
        }
    };
    let typed_scalar = match &parsed {
        ScalarType::JubjubScalar | ScalarType::JubjubPoint => true,
        ScalarType::Foreign(_) => true,
        _ => false,
    };
    let encoded = if parsed == ScalarType::OpaqueBytes {
        aligned_opaque_bytes(&decoded)?
    } else if parsed == ScalarType::OpaqueString {
        aligned_opaque_string(&decoded)?
    } else if parsed.bytes_length().is_some() {
        aligned_bytes(&decoded)?
    } else if typed_scalar {
        aligned_storage_cell(&decoded)?
    } else {
        aligned(&decoded, alignment)?
    };
    ensure!(
        *value == encoded,
        "state cell alignment or encoding mismatch"
    );
    Ok(decoded)
}

fn tree_schema_at_path(plan: &Plan, slot: u32, depth: usize) -> Result<&Json> {
    let mut schema = plan
        .state
        .get(slot as usize)
        .and_then(|state| state.kind.get("tree"))
        .ok_or_else(|| anyhow!("record path requires tree state"))?;
    ensure!(depth < 16, "record path exceeds native index limit");
    for _ in 0..depth {
        schema = schema
            .get("map")
            .and_then(Json::as_array)
            .filter(|parts| parts.len() == 2)
            .and_then(|parts| parts.get(1))
            .ok_or_else(|| anyhow!("record path exceeds declared schema"))?;
    }
    Ok(schema)
}

fn list_element_schema_at_path(plan: &Plan, slot: u32, depth: usize) -> Result<&Json> {
    ensure!(depth <= 13, "list path exceeds native insertion depth");
    tree_schema_at_path(plan, slot, depth)?
        .get("list")
        .ok_or_else(|| anyhow!("path does not select a List"))
}

/// Validate an operation's canonical scalar token or existing record schema against state.
/// `None` denotes the record wire form, `Some` denotes a scalar element.
fn list_operation_scalar_type(
    plan: &Plan,
    slot: u32,
    keys: &[PathPart],
    operation_schema: &Json,
) -> Result<Option<ScalarType>> {
    let element = list_element_schema_at_path(plan, slot, keys.len())?;
    if let Some(ty_name) = element.get("scalar").and_then(Json::as_str) {
        ensure!(
            operation_schema.as_str() == Some(ty_name),
            "List scalar operation differs from state schema"
        );
        return Ok(Some(validate_tree_scalar_type(ty_name)?));
    }
    let record = element
        .get("composite")
        .ok_or_else(|| anyhow!("List state requires a scalar or record element"))?;
    ensure!(
        operation_schema == record,
        "List record operation differs from state schema"
    );
    Ok(None)
}

fn list_scalar_atom_count(ty: &ScalarType) -> usize {
    match ty {
        ScalarType::JubjubPoint => 2,
        ScalarType::Foreign(ty) => ty.native_type().encoded_len(),
        _ => 1,
    }
}

fn scalar_payload_field_count(ty: &ScalarType) -> usize {
    match ty {
        ScalarType::Bytes32 => 2,
        ScalarType::Bytes(length) => length.div_ceil(31),
        ScalarType::JubjubPoint => 2,
        ScalarType::Foreign(ty) => ty.native_type().encoded_len(),
        _ => 1,
    }
}

fn list_scalar_popeq_impact_width(ty: &ScalarType) -> usize {
    2 + list_scalar_atom_count(ty) + scalar_payload_field_count(ty)
}

fn list_scalar_push_impact_width(ty: &ScalarType) -> usize {
    3 + list_scalar_atom_count(ty) + scalar_payload_field_count(ty)
}

fn validate_map_size_path(plan: &Plan, slot: u32, depth: usize) -> Result<()> {
    if numbered_key(plan, slot)?.is_some() {
        ensure!(depth == 1, "invalid NumberedSet map path");
        return Ok(());
    }
    let kind = &plan
        .state
        .get(slot as usize)
        .ok_or_else(|| anyhow!("state slot out of range"))?
        .kind;
    let schema = match kind.get("tree") {
        Some(_) => tree_schema_at_path(plan, slot, depth)?,
        None => {
            ensure!(depth == 0, "scalar map size does not take a key");
            kind
        }
    };
    if let Some(key) = schema.get("set") {
        if let Some(record) = ordinary_record_key_schema(key) {
            checked_record_key_schema(record)?;
        } else {
            ledger_key_type(key)?;
        }
        return Ok(());
    }
    ensure!(
        schema
            .get("map")
            .and_then(Json::as_array)
            .is_some_and(|parts| parts.len() == 2),
        "size path must select a Map"
    );
    Ok(())
}

fn empty_native_list() -> StateValue<Db> {
    StateValue::Array(
        vec![
            StateValue::Null,
            StateValue::Null,
            StateValue::Cell(Sp::new(0u64.into())),
        ]
        .into(),
    )
}

fn native_list_value(
    plan: &Plan,
    context: &QueryContext<Db>,
    slot: u32,
    keys: &[AlignedValue],
    schema: &Json,
) -> Result<(u64, Option<AlignedValue>)> {
    let StateValue::Array(ref node) = read_state_value(plan, context, slot, keys)? else {
        bail!("expected native List array")
    };
    ensure!(node.len() == 3, "invalid native List node width");
    let StateValue::Cell(length) = node.get(2).unwrap() else {
        bail!("invalid List length cell")
    };
    let Value::UInt { number, .. } =
        decode_state_cell(length, "UIntRange<18446744073709551616>", "u64")?
    else {
        unreachable!()
    };
    let length = u64::try_from(number).map_err(|_| anyhow!("invalid List length"))?;
    if length == 0 {
        ensure!(
            matches!(node.get(0), Some(StateValue::Null))
                && matches!(node.get(1), Some(StateValue::Null)),
            "invalid empty List sentinel"
        );
        return Ok((0, None));
    }
    ensure!(
        matches!(node.get(1), Some(StateValue::Array(_))),
        "invalid List tail"
    );
    let StateValue::Cell(head) = node.get(0).unwrap() else {
        bail!("invalid List head cell")
    };
    if let Some(ty_name) = schema.get("scalar").and_then(Json::as_str) {
        let ty = validate_tree_scalar_type(ty_name)?;
        decode_state_cell(head, ty_name, &stored_alignment(&ty))?;
    } else {
        let checked = checked_list_record_schema(
            schema
                .get("composite")
                .ok_or_else(|| anyhow!("List state requires a scalar or record element"))?,
        )?;
        decode_record_value(&checked, head)?;
    }
    Ok((length, Some((**head).clone())))
}

fn list_index(index: u8) -> Op<ResultModeVerify, Db> {
    Op::Idx {
        cached: false,
        push_path: false,
        path: vec![Key::Value(
            AlignedValue::from(index).try_into().expect("u8 index"),
        )]
        .try_into()
        .expect("one index"),
    }
}

fn merkle_tree_index(index: u8, push_path: bool) -> Op<ResultModeVerify, Db> {
    Op::Idx {
        cached: false,
        push_path,
        path: vec![Key::Value(
            AlignedValue::from(index)
                .try_into()
                .expect("u8 MerkleTree index"),
        )]
        .try_into()
        .expect("one MerkleTree index"),
    }
}

fn append_historic_merkle_root(program: &mut Program) -> Result<()> {
    program.extend([
        merkle_tree_index(2, true),
        Op::Dup { n: 2 },
        merkle_tree_index(0, false),
        Op::Root,
        push_native_state(StateValue::Null, true)?,
        Op::Ins {
            cached: false,
            n: 1,
        },
    ]);
    Ok(())
}

fn push_native_state(value: StateValue<Db>, storage: bool) -> Result<Op<ResultModeVerify, Db>> {
    Ok(Op::Push {
        storage,
        value: value
            .try_into_checked()
            .map_err(|_| anyhow!("invalid native state value for Push"))?,
    })
}

fn mint_amount(amount: &Expr, env: &Environment) -> Result<u64> {
    let Value::UInt { number, maximum } = evaluate(amount, env)? else {
        bail!("mint amount must be UInt64");
    };
    ensure!(maximum == u64::MAX.into(), "mint amount must be UInt64");
    Ok(number.try_into()?)
}

fn unshielded_amount(amount: &Expr, env: &Environment) -> Result<u128> {
    let Value::UInt { number, maximum } = evaluate(amount, env)? else {
        bail!("unshielded amount must be UInt128");
    };
    ensure!(
        maximum == u128::MAX.into(),
        "unshielded amount must be UInt128"
    );
    Ok(number.try_into()?)
}

fn append_unshielded_spend_claim(
    program: &mut Program,
    token: TokenType,
    amount: u128,
    is_contract: bool,
    recipient: HashOutput,
) -> Result<Op<ResultModeVerify, Db>> {
    let address = if is_contract {
        PublicAddress::Contract(ContractAddress(recipient))
    } else {
        PublicAddress::User(UserAddress(recipient))
    };
    let key = onchain_runtime::context::ClaimedUnshieldedSpendsKey(token, address);
    append_token_accumulation(program, 8, key.into(), amount.into())
}

fn append_token_accumulation(
    program: &mut Program,
    slot: u8,
    key: AlignedValue,
    amount: AlignedValue,
) -> Result<Op<ResultModeVerify, Db>> {
    program.extend([
        Op::Swap { n: 0 },
        Op::Idx {
            cached: true,
            push_path: true,
            path: vec![Key::Value(
                AlignedValue::from(slot).try_into().expect("u8 index"),
            )]
            .try_into()?,
        },
        push_native_state(StateValue::Cell(Sp::new(key)), false)?,
        Op::Dup { n: 1 },
        Op::Dup { n: 1 },
        Op::Member,
        push_native_state(StateValue::Cell(Sp::new(amount)), false)?,
        Op::Swap { n: 0 },
        Op::Neg,
        Op::Branch { skip: 4 },
        Op::Dup { n: 2 },
        Op::Dup { n: 2 },
        Op::Idx {
            cached: true,
            push_path: false,
            path: vec![Key::Stack].try_into()?,
        },
        Op::Add,
        Op::Ins { cached: true, n: 2 },
    ]);
    Ok(Op::Swap { n: 0 })
}

fn record_schema_at_path(plan: &Plan, slot: u32, depth: usize) -> Result<&Json> {
    tree_schema_at_path(plan, slot, depth)?
        .get("composite")
        .ok_or_else(|| anyhow!("path does not select a record"))
}

fn binary_key_value(value: Value) -> Result<Value> {
    if let Value::OpaqueBytes(bytes) = value {
        let key = Value::BinaryKey(bytes);
        key.validate()?;
        Ok(key)
    } else {
        Ok(value)
    }
}

fn aligned_ledger_key(
    expression: &Expr,
    ty: &ScalarType,
    env: &Environment,
) -> Result<AlignedValue> {
    let key = match (ty, expression) {
        (ScalarType::JubjubScalar, Expr::JubjubScalarToNative { value }) => evaluate(value, env)?,
        (ScalarType::JubjubScalar, _) => bail!("expected JubjubScalar key projection"),
        _ => evaluate(expression, env)?,
    };
    validate_ledger_key_value(ty, &key)?;
    aligned(&key, stored_alignment(ty).as_ref())
}

fn native_index(
    plan: &Plan,
    slot: u32,
    keys: &[PathPart],
    push_path: bool,
    env: &Environment,
) -> Result<(Op<ResultModeVerify, Db>, Vec<AlignedValue>)> {
    let types = map_path_key_types(plan, slot, keys.len())?;
    let mut values = Vec::with_capacity(keys.len());
    for (part, ty) in keys.iter().zip(types) {
        ensure!(
            part.alignment == stored_alignment(&ty).as_ref(),
            "map path key alignment mismatch"
        );
        values.push(aligned_ledger_key(&part.expression, &ty, env)?);
    }
    Ok((
        path_index(&state_path(plan, slot, &values)?, push_path)?,
        values,
    ))
}

/// The keys from the root Array to a declared field, then its map keys.
fn state_path(plan: &Plan, slot: u32, keys: &[AlignedValue]) -> Result<Vec<AlignedValue>> {
    let mut path = root_keys(plan.state.len(), slot as usize)?;
    path.extend_from_slice(keys);
    Ok(path)
}

fn index_keys(path: &[AlignedValue]) -> Result<Vec<Key>> {
    path.iter()
        .map(|key| {
            key.clone()
                .try_into()
                .map(Key::Value)
                .map_err(|_| anyhow!("invalid native index key"))
        })
        .collect()
}

fn path_index(path: &[AlignedValue], push_path: bool) -> Result<Op<ResultModeVerify, Db>> {
    ensure!(
        path.len() <= 16,
        "state path exceeds the native index limit"
    );
    Ok(Op::Idx {
        cached: false,
        push_path,
        path: index_keys(path)?.into_iter().collect(),
    })
}

/// Open the parents of a path and push its last key.
fn push_last_key(program: &mut Vec<Op<ResultModeVerify, Db>>, path: &[AlignedValue]) -> Result<()> {
    let (last, parents) = path
        .split_last()
        .ok_or_else(|| anyhow!("empty state path"))?;
    if !parents.is_empty() {
        program.push(path_index(parents, true)?);
    }
    program.push(push_native_state(
        StateValue::Cell(Sp::new(last.clone())),
        false,
    )?);
    Ok(())
}

fn advance_native_state_prefix(
    context: &mut QueryContext<Db>,
    program: &[Op<ResultModeVerify, Db>],
    materialized: &mut usize,
    boundary: usize,
    cost: &onchain_runtime::cost_model::CostModel,
) -> Result<()> {
    ensure!(
        *materialized <= boundary && boundary <= program.len(),
        "invalid native state prefix boundary"
    );
    if *materialized == boundary {
        return Ok(());
    }
    *context = context
        .query(&program[*materialized..boundary], None, cost)
        .map_err(|_| anyhow!("native state prefix rejected"))?
        .context;
    *materialized = boundary;
    Ok(())
}

/// Gather the native VM's actual Bool result for a Member opcode. The gather
/// query replays only the current ordered prefix against the state after prior
/// writes, then appends a read to expose Member's result.
fn native_member_result(
    context: &QueryContext<Db>,
    program: &[Op<ResultModeVerify, Db>],
    cost: &onchain_runtime::cost_model::CostModel,
) -> Result<bool> {
    ensure!(
        matches!(program.last(), Some(Op::Member)),
        "membership read lacks a native Member opcode"
    );
    let mut gather_program: Vec<Op<ResultModeGather, Db>> = program
        .iter()
        .cloned()
        .map(|operation| operation.translate::<ResultModeGather, _>(|_| ()))
        .collect();
    gather_program.push(Op::Popeq {
        cached: false,
        result: (),
    });
    let result = context
        .query(&gather_program, None, cost)
        .map_err(|_| anyhow!("native map membership query rejected"))?
        .events
        .into_iter()
        .rev()
        .find_map(|event| match event {
            GatherEvent::Read(value) => Some(value),
            GatherEvent::Log(_) => None,
        })
        .ok_or_else(|| anyhow!("native map membership query returned no Bool"))?;
    let absent = aligned(&Value::Bool(false), "bit")?;
    let present = aligned(&Value::Bool(true), "bit")?;
    if result == absent {
        Ok(false)
    } else if result == present {
        Ok(true)
    } else {
        bail!("native Member returned a noncanonical Bool")
    }
}

fn aligned_call_returns(values: &[(String, Value)]) -> Result<AlignedValue> {
    aligned_call_values(values.iter().map(|(_, value)| value))
}

fn aligned_call_values<'a>(values: impl Iterator<Item = &'a Value>) -> Result<AlignedValue> {
    let mut fields = Vec::new();
    for value in values {
        value.validate()?;
        match value {
            Value::Bytes(_) => aligned_bytes(value)?.value_only_field_repr(&mut fields),
            Value::OpaqueBytes(_) | Value::BinaryKey(_) => {
                aligned_opaque_bytes(value)?.value_only_field_repr(&mut fields)
            }
            Value::OpaqueString(_) => {
                aligned_opaque_string(value)?.value_only_field_repr(&mut fields)
            }
            Value::JubjubScalar(value) => fields.push(jubjub::scalar_native(*value)?),
            Value::JubjubPoint(value) => fields.extend(jubjub::coordinates(*value)?),
            Value::Foreign(value) => fields.extend(value.encode()?),
            _ => fields.push(value.field_encoding()?),
        }
    }
    ensure!(fields.len() <= 256, "too many native call payload fields");
    Ok(aligned_fields(&fields))
}

fn reconstruct_return_views(
    views: &[ReturnView],
    return_values: &[(String, Value)],
) -> Result<Vec<(String, Json)>> {
    let values: BTreeMap<_, _> = return_values
        .iter()
        .map(|(name, value)| (name.as_str(), value))
        .collect();
    views
        .iter()
        .map(|view| {
            let schema_bytes = serde_json::to_vec(&view.schema)?;
            let schema = Schema::from_json(&schema_bytes)?;
            let leaf_types = schema.leaf_types()?;
            let byte_ranges = schema.byte_leaf_ranges()?;
            let packed = view
                .packed_bytes_fields
                .iter()
                .map(|field| (field.leaf_offset, field))
                .collect::<BTreeMap<_, _>>();
            let mut physical_index = 0usize;
            let mut logical_index = 0usize;
            let mut leaves = Vec::with_capacity(leaf_types.len());
            while logical_index < leaf_types.len() {
                if let Some(packed) = packed.get(&logical_index) {
                    ensure!(
                        byte_ranges.contains(&(packed.leaf_offset, packed.byte_length)),
                        "packed return range does not select a checked Bytes field"
                    );
                    ensure!(
                        view.fields
                            .get(physical_index..physical_index + packed.fields.len())
                            == Some(packed.fields.as_slice()),
                        "packed return fields do not follow logical schema order"
                    );
                    let mut high_first_chunks = Vec::with_capacity(packed.fields.len());
                    for (field_name, width) in packed.fields.iter().zip(&packed.chunk_widths) {
                        let value = match values.get(field_name.as_str()).copied() {
                            Some(Value::Native(value)) => {
                                BigUint::parse_bytes(field_decimal(*value).as_bytes(), 10)
                                    .ok_or_else(|| anyhow!("invalid packed Native return"))?
                            }
                            Some(_) => bail!("packed composite return field is not Native"),
                            None => bail!("packed composite return field is missing"),
                        };
                        let exclusive = BigUint::from(1u8) << (width * 8);
                        ensure!(
                            value < exclusive,
                            "packed byte return chunk exceeds its declared width"
                        );
                        let mut bytes = value.to_bytes_le();
                        ensure!(
                            bytes.len() <= *width,
                            "packed byte return chunk is too wide"
                        );
                        bytes.resize(*width, 0);
                        high_first_chunks.push(bytes);
                    }
                    for byte in high_first_chunks.into_iter().rev().flatten() {
                        leaves.push(Json::String(byte.to_string()));
                    }
                    physical_index += packed.fields.len();
                    logical_index += packed.byte_length;
                } else {
                    let field_name = view
                        .fields
                        .get(physical_index)
                        .ok_or_else(|| anyhow!("composite return field is missing"))?;
                    let leaf = match (
                        leaf_types[logical_index].as_str(),
                        values.get(field_name.as_str()).copied(),
                    ) {
                        (
                            "OpaqueBytes",
                            Some(value @ (Value::OpaqueBytes(_) | Value::BinaryKey(_))),
                        )
                        | ("OpaqueString", Some(value @ Value::OpaqueString(_))) => {
                            value.public_json()
                        }
                        ("OpaqueBytes" | "OpaqueString", Some(_)) => {
                            bail!("opaque return type differs from its qualified schema")
                        }
                        (_, Some(Value::Native(value))) => Json::String(field_decimal(*value)),
                        (_, Some(_)) => bail!("composite return field is not Native"),
                        (_, None) => bail!("composite return field is missing"),
                    };
                    leaves.push(leaf);
                    physical_index += 1;
                    logical_index += 1;
                }
            }
            ensure!(
                physical_index == view.fields.len(),
                "composite return fields were not consumed"
            );
            ensure!(
                leaves.len() == leaf_types.len(),
                "composite return expansion count mismatch"
            );
            let encoded = schema.from_typed_return_leaves_json(&leaves)?;
            Ok((view.name.clone(), serde_json::from_slice(&encoded)?))
        })
        .collect()
}

#[cfg(test)]
mod stored_number_width_tests {
    use super::*;
    use crate::refusal::{refused, refused_in};
    use serialize::{Deserializable, Serializable};

    fn number(value: u32) -> Value {
        Value::Native(Fr::from(u64::from(value)))
    }

    fn one_byte(value: &[u8]) -> (FabValue, Alignment) {
        (
            FabValue(vec![ValueAtom(value.to_vec())]),
            Alignment::singleton(AlignmentAtom::Bytes { length: 1 }),
        )
    }

    fn ledger_decodes(value: &FabValue, alignment: &Alignment) -> bool {
        let mut bytes = Vec::new();
        Serializable::serialize(value, &mut bytes).unwrap();
        Serializable::serialize(alignment, &mut bytes).unwrap();
        <AlignedValue as Deserializable>::deserialize(&mut &bytes[..], 0).is_ok()
    }

    /// The Lean model's `Cell.Fits`, the runtime and the ledger refuse the same one-byte cell.
    #[test]
    fn one_byte_cell_holds_255_and_refuses_256() {
        let (value, alignment) = one_byte(&[255]);
        let expected = AlignedValue::new(value.clone(), alignment.clone()).unwrap();
        assert_eq!(aligned(&number(255), "bytes:1").unwrap(), expected);
        assert!(ledger_decodes(&value, &alignment));

        let (value, alignment) = one_byte(&[0, 1]);
        refused(
            aligned(&number(256), "bytes:1"),
            "value does not fit its byte width",
        );
        assert!(AlignedValue::new(value.clone(), alignment.clone()).is_none());
        assert!(!ledger_decodes(&value, &alignment));
    }

    const UINT64: &str = "UIntRange<18446744073709551616>";
    const UINT128: &str = "UIntRange<340282366920938463463374607431768211456>";

    /// No rule for a coin is needed: the widths of its field types give the ledger's coin bytes.
    #[test]
    fn coin_record_has_the_bytes_of_the_ledger_coin() {
        let schema = checked_typed_record_schema(&serde_json::json!({
            "id": "Example.Coin",
            "fields": [
                {"name": "nonce", "type": "Bytes<32>"},
                {"name": "color", "type": "Bytes<32>"},
                {"name": "value", "type": UINT128},
            ]
        }))
        .unwrap();
        let mut nonce = [7; 32];
        nonce[31] = 0;
        let coin = ShieldedCoinInfo {
            nonce: Nonce(HashOutput(nonce)),
            type_: ShieldedTokenType(HashOutput([9; 32])),
            value: 1 << 72,
        };
        let expected = AlignedValue::from(coin);
        let values = [
            Value::Bytes(nonce.to_vec()),
            Value::Bytes(vec![9; 32]),
            Value::UInt {
                number: (1u128 << 72).into(),
                maximum: u128::MAX.into(),
            },
        ];
        assert_eq!(aligned_record_value(&schema, &values).unwrap(), expected);
        assert_eq!(decode_record_value(&schema, &expected).unwrap(), values);

        let mut trailing_zero = expected.clone();
        trailing_zero.value.0[0].0.push(0);
        refused(
            decode_record_value(&schema, &trailing_zero),
            "record cell encoding mismatch",
        );
        let mut narrower = expected;
        narrower.alignment = AlignedValue::concat(
            [
                AlignedValue::from([0u8; 32]),
                AlignedValue::from([0u8; 32]),
                AlignedValue::from(0u64),
            ]
            .iter(),
        )
        .alignment;
        refused(
            decode_record_value(&schema, &narrower),
            "record cell alignment mismatch",
        );
    }

    #[test]
    fn root_cell_write_must_use_the_declared_width() {
        let plan = |alignment: &str| -> Plan {
            serde_json::from_value(serde_json::json!({
                "schemaVersion": 2,
                "entrypoint": "set",
                "circuit": {"name": "set", "sharedBindings": [], "inputs": [], "outputs": [], "constraints": []},
                "reads": [], "state": [{"name": "total", "kind": {"cell": UINT64}}],
                "operations": [
                    {"op": "push", "storage": false, "alignment": "bytes:1",
                     "expression": {"tag": "constant", "value": "0"}},
                    {"op": "push", "storage": true, "alignment": alignment,
                     "expression": {"tag": "constant", "value": "5"}},
                    {"op": "insert", "n": 1}
                ]
            }))
            .unwrap()
        };
        assert!(validate_root_cell_write(&plan("bytes:8"), 1, None, "bytes:8").is_ok());
        for wrong in ["field", "bytes:1", "bytes:16"] {
            refused_in(
                wrong,
                validate_root_cell_write(&plan(wrong), 1, None, wrong),
                "Cell write alignment differs from the declared type",
            );
        }
    }

    #[test]
    fn numbers_have_no_zero_width_alignment() {
        refused(
            aligned(&number(0), "bytes:0"),
            "value does not fit its byte width",
        );
        refused(
            aligned_number(&number(0), 0),
            "value does not fit its byte width",
        );
    }
}

#[cfg(test)]
mod packed_return_view_tests {
    use super::*;
    use crate::refusal::refused;
    use serde_json::json;

    fn schema() -> Json {
        json!({
            "typeFingerprint": "NoctiumCompositeTypeV1;r42:Noctium.Midnight.ShieldedBurnAddressResultNoctiumCompositeLayoutV1;3;R32:Noctium.Midnight.ContractAddress1;f5:bytesb32;R42:Noctium.Midnight.ShieldedBurnAddressResult3;f7:is_leftsBf4:leftr35:Noctium.Midnight.ZswapCoinPublicKeyf5:rightr32:Noctium.Midnight.ContractAddressR35:Noctium.Midnight.ZswapCoinPublicKey1;f5:bytesb32;0;",
            "schemaVersion": 1,
            "layout": {"kind":"struct", "id":"Noctium.Midnight.ShieldedBurnAddressResult", "fields":[
                {"name":"is_left", "layout":{"kind":"scalar", "leaf":{"kind":"bool"}}},
                {"name":"left", "layout":{"kind":"struct", "id":"Noctium.Midnight.ZswapCoinPublicKey", "fields":[
                    {"name":"bytes", "layout":{"kind":"bytes", "length":32}}]}},
                {"name":"right", "layout":{"kind":"struct", "id":"Noctium.Midnight.ContractAddress", "fields":[
                    {"name":"bytes", "layout":{"kind":"bytes", "length":32}}]}}
            ]},
            "counts":{"leaves":65, "expandedNodes":70, "layoutNodes":6}
        })
    }

    fn return_view() -> ReturnView {
        serde_json::from_value(json!({
            "name":"result", "schema":schema(),
            "fields":["result_0", "result_1", "result_2", "result_3", "result_4"],
            "packedBytesFields":[
                {"leafOffset":1, "byteLength":32, "fields":["result_1", "result_2"], "chunkWidths":[1,31]},
                {"leafOffset":33, "byteLength":32, "fields":["result_3", "result_4"], "chunkWidths":[1,31]}
            ]
        }))
        .unwrap()
    }

    fn optional_opaque_schema(ty: &str, encoding: &str) -> Json {
        json!({
            "typeFingerprint": format!(
                "NoctiumCompositeTypeV1;t2;[sBs{encoding}]NoctiumCompositeLayoutV1;0;0;"
            ),
            "schemaVersion": 1,
            "layout": {
                "kind":"tuple",
                "items":[
                    {"kind":"scalar", "leaf":{"kind":"bool"}},
                    {"kind":"opaque", "type":ty}
                ]
            },
            "counts":{"leaves":2,"expandedNodes":3,"layoutNodes":3}
        })
    }

    fn optional_opaque_view(ty: &str, encoding: &str) -> ReturnView {
        serde_json::from_value(json!({
            "name":"result",
            "schema":optional_opaque_schema(ty, encoding),
            "fields":["result_is_some", "result_value"]
        }))
        .unwrap()
    }

    fn pack(bytes: &[u8]) -> BigUint {
        bytes
            .iter()
            .enumerate()
            .fold(BigUint::from(0u8), |value, (index, byte)| {
                value + (BigUint::from(*byte) << (index * 8))
            })
    }

    fn native(value: BigUint) -> Value {
        Value::Native(canonical_field(&value.to_str_radix(10)).unwrap())
    }

    #[test]
    fn packed_returns_expand_across_the_31_32_byte_boundary() {
        let view = return_view();
        let names = (0..5)
            .map(|index| format!("result_{index}"))
            .collect::<Vec<_>>();
        let returns = names
            .iter()
            .map(|name| (name.as_str(), "Native", "public"))
            .collect::<Vec<_>>();
        validate_return_views_specs(std::slice::from_ref(&view), returns).unwrap();

        let left = (0..32)
            .map(|index| (index as u8).wrapping_mul(7))
            .collect::<Vec<_>>();
        let right = (0..32)
            .map(|index| (index as u8).wrapping_mul(11))
            .collect::<Vec<_>>();
        let values = vec![
            (
                "result_0".into(),
                Value::Native(canonical_field("1").unwrap()),
            ),
            ("result_1".into(), native(BigUint::from(left[31]))),
            ("result_2".into(), native(pack(&left[..31]))),
            ("result_3".into(), native(BigUint::from(right[31]))),
            ("result_4".into(), native(pack(&right[..31]))),
        ];
        let reconstructed = reconstruct_return_views(&[view], &values).unwrap();
        let expected_bytes = |bytes: &[u8]| json!({"kind":"bytes", "values":bytes.iter().copied().map(u64::from).collect::<Vec<_>>()});
        assert_eq!(
            reconstructed[0].1["fields"][0]["value"],
            json!({"kind":"bool", "value":true})
        );
        assert_eq!(
            reconstructed[0].1["fields"][1]["value"]["fields"][0]["value"],
            expected_bytes(&left)
        );
        assert_eq!(
            reconstructed[0].1["fields"][2]["value"]["fields"][0]["value"],
            expected_bytes(&right)
        );

        let mut too_wide = values;
        too_wide[1].1 = native(BigUint::from(256u16));
        assert!(
            reconstruct_return_views(&[return_view()], &too_wide)
                .unwrap_err()
                .to_string()
                .contains("declared width")
        );
    }

    #[test]
    fn packed_return_validation_rejects_non_byte_schema_ranges() {
        let mut view = return_view();
        view.packed_bytes_fields[0].leaf_offset = 0;
        let names = (0..5)
            .map(|index| format!("result_{index}"))
            .collect::<Vec<_>>();
        let returns = names
            .iter()
            .map(|name| (name.as_str(), "Native", "public"))
            .collect::<Vec<_>>();
        refused(
            validate_return_views_specs(&[view], returns),
            "packed byte return range does not select byte leaves",
        );
    }

    #[test]
    fn packed_return_validation_rejects_zero_length_ranges() {
        let mut view = return_view();
        view.packed_bytes_fields[0].byte_length = 0;
        let names = (0..5)
            .map(|index| format!("result_{index}"))
            .collect::<Vec<_>>();
        let returns = names
            .iter()
            .map(|name| (name.as_str(), "Native", "public"))
            .collect::<Vec<_>>();
        refused(
            validate_return_views_specs(&[view], returns),
            "packed byte return range is outside its schema",
        );
    }

    #[test]
    fn packed_return_validation_rejects_out_of_schema_ranges_before_width_allocation() {
        let mut view = return_view();
        view.packed_bytes_fields[0].leaf_offset = usize::MAX;
        let names = (0..5)
            .map(|index| format!("result_{index}"))
            .collect::<Vec<_>>();
        let returns = names
            .iter()
            .map(|name| (name.as_str(), "Native", "public"))
            .collect::<Vec<_>>();
        refused(
            validate_return_views_specs(&[view], returns),
            "packed byte return range is outside its schema",
        );

        let mut view = return_view();
        view.packed_bytes_fields[0].byte_length = usize::MAX;
        let names = (0..5)
            .map(|index| format!("result_{index}"))
            .collect::<Vec<_>>();
        let returns = names
            .iter()
            .map(|name| (name.as_str(), "Native", "public"))
            .collect::<Vec<_>>();
        refused(
            validate_return_views_specs(&[view], returns),
            "packed byte return range is outside its schema",
        );
    }

    #[test]
    fn packed_return_validation_rejects_adjacent_native_vector_leaves() {
        let mut view = return_view();
        view.schema["layout"]["fields"][1]["layout"]["fields"][0]["layout"] = json!({
            "kind":"vector",
            "length":32,
            "element":{"kind":"scalar", "leaf":{"kind":"native"}}
        });
        view.schema["counts"]["layoutNodes"] = json!(7);
        // The fingerprint describes the new layout. Only the declaration of the first field differs.
        let key = "R35:Noctium.Midnight.ZswapCoinPublicKey1;f5:bytes";
        let fingerprint = view.schema["typeFingerprint"].as_str().unwrap();
        let fingerprint = fingerprint.replace(&format!("{key}b32;"), &format!("{key}v32;sN"));
        view.schema["typeFingerprint"] = json!(fingerprint);
        let names = (0..5)
            .map(|index| format!("result_{index}"))
            .collect::<Vec<_>>();
        let returns = names
            .iter()
            .map(|name| (name.as_str(), "Native", "public"))
            .collect::<Vec<_>>();
        refused(
            validate_return_views_specs(&[view], returns),
            "packed byte return range does not select byte leaves",
        );
    }

    #[test]
    fn optional_opaque_return_views_preserve_raw_typed_payloads_and_compress_binding() {
        for (ty, encoding, payload, expected_json, value) in [
            (
                "OpaqueBytes",
                "O",
                json!({"kind":"opaqueBytes", "values":[0, 255, 1]}),
                json!({"kind":"opaqueBytes", "values":[0, 255, 1]}),
                Value::OpaqueBytes(vec![0, 255, 1]),
            ),
            (
                "OpaqueString",
                "S",
                json!({"kind":"opaqueString", "value":"A\0B"}),
                json!({"kind":"opaqueString", "value":"A\0B"}),
                Value::OpaqueString("A\0B".into()),
            ),
        ] {
            let view = optional_opaque_view(ty, encoding);
            let schema = Schema::from_json(&serde_json::to_vec(&view.schema).unwrap()).unwrap();
            assert_eq!(schema.leaf_types().unwrap(), ["Bool", ty]);
            let source_value = schema
                .from_leaf_json(&[json!(false), payload.clone()])
                .unwrap();
            assert_eq!(
                schema.flatten_leaves_json(&source_value).unwrap(),
                [json!(false), payload.clone()]
            );
            schema.validate_value_json(&source_value).unwrap();
            let logical_value: Json = serde_json::from_slice(&source_value).unwrap();
            let mut registry = crate::witness::Registry::default();
            registry
                .register_json("Aggregate:t0", &serde_json::to_vec(&view.schema).unwrap())
                .unwrap();
            registry.validate("Aggregate:t0", &logical_value).unwrap();
            assert_eq!(
                registry
                    .flatten_leaves("Aggregate:t0", &logical_value)
                    .unwrap(),
                [json!(false), payload.clone()]
            );
            assert_eq!(
                registry
                    .from_source_leaves("Aggregate:t0", &[json!(false), payload.clone()])
                    .unwrap(),
                logical_value
            );
            validate_return_views_specs(
                std::slice::from_ref(&view),
                [
                    ("result_is_some", "Native", "public"),
                    ("result_value", ty, "public"),
                ],
            )
            .unwrap();

            for tag in ["0", "1"] {
                let values = vec![
                    (
                        "result_is_some".into(),
                        Value::Native(canonical_field(tag).unwrap()),
                    ),
                    ("result_value".into(), value.clone()),
                ];
                let reconstructed = reconstruct_return_views(&[view.clone()], &values).unwrap();
                assert_eq!(
                    reconstructed[0].1,
                    json!({"kind":"tuple", "items":[
                        {"kind":"bool", "value":tag == "1"}, expected_json.clone()
                    ]})
                );

                let call_output = aligned_call_returns(&values).unwrap();
                let compressed = match &value {
                    Value::OpaqueBytes(_) | Value::BinaryKey(_) => {
                        aligned_opaque_bytes(&value).unwrap()
                    }
                    Value::OpaqueString(_) => aligned_opaque_string(&value).unwrap(),
                    _ => unreachable!(),
                };
                let mut actual_fields = Vec::new();
                call_output.value_only_field_repr(&mut actual_fields);
                let mut expected_fields = Vec::new();
                compressed.value_only_field_repr(&mut expected_fields);
                assert_eq!(&actual_fields[1..], expected_fields);
                assert_eq!(actual_fields.len(), 2);
            }

            refused(
                schema.from_native_leaves_json(&[json!("0"), json!("0")]),
                "opaque aggregate values require typed leaf transport",
            );
            refused(
                schema.encode_json_value(
                    br#"{"kind":"tuple","items":[
                        {"kind":"bool","value":false},{"kind":"opaqueBytes","values":[1]}
                    ]}"#,
                ),
                "opaque aggregate values require typed leaf transport",
            );
            refused(
                schema.decode_wire(&[]),
                "opaque aggregate values require typed leaf transport",
            );
        }
    }

    #[test]
    fn optional_opaque_return_views_reject_wrong_schema_carriers_and_payloads() {
        let view = optional_opaque_view("OpaqueBytes", "O");
        let mut invalid_schema = optional_opaque_schema("OpaqueBytes", "O");
        invalid_schema["layout"]["items"][1]["type"] = json!("OpaqueSecret");
        refused(
            Schema::from_json(&serde_json::to_vec(&invalid_schema).unwrap()),
            "unsupported scalar type",
        );

        refused(
            validate_return_views_specs(
                std::slice::from_ref(&view),
                [
                    ("result_is_some", "Native", "public"),
                    ("result_value", "OpaqueString", "public"),
                ],
            ),
            "composite return field type differs from its qualified schema",
        );

        let values = vec![
            (
                "result_is_some".into(),
                Value::Native(canonical_field("0").unwrap()),
            ),
            ("result_value".into(), Value::OpaqueString("wrong".into())),
        ];
        refused(
            reconstruct_return_views(&[view], &values),
            "opaque return type differs from its qualified schema",
        );

        let schema = Schema::from_json(
            &serde_json::to_vec(&optional_opaque_schema("OpaqueBytes", "O")).unwrap(),
        )
        .unwrap();
        let trailing_zero = json!({"kind":"tuple", "items":[
            {"kind":"bool", "value":false},
            {"kind":"opaqueBytes", "values":[7, 0]}
        ]});
        let trailing_zero = serde_json::to_vec(&trailing_zero).unwrap();
        schema.validate_value_json(&trailing_zero).unwrap();
        assert_eq!(
            schema.flatten_leaves_json(&trailing_zero).unwrap(),
            [json!(false), json!({"kind":"opaqueBytes", "values":[7, 0]})]
        );
        let malformed = json!({"kind":"tuple", "items":[
            {"kind":"bool", "value":false},
            {"kind":"opaqueBytes", "values":[7, 256]}
        ]});
        refused(
            schema.validate_value_json(&serde_json::to_vec(&malformed).unwrap()),
            "expected canonical opaque byte integer",
        );
    }
}

mod root_layout;
mod shielded;
pub use shielded::{CallCoins, CoinOffers, ShieldedAction, WalletCoins, shielded_offers};

pub struct Execution {
    failed_assertion: Option<String>,
    shielded_actions: Vec<ShieldedAction>,
    pub program: Program,
    /// Exact source schedule returned by the checked native Impact groups.
    pub activity_schedule: Vec<Option<usize>>,
    pub after: QueryContext<Db>,
    /// Public logs produced during local simulation, in execution order.
    pub logs: Vec<VersionedLogItem<Db>>,
    pub guaranteed: Option<Transcript<Db>>,
    pub fallible: Option<Transcript<Db>>,
    pub preimage: ProofPreimage,
    call_input: AlignedValue,
    call_input_header: Vec<(String, Json)>,
    return_values: Vec<(String, Value)>,
    logical_return_views: Vec<(String, Json)>,
    grouped_return_fields: BTreeSet<String>,
}
impl Execution {
    /// Coins that the call spends and creates, in execution order.
    /// Check the execution before using them. Claims alone do not imply settlement.
    pub fn shielded_actions(&self) -> &[ShieldedAction] {
        &self.shielded_actions
    }

    /// The coins of the call and the part of the call that claims each, for `shielded_offers`.
    pub fn coins(&self) -> CallCoins<'_> {
        CallCoins {
            address: self.after.address,
            actions: &self.shielded_actions,
            guaranteed: self.guaranteed.as_ref().map(|part| &part.effects),
            fallible: self.fallible.as_ref().map(|part| &part.effects),
        }
    }

    /// Typed source-declared results. Call `check` before treating them as checked.
    pub fn returns(&self) -> &[(String, Value)] {
        &self.return_values
    }
    pub fn returns_json(&self) -> BTreeMap<String, Json> {
        let mut values: BTreeMap<_, _> = self
            .return_values
            .iter()
            .filter(|(name, _)| !self.grouped_return_fields.contains(name))
            .map(|(name, value)| (name.clone(), value.public_json()))
            .collect();
        values.extend(self.logical_return_views.iter().cloned());
        values
    }
    pub(crate) fn call_output(&self) -> Result<AlignedValue> {
        aligned_call_returns(&self.return_values)
    }
    pub(crate) fn call_input(&self) -> Result<AlignedValue> {
        Ok(self.call_input.clone())
    }
}

#[derive(Clone, Debug)]
pub struct PreparationRead {
    pub name: String,
    pub active: bool,
    /// Only bindings declared by this read and currently produced by native preparation.
    pub values: BTreeMap<String, Value>,
}

#[derive(Clone, Debug)]
pub enum PreparationStep {
    PendingInputs(Vec<Input>),
    Operation {
        index: usize,
        read: Option<PreparationRead>,
    },
    Complete,
}

/// Incremental owner of the same native preparation state used by `prepare`.
///
/// A cursor freezes its plan, parameters, address, and starting state. Missing private inputs
/// pause the next operation before its native state preparation starts.
pub struct PreparationCursor {
    shielded_actions: Vec<ShieldedAction>,
    plan: Plan,
    env: Environment,
    supplied_inputs: BTreeSet<String>,
    deferred_outputs: BTreeMap<String, Vec<Input>>,
    context: QueryContext<Db>,
    has_block_time: bool,
    params: LedgerParameters,
    user_offer: Option<transaction_shape::UserOffer>,
    prefix_context: QueryContext<Db>,
    materialized_prefix: usize,
    mutation_boundary: usize,
    program: Program,
    read_index: usize,
    previous_index: Option<(u32, Vec<AlignedValue>)>,
    member_result_pending: bool,
    has_written: bool,
    activity_schedule: Vec<Option<usize>>,
    next_operation: usize,
    poisoned: bool,
    completed: bool,
}

fn refresh_circuit_outputs(
    plan: &Plan,
    env: &mut Environment,
) -> Result<BTreeMap<String, Vec<Input>>> {
    validate_shared_binding_environment(plan, env)?;
    let mut deferred = BTreeMap::new();
    let remaining: Vec<_> = plan
        .circuit
        .outputs
        .iter()
        .filter(|output| !env.contains_key(&output.name))
        .collect();
    let shared_bindings = if remaining.is_empty() || plan.circuit.shared_bindings.is_empty() {
        Vec::new()
    } else {
        match evaluate_shared_bindings(plan, env) {
            Ok(values) => values,
            Err(error) => {
                let Some(missing) = unbound_reference(&error) else {
                    return Err(error);
                };
                let Some(input) = plan
                    .circuit
                    .inputs
                    .iter()
                    .find(|input| input.name == missing)
                else {
                    return Err(error);
                };
                ensure!(
                    input.visibility == "private" && !env.contains_key(missing),
                    "{}",
                    error
                );
                return Ok(remaining
                    .into_iter()
                    .map(|output| (output.name.clone(), vec![input.clone()]))
                    .collect());
            }
        }
    };
    let mut local = if shared_bindings.is_empty() {
        None
    } else {
        Some(circuit_output_environment(env, &shared_bindings)?)
    };
    for output in &plan.circuit.outputs {
        if env.contains_key(&output.name) {
            continue;
        }
        match evaluate(&output.expression, local.as_ref().unwrap_or(env)) {
            Ok(value) => {
                ensure!(
                    value.scalar_type() == ScalarType::parse(&output.ty)?,
                    "output type mismatch"
                );
                env.insert(output.name.clone(), value.clone());
                if let Some(local) = &mut local {
                    local.insert(output.name.clone(), value);
                }
            }
            Err(error) => {
                let Some(missing) = unbound_reference(&error) else {
                    return Err(error);
                };
                if let Some(input) = plan
                    .circuit
                    .inputs
                    .iter()
                    .find(|input| input.name == missing)
                {
                    ensure!(
                        input.visibility == "private" && !env.contains_key(missing),
                        "{}",
                        error
                    );
                    deferred.insert(output.name.clone(), vec![input.clone()]);
                } else if let Some(dependencies) = deferred.get(missing) {
                    deferred.insert(output.name.clone(), dependencies.clone());
                } else {
                    return Err(error);
                }
            }
        }
    }
    Ok(deferred)
}

fn validate_shared_binding_environment(plan: &Plan, env: &Environment) -> Result<()> {
    ensure!(
        plan.circuit
            .shared_bindings
            .iter()
            .all(|(name, _)| !env.contains_key(name)),
        "shared binding shadows an existing environment name"
    );
    Ok(())
}

fn circuit_output_environment(
    env: &Environment,
    shared_bindings: &[(String, Value)],
) -> Result<Environment> {
    let mut local = env.clone();
    for (name, value) in shared_bindings {
        ensure!(
            !local.contains_key(name),
            "shared binding shadows an existing environment name"
        );
        local.insert(name.clone(), value.clone());
    }
    Ok(local)
}

fn evaluate_shared_bindings(plan: &Plan, env: &Environment) -> Result<Vec<(String, Value)>> {
    let input_names: BTreeSet<_> = plan
        .circuit
        .inputs
        .iter()
        .map(|input| input.name.as_str())
        .collect();
    let output_names: BTreeSet<_> = plan
        .circuit
        .outputs
        .iter()
        .map(|output| output.name.as_str())
        .collect();
    let shared_names: BTreeSet<_> = plan
        .circuit
        .shared_bindings
        .iter()
        .map(|(name, _)| name.as_str())
        .collect();
    let mut local: Environment = env
        .iter()
        .filter(|(name, _)| input_names.contains(name.as_str()))
        .map(|(name, value)| (name.clone(), value.clone()))
        .collect();
    let mut values = Vec::with_capacity(plan.circuit.shared_bindings.len());

    for (name, expression) in &plan.circuit.shared_bindings {
        let value = match evaluate(expression, &local) {
            Ok(value) => value,
            Err(error)
                if unbound_reference(&error)
                    .is_some_and(|missing| shared_names.contains(missing)) =>
            {
                bail!("shared binding has an unsupported forward dependency")
            }
            Err(error)
                if unbound_reference(&error)
                    .is_some_and(|missing| output_names.contains(missing)) =>
            {
                bail!("shared binding depends on a circuit output")
            }
            Err(error) => return Err(error),
        };
        local.insert(name.clone(), value.clone());
        values.push((name.clone(), value));
    }
    Ok(values)
}

fn required_missing_input(
    error: anyhow::Error,
    plan: &Plan,
    env: &Environment,
    deferred_outputs: &BTreeMap<String, Vec<Input>>,
) -> Result<Input> {
    let Some(name) = unbound_reference(&error) else {
        return Err(error);
    };
    if let Some(input) = plan.circuit.inputs.iter().find(|input| input.name == name) {
        ensure!(
            input.visibility == "private" && !env.contains_key(name),
            "{}",
            error
        );
        return Ok(input.clone());
    }
    if let Some(dependencies) = deferred_outputs.get(name) {
        return dependencies
            .first()
            .cloned()
            .ok_or_else(|| anyhow!("deferred output has no missing private input"));
    }
    Err(error)
}

fn probe_expression(
    expression: &Expr,
    plan: &Plan,
    env: &Environment,
    deferred_outputs: &BTreeMap<String, Vec<Input>>,
) -> Result<Option<Input>> {
    match evaluate(expression, env) {
        Ok(_) => Ok(None),
        Err(error) => required_missing_input(error, plan, env, deferred_outputs).map(Some),
    }
}

fn probe_expressions<'a>(
    expressions: impl IntoIterator<Item = &'a Expr>,
    plan: &Plan,
    env: &Environment,
    deferred_outputs: &BTreeMap<String, Vec<Input>>,
) -> Result<Option<Input>> {
    for expression in expressions {
        if let Some(input) = probe_expression(expression, plan, env, deferred_outputs)? {
            return Ok(Some(input));
        }
    }
    Ok(None)
}

fn probe_paths<'a>(
    keys: impl IntoIterator<Item = &'a PathPart>,
    plan: &Plan,
    env: &Environment,
    deferred_outputs: &BTreeMap<String, Vec<Input>>,
) -> Result<Option<Input>> {
    probe_expressions(
        keys.into_iter().map(|part| &part.expression),
        plan,
        env,
        deferred_outputs,
    )
}

fn probe_instruction(
    instruction: &Instruction,
    plan: &Plan,
    env: &Environment,
    deferred_outputs: &BTreeMap<String, Vec<Input>>,
    previous_index: Option<&(u32, Vec<AlignedValue>)>,
) -> Result<Option<Input>> {
    match instruction {
        Instruction::Guarded { .. } => bail!("nested guarded native operation is unsupported"),
        Instruction::Index { key, .. } => key
            .as_ref()
            .map(|key| probe_expression(&key.expression, plan, env, deferred_outputs))
            .transpose()
            .map(Option::flatten),
        Instruction::IndexPath { keys, .. }
        | Instruction::ListPopFront { keys, .. }
        | Instruction::MapRemove { keys, .. }
        | Instruction::ListReset { keys, .. } => probe_paths(keys, plan, env, deferred_outputs),
        Instruction::ListLength { keys, .. } | Instruction::ListHead { keys, .. } => {
            probe_paths(keys, plan, env, deferred_outputs)
        }
        Instruction::MapSize { keys, .. } | Instruction::MapIsEmpty { keys, .. } => {
            probe_paths(keys, plan, env, deferred_outputs)
        }
        Instruction::MerkleTreeIsFull { keys, .. }
        | Instruction::MerkleTreeReset { keys, .. }
        | Instruction::MerkleTreeResetHistory { keys, .. } => {
            probe_paths(keys, plan, env, deferred_outputs)
        }
        Instruction::MerkleTreeInsertHash { keys, hash, .. }
        | Instruction::MerkleTreeCheckRoot {
            keys,
            expected: hash,
            ..
        } => probe_expressions(
            keys.iter().map(|part| &part.expression).chain([hash]),
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::MerkleTreeInsertHashIndex {
            keys, hash, index, ..
        } => probe_expressions(
            keys.iter()
                .map(|part| &part.expression)
                .chain([hash, index]),
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::ListPushFront {
            keys, expressions, ..
        } => {
            if let Some(input) = probe_paths(keys, plan, env, deferred_outputs)? {
                Ok(Some(input))
            } else {
                probe_expressions(expressions, plan, env, deferred_outputs)
            }
        }
        Instruction::Push { expression, .. } => {
            probe_expression(expression, plan, env, deferred_outputs)
        }
        Instruction::PushFields { expressions, .. } => {
            probe_expressions(expressions, plan, env, deferred_outputs)
        }
        Instruction::MapRemoveRecord {
            keys, expressions, ..
        } => probe_expressions(
            keys.iter()
                .map(|part| &part.expression)
                .chain(expressions.iter()),
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::IndexRecordPath {
            expressions, keys, ..
        } => probe_expressions(
            keys.iter()
                .map(|part| &part.expression)
                .chain(expressions.iter()),
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::ClaimContractCall {
            address,
            entry_point_hash,
            commitment,
        } => probe_expressions(
            [address, entry_point_hash, commitment],
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::SpendShieldedInput {
            nonce,
            color,
            amount,
            nullifier,
            ..
        } => probe_expressions(
            [nonce, color, amount, nullifier],
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::ClaimShielded { digest, .. } => {
            probe_expression(digest, plan, env, deferred_outputs)
        }
        Instruction::MintShielded { domain, amount }
        | Instruction::MintUnshielded { domain, amount } => {
            probe_expressions([domain, amount], plan, env, deferred_outputs)
        }
        Instruction::IncUnshieldedOutputs {
            color,
            amount,
            is_unshielded,
        }
        | Instruction::IncUnshieldedInputs {
            color,
            amount,
            is_unshielded,
        } => probe_expressions([color, amount, is_unshielded], plan, env, deferred_outputs),
        Instruction::ClaimUnshieldedCoinSpend {
            color,
            amount,
            is_unshielded,
            is_contract,
            recipient,
        } => probe_expressions(
            [color, amount, is_unshielded, is_contract, recipient],
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::ReceiveShielded {
            nonce,
            color,
            amount,
            commitment,
        } => probe_expressions(
            [nonce, color, amount, commitment],
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::OutputShielded {
            nonce,
            color,
            amount,
            is_contract,
            recipient,
            commitment,
        } => probe_expressions(
            [nonce, color, amount, is_contract, recipient, commitment],
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::RequireContractCaller { address } => {
            probe_expression(address, plan, env, deferred_outputs)
        }
        Instruction::ReadCaller { .. } => Ok(None),
        Instruction::ReadContractAddress { .. } => Ok(None),
        Instruction::ReadTokenBalance {
            color,
            is_unshielded,
            comparison,
            ..
        } => probe_expressions(
            std::iter::once(color)
                .chain(std::iter::once(is_unshielded))
                .chain(comparison.iter().map(BalanceComparison::limit)),
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::EmitEvent { tag, payload } => {
            event_payload_length(*tag)?;
            probe_expression(payload, plan, env, deferred_outputs)
        }
        Instruction::BlockTimeCompare { deadline, .. } => {
            probe_expression(deadline, plan, env, deferred_outputs)
        }
        Instruction::NumberedInsert { key, .. } => {
            probe_expression(&key.expression, plan, env, deferred_outputs)
        }
        Instruction::CounterRaiseTo {
            keys, threshold, ..
        }
        | Instruction::CounterLowerTo {
            keys, threshold, ..
        }
        | Instruction::CounterLessThan {
            keys, threshold, ..
        } => probe_expressions(
            keys.iter().map(|part| &part.expression).chain([threshold]),
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::AddImmediate { amount } | Instruction::SubImmediate { amount } => match amount
        {
            ImmediateAmount::Literal(_) => Ok(None),
            ImmediateAmount::Expression(expression) => {
                validate_counter_adjustment_path(plan, previous_index)?;
                probe_expression(expression, plan, env, deferred_outputs)
            }
        },
        // Read expressions bind values produced by the state read itself.
        Instruction::Popeq { .. }
        | Instruction::PopeqFields { .. }
        | Instruction::Dup
        | Instruction::Checkpoint
        | Instruction::New
        | Instruction::Member
        | Instruction::Insert { .. } => Ok(None),
    }
}

fn consume_contract_caller_reads(
    plan: &Plan,
    index: &mut usize,
    guard: Option<&Expr>,
) -> Result<()> {
    let start = *index;
    for field in 0..5 {
        let read = plan
            .reads
            .get(start + field)
            .ok_or_else(|| anyhow!("missing contract caller transcript field"))?;
        ensure!(
            read.name == format!("_noctium_contract_caller_{start}_{field}")
                && read.ty == "Native"
                && read.guard.as_ref() == guard
                && read.components.is_empty()
                && read.projections.is_none()
                && read.schema.is_none(),
            "invalid contract caller transcript field"
        );
    }
    *index += 5;
    Ok(())
}

fn bind_caller_reads(
    plan: &Plan,
    index: &mut usize,
    guard: Option<&Expr>,
    destinations: [&str; 4],
    active: bool,
    caller: Option<PublicAddress>,
    env: &mut Environment,
) -> Result<PreparationRead> {
    let zero = [0; 32];
    let (contract, user) = match caller {
        Some(PublicAddress::Contract(address)) => (address.0.0, zero),
        Some(PublicAddress::User(address)) => (zero, address.0.0),
        None => (zero, zero),
    };
    let returned = [
        Value::Bool(caller.is_some()),
        Value::Bool(matches!(caller, Some(PublicAddress::Contract(_)))),
        Value::Bytes(contract.to_vec()),
        Value::Bytes(user.to_vec()),
    ];
    let mut values = BTreeMap::new();
    for (destination, value) in destinations.into_iter().zip(returned) {
        let read = plan
            .reads
            .get(*index)
            .ok_or_else(|| anyhow!("missing caller read"))?;
        ensure!(
            read.name == destination
                && ScalarType::parse(&read.ty)? == value.scalar_type()
                && read.guard.as_ref() == guard
                && !env.contains_key(destination),
            "caller read schema mismatch"
        );
        if matches!(value, Value::Bytes(_)) {
            validate_byte_read_projections(read, &ScalarType::Bytes32)?;
        } else {
            ensure!(
                read.schema.is_none() && read.components.is_empty() && read.projections.is_none(),
                "caller flag has unexpected read projections"
            );
        }
        env.insert(destination.to_owned(), value.clone());
        values.insert(destination.to_owned(), value);
        *index += 1;
    }
    Ok(PreparationRead {
        name: destinations[0].to_owned(),
        active,
        values,
    })
}

fn append_caller_read(
    program: &mut Program,
    caller: Option<PublicAddress>,
) -> Result<Op<ResultModeVerify, Db>> {
    let absent = AlignedValue::concat([
        &false.into(),
        &PublicAddress::User(UserAddress(HashOutput([0; 32]))).into(),
    ]);
    let result = match caller {
        Some(address) => AlignedValue::concat([&true.into(), &address.into()]),
        None => absent.clone(),
    };
    let push_one = push_native_state(StateValue::Cell(Sp::new(1u8.into())), false)?;
    program.extend([
        Op::Dup { n: 2 },
        list_index(6),
        Op::Dup { n: 0 },
        Op::Type,
        push_one.clone(),
        Op::Eq,
        Op::Branch { skip: 4 },
        push_one,
        Op::Swap { n: 0 },
        Op::Concat {
            cached: false,
            n: 66,
        },
        Op::Jmp { skip: 2 },
        Op::Pop,
        push_native_state(StateValue::Cell(Sp::new(absent)), false)?,
    ]);
    Ok(Op::Popeq {
        cached: false,
        result,
    })
}

fn bind_contract_address(
    read: Option<&Read>,
    guard: Option<&Expr>,
    destination: &str,
    address: Option<ContractAddress>,
    env: &mut Environment,
) -> Result<PreparationRead> {
    let read = read.ok_or_else(|| anyhow!("missing contract address read"))?;
    ensure!(
        read.name == destination
            && ScalarType::parse(&read.ty)? == ScalarType::Bytes32
            && read.guard.as_ref() == guard,
        "contract address read schema mismatch"
    );
    validate_byte_read_projections(read, &ScalarType::Bytes32)?;
    ensure!(
        !env.contains_key(destination),
        "contract address read shadows an existing value"
    );
    let value = Value::Bytes(address.map_or_else(|| vec![0; 32], |address| address.0.0.to_vec()));
    env.insert(destination.to_owned(), value);
    Ok(read_event(
        read,
        address.is_some(),
        env,
        vec![destination.to_owned()],
    ))
}

fn read_event(
    read: &Read,
    active: bool,
    env: &Environment,
    produced: Vec<String>,
) -> PreparationRead {
    let mut declared = BTreeSet::from([read.name.clone()]);
    declared.extend(
        read.components
            .iter()
            .map(|component| component.name.clone()),
    );
    declared.extend(
        read.projections
            .iter()
            .flatten()
            .map(|projection| projection.name.clone()),
    );
    for component in &read.components {
        match component.ty.as_str() {
            "Bytes<32>" => declared
                .extend((0..2).map(|index| format!("_noctium_bytes_{}_{}", component.name, index))),
            "JubjubPoint" => declared.extend(
                (0..2).map(|index| format!("_noctium_jubjub_read_{}_{}", component.name, index)),
            ),
            _ => {}
        }
    }
    let values = produced
        .into_iter()
        .filter(|name| declared.contains(name))
        .filter_map(|name| env.get(&name).cloned().map(|value| (name, value)))
        .collect();
    PreparationRead {
        name: read.name.clone(),
        active,
        values,
    }
}

fn bind_context_scalar(
    read: Option<&Read>,
    guard: Option<&Expr>,
    destination: &str,
    active: bool,
    value: Value,
    env: &mut Environment,
) -> Result<PreparationRead> {
    let read = read.ok_or_else(|| anyhow!("missing context scalar read"))?;
    ensure!(
        read.name == destination
            && ScalarType::parse(&read.ty)? == value.scalar_type()
            && read.guard.as_ref() == guard
            && read.components.is_empty()
            && read.projections.is_none()
            && read.schema.is_none()
            && !env.contains_key(destination),
        "context scalar read schema mismatch"
    );
    env.insert(destination.to_owned(), value);
    Ok(read_event(read, active, env, vec![destination.to_owned()]))
}

fn balance_amount(value: u128) -> Value {
    Value::UInt {
        number: value.into(),
        maximum: u128::MAX.into(),
    }
}

fn token_type(color: HashOutput, is_unshielded: bool) -> TokenType {
    if is_unshielded {
        TokenType::Unshielded(UnshieldedTokenType(color))
    } else {
        TokenType::Shielded(ShieldedTokenType(color))
    }
}

fn balance_limit(expression: &Expr, env: &Environment) -> Result<u128> {
    let Value::UInt { number, maximum } = evaluate(expression, env)? else {
        bail!("token balance comparison limit must be UInt128");
    };
    ensure!(
        maximum == u128::MAX.into(),
        "token balance comparison limit must be UInt128"
    );
    Ok(number.try_into()?)
}

fn push_amount(value: u128) -> Result<Op<ResultModeVerify, Db>> {
    push_native_state(StateValue::Cell(Sp::new(value.into())), false)
}

fn append_balance_read(
    program: &mut Program,
    token: TokenType,
    comparison: Option<(bool, u128)>,
) -> Result<()> {
    let token: AlignedValue = token.into();
    let key = Key::Value(
        token
            .clone()
            .try_into()
            .map_err(|_| anyhow!("invalid balance token key"))?,
    );
    let reverse = comparison.is_some_and(|(less, _)| !less);
    if let Some((false, limit)) = comparison {
        program.push(push_amount(limit)?);
    }
    program.extend([
        Op::Dup {
            n: if reverse { 3 } else { 2 },
        },
        list_index(5),
        Op::Dup { n: 0 },
        push_native_state(StateValue::Cell(Sp::new(token)), false)?,
        Op::Member,
        Op::Branch { skip: 3 },
        Op::Pop,
        push_amount(0)?,
        Op::Jmp { skip: 1 },
        Op::Idx {
            cached: false,
            push_path: false,
            path: vec![key].try_into()?,
        },
    ]);
    if let Some((less, limit)) = comparison {
        if less {
            program.push(push_amount(limit)?);
        }
        program.push(Op::Lt);
    }
    Ok(())
}
fn validate_guarded_shape(operation: &Instruction) -> Result<()> {
    ensure!(
        matches!(
            operation,
            Instruction::Dup
                | Instruction::Checkpoint
                | Instruction::Index {
                    push_path: false,
                    ..
                }
                | Instruction::Push { storage: false, .. }
                | Instruction::Popeq { .. }
                | Instruction::Member
                | Instruction::Index {
                    push_path: true,
                    ..
                }
                | Instruction::Push { .. }
                | Instruction::Insert { .. }
                | Instruction::IndexPath { .. }
                | Instruction::IndexRecordPath { .. }
                | Instruction::New
                | Instruction::PushFields { .. }
                | Instruction::PopeqFields { .. }
                | Instruction::AddImmediate { .. }
                | Instruction::SubImmediate { .. }
                | Instruction::ListLength { .. }
                | Instruction::MapSize { .. }
                | Instruction::MapIsEmpty { .. }
                | Instruction::ListHead { .. }
                | Instruction::ListPushFront { .. }
                | Instruction::ListPopFront { .. }
                | Instruction::ListReset { .. }
                | Instruction::MapRemove { .. }
                | Instruction::MapRemoveRecord { .. }
                | Instruction::MerkleTreeIsFull { .. }
                | Instruction::MerkleTreeCheckRoot { .. }
                | Instruction::MerkleTreeInsertHash { .. }
                | Instruction::MerkleTreeInsertHashIndex { .. }
                | Instruction::MerkleTreeReset { .. }
                | Instruction::MerkleTreeResetHistory { .. }
                | Instruction::ClaimContractCall { .. }
                | Instruction::ClaimShielded { .. }
                | Instruction::ReceiveShielded { .. }
                | Instruction::SpendShieldedInput { .. }
                | Instruction::OutputShielded { .. }
                | Instruction::MintShielded { .. }
                | Instruction::MintUnshielded { .. }
                | Instruction::IncUnshieldedOutputs { .. }
                | Instruction::IncUnshieldedInputs { .. }
                | Instruction::ClaimUnshieldedCoinSpend { .. }
                | Instruction::RequireContractCaller { .. }
                | Instruction::ReadCaller { .. }
                | Instruction::ReadContractAddress { .. }
                | Instruction::ReadTokenBalance { .. }
                | Instruction::EmitEvent { .. }
                | Instruction::BlockTimeCompare { .. }
                | Instruction::CounterLessThan { .. }
                | Instruction::NumberedInsert { .. }
                | Instruction::CounterRaiseTo { .. }
                | Instruction::CounterLowerTo { .. }
        ),
        "guarded native operation has an unsupported shape"
    );
    Ok(())
}

impl PreparationCursor {
    pub fn new(
        plan: &Plan,
        inputs: &BTreeMap<String, Json>,
        state: &ChargedState<Db>,
        params: &LedgerParameters,
        address: ContractAddress,
    ) -> Result<Self> {
        Self::from_context(
            plan,
            inputs,
            QueryContext::new(state.clone(), address),
            params,
            false,
        )
    }

    pub(crate) fn from_context(
        plan: &Plan,
        inputs: &BTreeMap<String, Json>,
        context: QueryContext<Db>,
        params: &LedgerParameters,
        has_block_time: bool,
    ) -> Result<Self> {
        validate_declared_opaque_bytes_state(plan, &context.state)?;
        let env = parse_input_environment(plan, inputs, true)?;
        let supplied_inputs = inputs.keys().cloned().collect();
        let prefix_context = context.clone();
        let mut cursor = Self {
            shielded_actions: Vec::new(),
            plan: plan.clone(),
            deferred_outputs: BTreeMap::new(),
            env,
            supplied_inputs,
            context,
            has_block_time,
            params: params.clone(),
            user_offer: None,
            prefix_context,
            materialized_prefix: 0,
            mutation_boundary: 0,
            program: Vec::new(),
            read_index: 0,
            previous_index: None,
            member_result_pending: false,
            has_written: false,
            activity_schedule: Vec::with_capacity(plan.operations.len()),
            next_operation: 0,
            poisoned: false,
            completed: false,
        };
        cursor.deferred_outputs = refresh_circuit_outputs(&cursor.plan, &mut cursor.env)?;
        Ok(cursor)
    }

    pub(crate) fn paid_by(mut self, user_offer: Option<transaction_shape::UserOffer>) -> Self {
        self.user_offer = user_offer;
        self
    }

    pub fn supply_inputs(&mut self, inputs: &BTreeMap<String, Json>) -> Result<()> {
        ensure!(!self.poisoned, "preparation cursor is poisoned");
        ensure!(!self.completed, "preparation cursor is complete");
        let mut additions = Vec::with_capacity(inputs.len());
        for (name, json) in inputs {
            let input = self
                .plan
                .circuit
                .inputs
                .iter()
                .find(|input| input.name == *name)
                .ok_or_else(|| anyhow!("input schema mismatch (missing or unknown input)"))?;
            ensure!(
                !self.supplied_inputs.contains(name) && !self.env.contains_key(name),
                "input '{}' was already supplied",
                name
            );
            ensure!(
                input.visibility == "private",
                "public inputs are required initially"
            );
            additions.push((
                name.clone(),
                plan_input_value(&self.plan, &input.ty, json)
                    .with_context(|| format!("invalid input '{}'", input.name))?,
            ));
        }

        let mut next_env = self.env.clone();
        let mut next_supplied = self.supplied_inputs.clone();
        for (name, value) in additions {
            next_env.insert(name.clone(), value);
            next_supplied.insert(name);
        }
        let next_deferred = refresh_circuit_outputs(&self.plan, &mut next_env)?;
        self.env = next_env;
        self.supplied_inputs = next_supplied;
        self.deferred_outputs = next_deferred;
        Ok(())
    }

    pub fn step(&mut self) -> Result<PreparationStep> {
        ensure!(!self.poisoned, "preparation cursor is poisoned");
        if self.completed {
            return Ok(PreparationStep::Complete);
        }
        let result = self.step_inner();
        if result.is_err() {
            self.poisoned = true;
        }
        result
    }

    fn step_inner(&mut self) -> Result<PreparationStep> {
        if self.next_operation == self.plan.operations.len() {
            let missing = self
                .plan
                .circuit
                .inputs
                .iter()
                .filter(|input| !self.supplied_inputs.contains(&input.name))
                .cloned()
                .collect::<Vec<_>>();
            if !missing.is_empty() {
                return Ok(PreparationStep::PendingInputs(missing));
            }
            ensure!(
                self.deferred_outputs.is_empty(),
                "circuit outputs are incomplete"
            );
            validate_return_environment(&self.plan, &self.env)?;
            ensure!(
                self.read_index == self.plan.reads.len(),
                "read schema mismatch"
            );
            ensure!(
                self.activity_schedule
                    .iter()
                    .filter(|entry| entry.is_none())
                    .count()
                    == self.program.len(),
                "native activity schedule does not match emitted operations"
            );
            self.completed = true;
            return Ok(PreparationStep::Complete);
        }

        // Complete-input callers need no speculative operand evaluation.
        if self.supplied_inputs.len() == self.plan.circuit.inputs.len() {
            return self.execute_next();
        }

        let instruction = &self.plan.operations[self.next_operation];
        let operation = if let Instruction::Guarded { guard, operation } = instruction {
            validate_guarded_shape(operation)?;
            if let Some(input) =
                probe_expression(guard, &self.plan, &self.env, &self.deferred_outputs)?
            {
                return Ok(PreparationStep::PendingInputs(vec![input]));
            }
            if !evaluate(guard, &self.env)?.boolean()? {
                None
            } else {
                Some(operation.as_ref())
            }
        } else {
            Some(instruction)
        };
        if let Some(operation) = operation {
            if let Some(input) = probe_instruction(
                operation,
                &self.plan,
                &self.env,
                &self.deferred_outputs,
                self.previous_index.as_ref(),
            )? {
                return Ok(PreparationStep::PendingInputs(vec![input]));
            }
        }
        self.execute_next()
    }
}

fn validate_return_environment(plan: &Plan, env: &Environment) -> Result<()> {
    validate_return_views_specs(
        &plan.return_views,
        plan.returns.iter().map(|output| {
            (
                output.name.as_str(),
                output.ty.as_str(),
                output.visibility.as_str(),
            )
        }),
    )?;
    let mut names = BTreeSet::new();
    let mut return_values = Vec::with_capacity(plan.returns.len());
    for output in &plan.returns {
        ensure!(
            output.visibility == "public"
                && !output.name.is_empty()
                && names.insert(output.name.as_str()),
            "invalid call return declaration"
        );
        let ty = ScalarType::parse(&output.ty)?;
        let value = evaluate(&output.expression, env)?;
        ensure!(value.scalar_type() == ty, "call return type mismatch");
        value.validate()?;
        return_values.push((output.name.clone(), value));
    }
    reconstruct_return_views(&plan.return_views, &return_values)?;
    Ok(())
}

pub fn prepare(
    plan: &Plan,
    inputs: &BTreeMap<String, Json>,
    state: &ChargedState<Db>,
    params: &LedgerParameters,
    address: ContractAddress,
) -> Result<Execution> {
    finish_preparation(PreparationCursor::from_context(
        plan,
        inputs,
        QueryContext::new(state.clone(), address),
        params,
        false,
    )?)
}

/// Prepare a call using its prospective ledger query context. Composition assembly
/// checks the supplied contract parent against the call forest before returning an intent.
pub fn prepare_with_context(
    plan: &Plan,
    inputs: &BTreeMap<String, Json>,
    context: QueryContext<Db>,
    params: &LedgerParameters,
) -> Result<Execution> {
    finish_preparation(PreparationCursor::from_context(
        plan, inputs, context, params, true,
    )?)
}

pub(crate) fn finish_preparation(mut cursor: PreparationCursor) -> Result<Execution> {
    loop {
        match cursor.step()? {
            PreparationStep::PendingInputs(missing) => bail!(
                "complete preparation is missing circuit inputs: {}",
                missing
                    .iter()
                    .map(|input| input.name.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            PreparationStep::Operation { .. } => {}
            PreparationStep::Complete => break,
        }
    }
    cursor.finish()
}

impl PreparationCursor {
    /// Advance one plan operation or report a preparation error.
    fn execute_next(&mut self) -> Result<PreparationStep> {
        let PreparationCursor {
            plan,
            env,
            context,
            has_block_time,
            params,
            prefix_context,
            shielded_actions,
            materialized_prefix: stored_materialized_prefix,
            mutation_boundary: stored_mutation_boundary,
            program,
            read_index: stored_read_index,
            previous_index: stored_previous_index,
            member_result_pending: stored_member_result_pending,
            has_written: stored_has_written,
            activity_schedule,
            next_operation: stored_next_operation,
            ..
        } = self;
        let index = *stored_next_operation;
        let i = &plan.operations[index];
        let cost = &params.cost_model.runtime_cost_model;
        let root_depth = root_depth(plan.state.len());
        let mut materialized_prefix = *stored_materialized_prefix;
        let mut mutation_boundary = *stored_mutation_boundary;
        let mut read_index = *stored_read_index;
        let mut previous_index = stored_previous_index.take();
        let mut member_result_pending = *stored_member_result_pending;
        let mut has_written = *stored_has_written;
        let mut event = None;
        let operation_start = program.len();
        let mut instruction_guard = None;
        let instruction = match i {
            Instruction::Guarded { guard, operation } => {
                validate_guarded_shape(operation)?;
                let active = evaluate(guard, &env)?.boolean()?;
                if !active {
                    let counts = match root_write_slot(plan, index) {
                        Some(slot) => {
                            last_key_field_counts(&path_key_field_counts(plan, slot, &[])?)
                        }
                        None => impact_field_counts(operation.as_ref(), plan)?,
                    };
                    activity_schedule.extend(counts.into_iter().map(Some));
                    if matches!(
                        operation.as_ref(),
                        Instruction::RequireContractCaller { .. }
                    ) {
                        consume_contract_caller_reads(plan, &mut read_index, Some(guard))?;
                    }
                    if let Instruction::ReadCaller {
                        present,
                        is_contract,
                        contract_address,
                        user_address,
                    } = operation.as_ref()
                    {
                        event = Some(bind_caller_reads(
                            plan,
                            &mut read_index,
                            Some(guard),
                            [present, is_contract, contract_address, user_address],
                            false,
                            None,
                            env,
                        )?);
                    }
                    if let Instruction::ReadContractAddress { destination } = operation.as_ref() {
                        event = Some(bind_contract_address(
                            plan.reads.get(read_index),
                            Some(guard),
                            destination,
                            None,
                            env,
                        )?);
                        read_index += 1;
                    }
                    if let Instruction::ReadTokenBalance {
                        destination,
                        comparison,
                        ..
                    } = operation.as_ref()
                    {
                        let result = if comparison.is_some() {
                            Value::Bool(false)
                        } else {
                            balance_amount(0)
                        };
                        event = Some(bind_context_scalar(
                            plan.reads.get(read_index),
                            Some(guard),
                            destination,
                            false,
                            result,
                            env,
                        )?);
                        read_index += 1;
                    }
                    if let Instruction::BlockTimeCompare { destination, .. }
                    | Instruction::CounterLessThan { destination, .. } = operation.as_ref()
                    {
                        event = Some(bind_context_scalar(
                            plan.reads.get(read_index),
                            Some(guard),
                            destination,
                            false,
                            Value::Bool(false),
                            env,
                        )?);
                        read_index += 1;
                    }
                    if let Instruction::Popeq {
                        expression,
                        alignment,
                    } = operation.as_ref()
                    {
                        let read = plan
                            .reads
                            .get(read_index)
                            .ok_or_else(|| anyhow!("missing read schema for inactive read"))?;
                        ensure!(
                            read.guard.as_ref() == Some(guard),
                            "inactive read guard differs from the source read schema"
                        );
                        let read_reference = match expression {
                            Expr::Reference { name } => Some(name),
                            Expr::Cast { ty, value } if ty == "Native" => match value.as_ref() {
                                Expr::Reference { name } => Some(name),
                                _ => None,
                            },
                            _ => None,
                        };
                        ensure!(
                            read_reference == Some(&read.name),
                            "inactive read result differs from the source read schema"
                        );
                        let read_type = ScalarType::parse(&read.ty)?;
                        if read_type == ScalarType::OpaqueString {
                            ensure!(
                                alignment == "compress",
                                "OpaqueString read requires Compress alignment"
                            );
                            let (slot, depth) = skipped_index_path(plan, index, guard)
                                .ok_or_else(|| anyhow!("OpaqueString read has no state path"))?;
                            validate_scalar_storage_type(plan, slot, depth, &read_type)?;
                        }
                        if let Some(length) = byte_alignment_length(alignment)? {
                            ensure!(
                                read_type.bytes_length().or(read_type.stored_width())
                                    == Some(length),
                                "inactive byte read alignment mismatch"
                            );
                            if read_type.bytes_length().is_some() {
                                validate_byte_read_projections(read, &read_type)?;
                            }
                        } else if alignment == "compress" {
                            ensure!(
                                matches!(
                                    read_type,
                                    ScalarType::OpaqueBytes | ScalarType::OpaqueString
                                ),
                                "inactive opaque read alignment mismatch"
                            );
                        } else {
                            ensure!(
                                matches!(alignment.as_str(), "bit" | "u64")
                                    || alignment == "field" && read_type.stored_width().is_none(),
                                "unsupported inactive read alignment"
                            );
                        }
                        read_index += 1;
                        env.insert(read.name.clone(), inactive_read_value(&read.ty)?);
                        event = Some(read_event(read, false, env, vec![read.name.clone()]));
                    }
                    if let Instruction::PopeqFields {
                        expressions,
                        schema,
                    } = operation.as_ref()
                    {
                        let read = plan
                            .reads
                            .get(read_index)
                            .ok_or_else(|| anyhow!("missing inactive record read schema"))?;
                        ensure!(
                            read.guard.as_ref() == Some(guard),
                            "inactive record read guard mismatch"
                        );
                        if let Some(name) = typed_scalar_schema_token(schema) {
                            let ty = ScalarType::parse(name)?;
                            ensure!(
                                read.ty == name
                                    && read.schema.is_none()
                                    && read.components.is_empty()
                                    && expressions.len() == typed_scalar_field_count(&ty)?,
                                "inactive typed read schema mismatch"
                            );
                            ensure!(
                                !env.contains_key(&read.name),
                                "typed read shadows an existing value"
                            );
                            let value = inactive_read_value(&read.ty)?;
                            let encoded = typed_scalar_fields(&value)?;
                            env.insert(read.name.clone(), value);
                            let projected = expressions
                                .iter()
                                .map(|expression| evaluate(expression, &env)?.field())
                                .collect::<Result<Vec<_>>>()?;
                            ensure!(
                                projected == encoded,
                                "inactive typed read projections mismatch"
                            );
                            event = Some(read_event(read, false, env, vec![read.name.clone()]));
                        } else {
                            let checked = checked_cell_operation_record_schema(schema)?;
                            record_component_names(read, expressions, schema, &checked)?;
                            let defaults = checked
                                .fields
                                .iter()
                                .map(|field| {
                                    inactive_read_value(record_type_name(&field.ty)?.as_ref())
                                })
                                .collect::<Result<Vec<_>>>()?;
                            let produced = bind_record_values(read, &checked, &defaults, env)?;
                            event = Some(read_event(read, false, env, produced));
                        }
                        read_index += 1;
                    }
                    if let Instruction::MapIsEmpty { destination, .. } = operation.as_ref() {
                        let read = plan
                            .reads
                            .get(read_index)
                            .ok_or_else(|| anyhow!("missing inactive map emptiness read"))?;
                        ensure!(
                            read.name == destination.as_str()
                                && read.ty == "Bool"
                                && read.guard.as_ref() == Some(guard)
                                && read.components.is_empty()
                                && read.projections.is_none()
                                && read.schema.is_none()
                                && !env.contains_key(destination),
                            "inactive map emptiness read schema mismatch"
                        );
                        env.insert(destination.clone(), Value::Bool(false));
                        event = Some(read_event(read, false, env, vec![destination.clone()]));
                        read_index += 1;
                    }
                    match operation.as_ref() {
                        Instruction::ListLength { expression, .. }
                        | Instruction::MapSize { expression, .. } => {
                            let read = plan
                                .reads
                                .get(read_index)
                                .ok_or_else(|| anyhow!("missing inactive cardinality read"))?;
                            ensure!(
                                read.guard.as_ref() == Some(guard)
                                    && read.ty == "UIntRange<18446744073709551616>",
                                "inactive cardinality read schema mismatch"
                            );
                            ensure!(
                                matches!(expression, Expr::Reference { name } if name == &read.name),
                                "List length must bind its declared read"
                            );
                            ensure!(
                                !env.contains_key(&read.name),
                                "cardinality shadows an existing value"
                            );
                            env.insert(read.name.clone(), inactive_read_value(&read.ty)?);
                            event = Some(read_event(read, false, env, vec![read.name.clone()]));
                            read_index += 1;
                        }
                        Instruction::ListHead {
                            slot,
                            keys,
                            schema,
                            expressions,
                            ..
                        } => {
                            let read = plan
                                .reads
                                .get(read_index)
                                .ok_or_else(|| anyhow!("missing inactive List head read"))?;
                            ensure!(
                                read.guard.as_ref() == Some(guard),
                                "inactive List head guard mismatch"
                            );
                            if let Some(ty) = list_operation_scalar_type(plan, *slot, keys, schema)?
                            {
                                ensure!(
                                    expressions.len() == 1,
                                    "scalar List head requires one expression"
                                );
                                let ty_name = schema
                                    .as_str()
                                    .ok_or_else(|| anyhow!("invalid scalar List schema"))?;
                                let value = inactive_read_value(ty_name)?;
                                ensure!(
                                    value.scalar_type() == ty,
                                    "inactive scalar List default type mismatch"
                                );
                                event = Some(bind_list_scalar_read(
                                    read,
                                    &expressions[0],
                                    ty_name,
                                    Some(guard),
                                    false,
                                    value,
                                    env,
                                )?);
                            } else {
                                let checked = checked_list_record_schema(schema)?;
                                record_component_names(read, expressions, schema, &checked)?;
                                let defaults = checked
                                    .fields
                                    .iter()
                                    .map(|field| {
                                        inactive_read_value(record_type_name(&field.ty)?.as_ref())
                                    })
                                    .collect::<Result<Vec<_>>>()?;
                                let produced = bind_record_values(read, &checked, &defaults, env)?;
                                event = Some(read_event(read, false, env, produced));
                            }
                            read_index += 1;
                        }
                        Instruction::MerkleTreeIsFull { destination, .. }
                        | Instruction::MerkleTreeCheckRoot { destination, .. } => {
                            event = Some(bind_context_scalar(
                                plan.reads.get(read_index),
                                Some(guard),
                                destination,
                                false,
                                Value::Bool(false),
                                env,
                            )?);
                            read_index += 1;
                        }
                        _ => {}
                    }
                    *stored_next_operation += 1;
                    *stored_read_index = read_index;
                    *stored_materialized_prefix = materialized_prefix;
                    *stored_mutation_boundary = mutation_boundary;
                    *stored_member_result_pending = member_result_pending;
                    *stored_has_written = has_written;
                    *stored_previous_index = previous_index;
                    return Ok(PreparationStep::Operation { index, read: event });
                }
                instruction_guard = Some(guard);
                operation.as_ref()
            }
            _ => i,
        };
        if has_written
            && matches!(
                instruction,
                Instruction::ListLength { .. }
                    | Instruction::MapSize { .. }
                    | Instruction::MapIsEmpty { .. }
                    | Instruction::ListHead { .. }
                    | Instruction::ListPushFront { .. }
                    | Instruction::ListPopFront { .. }
                    | Instruction::NumberedInsert { .. }
                    | Instruction::CounterRaiseTo { .. }
                    | Instruction::CounterLowerTo { .. }
                    | Instruction::ListReset { .. }
                    | Instruction::MerkleTreeIsFull { .. }
                    | Instruction::MerkleTreeCheckRoot { .. }
                    | Instruction::MerkleTreeInsertHash { .. }
                    | Instruction::MerkleTreeInsertHashIndex { .. }
                    | Instruction::MerkleTreeResetHistory { .. }
            )
        {
            advance_native_state_prefix(
                prefix_context,
                &program,
                &mut materialized_prefix,
                mutation_boundary,
                cost,
            )?;
        }
        let mut current_index = None;
        let op = match instruction {
            Instruction::Guarded { .. } => {
                bail!("nested guarded native operation is unsupported")
            }
            Instruction::Dup => Op::Dup { n: 0 },
            Instruction::Checkpoint => Op::Ckpt,
            Instruction::Index {
                slot,
                push_path,
                key,
            } => {
                let map_key = key
                    .as_ref()
                    .map(|key| {
                        let key_type = map_key_type(plan, *slot)?;
                        ensure!(
                            key.alignment == stored_alignment(&key_type).as_ref(),
                            "map key alignment mismatch"
                        );
                        aligned_ledger_key(&key.expression, &key_type, &env)
                    })
                    .transpose()?;
                let values = map_key.into_iter().collect::<Vec<_>>();
                let index = path_index(&state_path(plan, *slot, &values)?, *push_path)?;
                current_index = Some((*slot, values));
                index
            }
            Instruction::IndexPath {
                slot,
                push_path,
                keys,
            } => {
                let (op, values) = native_index(plan, *slot, keys, *push_path, &env)?;
                current_index = Some((*slot, values));
                op
            }
            Instruction::IndexRecordPath {
                slot,
                schema,
                expressions,
                keys,
            } => {
                let record = checked_record_key_schema(schema)?;
                let fields = record_values_from_expressions(&record, expressions, &env)?;
                let key = aligned_record_value(&record, &fields)?;
                let (_, mut values) = native_index(plan, *slot, keys, false, &env)?;
                values.push(key);
                let index = path_index(&state_path(plan, *slot, &values)?, false)?;
                current_index = Some((*slot, values));
                index
            }
            Instruction::New => Op::New,
            Instruction::Push {
                storage,
                expression,
                alignment,
            } => {
                if !*storage
                    && let Some((slot, parents)) = &previous_index
                    && let Some(ty) = projected_key_type(plan, *slot, parents.len())?
                {
                    let key = aligned_ledger_key(expression, &ty, &env)?;
                    push_native_state(StateValue::Cell(Sp::new(key)), false)?
                } else {
                    let value = evaluate(expression, &env)?;
                    if *storage {
                        validate_storage_scalar_type(&value.scalar_type())?;
                        validate_root_cell_write(plan, index, instruction_guard, alignment)?;
                    }
                    if *storage && matches!(&value, Value::OpaqueBytes(_) | Value::OpaqueString(_))
                    {
                        let ty = value.scalar_type();
                        opaque_compressed_storage_path(plan, index, instruction_guard, &ty)?;
                    }
                    ensure!(
                        !matches!(&value, Value::Foreign(_)),
                        "foreign pushes require a typed field schema"
                    );
                    if let Some(slot) = root_write_slot(plan, index) {
                        push_last_key(program, &state_path(plan, slot, &[])?)?;
                        program.pop().expect("a pushed root key")
                    } else {
                        Op::Push {
                            storage: *storage,
                            value: StateValue::Cell(Sp::new(aligned(&value, alignment)?))
                                .try_into_checked()
                                .map_err(|_| anyhow!("invalid native pushed value"))?,
                        }
                    }
                }
            }
            Instruction::PushFields {
                storage,
                expressions,
                schema,
            } => {
                if let Some(name) = typed_scalar_schema_token(schema) {
                    let ty = ScalarType::parse(name)?;
                    if *storage {
                        let declared = root_cell_type(plan, index, instruction_guard)?;
                        ensure!(
                            declared.is_none_or(|declared| declared == ty),
                            "Cell write type differs from the declared type"
                        );
                    }
                    ensure!(
                        expressions.len() == typed_scalar_field_count(&ty)?,
                        "typed storage field count mismatch"
                    );
                    let value = {
                        if !*storage && matches!(&ty, ScalarType::Foreign(_)) {
                            let value = evaluate(foreign_key_projection(expressions, &ty)?, &env)?;
                            validate_ledger_key_value(&ty, &value)?;
                            value
                        } else {
                            let fields = expressions
                                .iter()
                                .map(|expression| evaluate(expression, &env)?.field())
                                .collect::<Result<Vec<_>>>()?;
                            decode_typed_scalar(&ty, &fields)?
                        }
                    };
                    Op::Push {
                        storage: *storage,
                        value: StateValue::Cell(Sp::new(aligned_storage_cell(&value)?))
                            .try_into_checked()
                            .map_err(|_| anyhow!("invalid typed storage value"))?,
                    }
                } else {
                    let schema = if *storage {
                        checked_cell_operation_record_schema(schema)?
                    } else {
                        checked_record_key_schema(schema)?
                    };
                    let fields = record_values_from_expressions(&schema, expressions, &env)?;
                    Op::Push {
                        storage: *storage,
                        value: StateValue::Cell(Sp::new(aligned_record_value(&schema, &fields)?))
                            .try_into_checked()
                            .map_err(|_| anyhow!("invalid record value"))?,
                    }
                }
            }
            Instruction::Popeq {
                expression,
                alignment,
            } => {
                let read = plan
                    .reads
                    .get(read_index)
                    .ok_or_else(|| anyhow!("missing read schema"))?;
                ensure!(
                    read.guard.as_ref() == instruction_guard,
                    "active read guard differs from the source read schema"
                );
                read_index += 1;
                let read_type = ScalarType::parse(&read.ty)?;
                let read_reference = match expression {
                    Expr::Reference { name } => Some(name),
                    Expr::Cast { ty, value } if ty == "Native" => match value.as_ref() {
                        Expr::Reference { name } => Some(name),
                        _ => None,
                    },
                    _ => None,
                };
                let mut produced = Vec::new();
                if let Some(name) = read_reference {
                    if !env.contains_key(name) {
                        let member_read = member_result_pending
                            && read.ty == "Bool"
                            && alignment == "bit"
                            && name == &read.name;
                        if has_written {
                            advance_native_state_prefix(
                                prefix_context,
                                &program,
                                &mut materialized_prefix,
                                mutation_boundary,
                                cost,
                            )?;
                        }
                        let read_context = if has_written {
                            &prefix_context
                        } else {
                            &context
                        };
                        let value = if member_read {
                            Value::Bool(native_member_result(
                                read_context,
                                &program[materialized_prefix..],
                                cost,
                            )?)
                        } else {
                            let (slot, keys) = previous_index
                                .as_ref()
                                .ok_or_else(|| anyhow!("unsupported state-read shape"))?;
                            if alignment == "u64" {
                                ensure!(
                                    counter_schema(plan, *slot, keys.len())?,
                                    "counter read path schema mismatch"
                                );
                            }
                            if read_type.bytes_length().is_some() {
                                validate_byte_read_projections(read, &read_type)?;
                            }
                            if (keys.len() == 1
                                && ordinary_record_map_schema(plan, *slot).is_some())
                                || is_typed_scalar(&read_type)
                                || read_type.bytes_length().is_some()
                                || matches!(
                                    read_type,
                                    ScalarType::OpaqueBytes | ScalarType::OpaqueString
                                )
                            {
                                validate_scalar_storage_type(plan, *slot, keys.len(), &read_type)?;
                            }
                            read_state_cell(plan, read_context, *slot, keys, &read.ty, alignment)?
                        };
                        env.insert(name.clone(), value);
                        produced.push(name.clone());
                    }
                }
                let value = evaluate(expression, &env)?;
                ensure!(
                    !matches!(&value, Value::Foreign(_)),
                    "foreign comparisons require a typed field schema"
                );
                if !env.contains_key(&read.name) {
                    env.insert(read.name.clone(), value.clone());
                    produced.push(read.name.clone());
                }
                let result = aligned(&value, alignment)?;
                event = Some(read_event(read, true, env, produced));
                Op::Popeq {
                    cached: false,
                    result,
                }
            }
            Instruction::PopeqFields {
                expressions,
                schema,
            } => {
                let read = plan
                    .reads
                    .get(read_index)
                    .ok_or_else(|| anyhow!("missing record read schema"))?;
                ensure!(
                    read.guard.as_ref() == instruction_guard,
                    "active record read guard mismatch"
                );
                if let Some(name) = typed_scalar_schema_token(schema) {
                    let ty = ScalarType::parse(name)?;
                    ensure!(
                        read.ty == name && read.schema.is_none() && read.components.is_empty(),
                        "typed read schema mismatch"
                    );
                    ensure!(
                        expressions.len() == typed_scalar_field_count(&ty)?,
                        "typed read field count mismatch"
                    );
                    let (slot, keys) = previous_index
                        .as_ref()
                        .ok_or_else(|| anyhow!("typed read lacks a state index"))?;
                    validate_scalar_storage_type(plan, *slot, keys.len(), &ty)?;
                    if has_written {
                        advance_native_state_prefix(
                            prefix_context,
                            &program,
                            &mut materialized_prefix,
                            mutation_boundary,
                            cost,
                        )?;
                    }
                    let read_context = if has_written {
                        &prefix_context
                    } else {
                        &context
                    };
                    let value = read_state_aligned(plan, read_context, *slot, keys)?;
                    let decoded = decode_state_cell(&value, &read.ty, &stored_alignment(&ty))?;
                    let fields = typed_scalar_fields(&decoded)?;
                    ensure!(
                        !env.contains_key(&read.name),
                        "typed read shadows an existing value"
                    );
                    env.insert(read.name.clone(), decoded);
                    let produced = vec![read.name.clone()];
                    let projected = expressions
                        .iter()
                        .map(|expression| evaluate(expression, &env)?.field())
                        .collect::<Result<Vec<_>>>()?;
                    ensure!(projected == fields, "typed read projections mismatch");
                    event = Some(read_event(read, true, env, produced));
                    read_index += 1;
                    Op::Popeq {
                        cached: false,
                        result: value,
                    }
                } else {
                    let checked = checked_cell_operation_record_schema(schema)?;
                    record_component_names(read, expressions, schema, &checked)?;
                    let (slot, keys) = previous_index
                        .as_ref()
                        .ok_or_else(|| anyhow!("record read lacks a native index"))?;
                    ensure!(
                        record_schema_at_path(plan, *slot, keys.len())? == schema,
                        "record read differs from state schema"
                    );
                    if has_written {
                        advance_native_state_prefix(
                            prefix_context,
                            &program,
                            &mut materialized_prefix,
                            mutation_boundary,
                            cost,
                        )?;
                    }
                    let read_context = if has_written {
                        &prefix_context
                    } else {
                        &context
                    };
                    let value = read_state_aligned(plan, read_context, *slot, keys)?;
                    let values = decode_record_value(&checked, &value)?;
                    let produced = bind_record_values(read, &checked, &values, env)?;
                    event = Some(read_event(read, true, env, produced));
                    read_index += 1;
                    Op::Popeq {
                        cached: false,
                        result: value,
                    }
                }
            }
            Instruction::ListLength {
                slot,
                keys,
                expression,
            } => {
                let schema = list_element_schema_at_path(plan, *slot, keys.len())?;
                let (index, values) = native_index(plan, *slot, keys, false, &env)?;
                let read = plan
                    .reads
                    .get(read_index)
                    .ok_or_else(|| anyhow!("missing List length read"))?;
                ensure!(
                    read.guard.as_ref() == instruction_guard
                        && read.ty == "UIntRange<18446744073709551616>",
                    "List length read schema mismatch"
                );
                ensure!(
                    matches!(expression, Expr::Reference { name } if name == &read.name),
                    "List length must bind its declared read"
                );
                let (length, _) = native_list_value(
                    plan,
                    if has_written {
                        &prefix_context
                    } else {
                        &context
                    },
                    *slot,
                    &values,
                    schema,
                )?;
                ensure!(
                    !env.contains_key(&read.name),
                    "List length shadows an existing value"
                );
                env.insert(
                    read.name.clone(),
                    Value::UInt {
                        number: length.into(),
                        maximum: u64::MAX.into(),
                    },
                );
                event = Some(read_event(read, true, env, vec![read.name.clone()]));
                read_index += 1;
                program.extend([Op::Dup { n: 0 }, index, list_index(2)]);
                Op::Popeq {
                    cached: false,
                    result: length.into(),
                }
            }
            Instruction::MapSize {
                slot,
                keys,
                expression,
            } => {
                validate_map_size_path(plan, *slot, keys.len())?;
                let (index, values) = native_index(plan, *slot, keys, false, &env)?;
                let read = plan
                    .reads
                    .get(read_index)
                    .ok_or_else(|| anyhow!("missing map size read"))?;
                ensure!(
                    read.guard.as_ref() == instruction_guard
                        && read.ty == "UIntRange<18446744073709551616>",
                    "map size read schema mismatch"
                );
                ensure!(
                    matches!(expression, Expr::Reference { name } if name == &read.name),
                    "map size must bind its declared read"
                );
                let read_context = if has_written {
                    &prefix_context
                } else {
                    &context
                };
                let StateValue::Map(ref map) =
                    read_state_value(plan, read_context, *slot, &values)?
                else {
                    bail!("size path does not address a map")
                };
                let size = u64::try_from(map.size())?;
                ensure!(
                    !env.contains_key(&read.name),
                    "map size shadows an existing value"
                );
                env.insert(
                    read.name.clone(),
                    Value::UInt {
                        number: size.into(),
                        maximum: u64::MAX.into(),
                    },
                );
                event = Some(read_event(read, true, env, vec![read.name.clone()]));
                read_index += 1;
                program.extend([Op::Dup { n: 0 }, index, Op::Size]);
                Op::Popeq {
                    cached: false,
                    result: size.into(),
                }
            }
            Instruction::MapIsEmpty {
                slot,
                keys,
                destination,
            } => {
                validate_map_size_path(plan, *slot, keys.len())?;
                let (index, values) = native_index(plan, *slot, keys, false, &env)?;
                let read_context = if has_written {
                    &prefix_context
                } else {
                    &context
                };
                let StateValue::Map(ref map) =
                    read_state_value(plan, read_context, *slot, &values)?
                else {
                    bail!("isEmpty path does not address a map")
                };
                let result = map.is_empty();
                let read = plan
                    .reads
                    .get(read_index)
                    .ok_or_else(|| anyhow!("missing map emptiness read"))?;
                ensure!(
                    read.name == destination.as_str()
                        && read.ty == "Bool"
                        && read.guard.as_ref() == instruction_guard
                        && read.components.is_empty()
                        && read.projections.is_none()
                        && read.schema.is_none()
                        && !env.contains_key(destination),
                    "map emptiness read schema mismatch"
                );
                env.insert(destination.clone(), Value::Bool(result));
                event = Some(read_event(read, true, env, vec![destination.clone()]));
                read_index += 1;
                program.extend([
                    Op::Dup { n: 0 },
                    index,
                    Op::Size,
                    push_native_state(StateValue::Cell(Sp::new(AlignedValue::from(0u64))), false)?,
                    Op::Eq,
                ]);
                Op::Popeq {
                    cached: true,
                    result: result.into(),
                }
            }
            Instruction::MerkleTreeIsFull {
                slot,
                keys,
                depth,
                destination,
            } => {
                let historic = ensure_merkle_tree_depth(plan, *slot, keys, *depth)?;
                let (index, values) = native_index(plan, *slot, keys, false, &env)?;
                let tree_state = read_state_value(
                    plan,
                    if has_written {
                        &prefix_context
                    } else {
                        &context
                    },
                    *slot,
                    &values,
                )?;
                let (_, count, _) = merkle_tree_parts(&tree_state, *depth, historic)?;
                let capacity = 1u64 << depth;
                let result = count == capacity;
                event = Some(bind_context_scalar(
                    plan.reads.get(read_index),
                    instruction_guard,
                    destination,
                    true,
                    Value::Bool(result),
                    env,
                )?);
                read_index += 1;
                program.extend([
                    Op::Dup { n: 0 },
                    index,
                    list_index(1),
                    push_native_state(StateValue::Cell(Sp::new(capacity.into())), false)?,
                    Op::Lt,
                    Op::Neg,
                ]);
                Op::Popeq {
                    cached: true,
                    result: result.into(),
                }
            }
            Instruction::MerkleTreeCheckRoot {
                slot,
                keys,
                depth,
                expected,
                destination,
            } => {
                let historic = ensure_merkle_tree_depth(plan, *slot, keys, *depth)?;
                let (index, values) = native_index(plan, *slot, keys, false, &env)?;
                let read_context = if has_written {
                    &prefix_context
                } else {
                    &context
                };
                let tree_state = read_state_value(plan, read_context, *slot, &values)?;
                let (tree, _, history) = merkle_tree_parts(&tree_state, *depth, historic)?;
                let expected_root = evaluate(expected, &env)?.field()?;
                let expected_key = field_value(expected_root);
                let result = if let Some(history) = history {
                    if let Some(entry) = history.get(&expected_key) {
                        ensure!(
                            matches!(*entry, StateValue::Null),
                            "historic MerkleTree root value must be Null"
                        );
                        true
                    } else {
                        false
                    }
                } else {
                    tree.root()
                        .context("MerkleTree state has an unrehashed root")?
                        .0
                        == expected_root
                };
                event = Some(bind_context_scalar(
                    plan.reads.get(read_index),
                    instruction_guard,
                    destination,
                    true,
                    Value::Bool(result),
                    env,
                )?);
                read_index += 1;
                program.extend([
                    Op::Dup { n: 0 },
                    index,
                    merkle_tree_index(if historic { 2 } else { 0 }, false),
                ]);
                if !historic {
                    program.push(Op::Root);
                }
                program.extend([
                    push_native_state(StateValue::Cell(Sp::new(expected_key)), false)?,
                    if historic { Op::Member } else { Op::Eq },
                ]);
                Op::Popeq {
                    cached: true,
                    result: result.into(),
                }
            }
            Instruction::MerkleTreeInsertHash {
                slot,
                keys,
                depth,
                hash,
            } => {
                let historic = ensure_merkle_tree_depth(plan, *slot, keys, *depth)?;
                let (root_index, values) = native_index(plan, *slot, keys, true, &env)?;
                let tree_state = read_state_value(
                    plan,
                    if has_written {
                        &prefix_context
                    } else {
                        &context
                    },
                    *slot,
                    &values,
                )?;
                let (_, count, _) = merkle_tree_parts(&tree_state, *depth, historic)?;
                let capacity = 1u64 << depth;
                ensure!(count < capacity, "MerkleTree is full");
                let hash = evaluate(hash, &env)?;
                let Value::Bytes(bytes) = &hash else {
                    bail!("MerkleTree inserted hash must be Bytes32")
                };
                ensure!(
                    bytes.len() == 32,
                    "MerkleTree inserted hash must be Bytes32"
                );
                let aligned_hash = aligned_bytes(&hash)?;
                program.extend([
                    root_index,
                    merkle_tree_index(0, true),
                    Op::Dup { n: 2 },
                    merkle_tree_index(1, false),
                    push_native_state(StateValue::Cell(Sp::new(aligned_hash)), true)?,
                    Op::Ins {
                        cached: false,
                        n: 1,
                    },
                    Op::Ins { cached: true, n: 1 },
                    merkle_tree_index(1, true),
                    Op::Addi { immediate: 1 },
                ]);
                if historic {
                    program.push(Op::Ins { cached: true, n: 1 });
                    append_historic_merkle_root(program)?;
                }
                has_written = true;
                Op::Ins {
                    cached: true,
                    n: LogicalDepth(keys.len() + 2).physical(root_depth)?.0,
                }
            }
            Instruction::MerkleTreeInsertHashIndex {
                slot,
                keys,
                depth,
                hash,
                index,
            } => {
                let historic = ensure_merkle_tree_depth(plan, *slot, keys, *depth)?;
                let (root_index, values) = native_index(plan, *slot, keys, true, &env)?;
                let read_context = if has_written {
                    &prefix_context
                } else {
                    &context
                };
                let tree_state = read_state_value(plan, read_context, *slot, &values)?;
                merkle_tree_parts(&tree_state, *depth, historic)?;
                let capacity = 1u64 << depth;

                let index_value = evaluate(index, &env)?;
                let Value::UInt { number, maximum } = &index_value else {
                    bail!("MerkleTree insertion index must be UInt64")
                };
                ensure!(
                    *maximum == u64::MAX.into(),
                    "MerkleTree insertion index must be UInt64"
                );
                let index_value_u64: u64 = number.clone().try_into()?;
                ensure!(
                    index_value_u64 < capacity,
                    "MerkleTree insertion index exceeds its capacity"
                );
                let index_value = aligned(&index_value, "u64")?;

                let hash = evaluate(hash, &env)?;
                let Value::Bytes(ref bytes) = hash else {
                    bail!("MerkleTree inserted hash must be Bytes32")
                };
                ensure!(
                    bytes.len() == 32,
                    "MerkleTree inserted hash must be Bytes32"
                );
                let aligned_hash = aligned_bytes(&hash)?;
                program.extend([
                    root_index,
                    merkle_tree_index(0, true),
                    push_native_state(StateValue::Cell(Sp::new(index_value.clone())), false)?,
                    push_native_state(StateValue::Cell(Sp::new(aligned_hash)), true)?,
                    Op::Ins {
                        cached: false,
                        n: 2,
                    },
                    merkle_tree_index(1, true),
                    push_native_state(StateValue::Cell(Sp::new(index_value)), false)?,
                    Op::Addi { immediate: 1 },
                    Op::Dup { n: 1 },
                    Op::Dup { n: 1 },
                    Op::Lt,
                    Op::Branch { skip: 2 },
                    Op::Pop,
                    Op::Jmp { skip: 2 },
                    Op::Swap { n: 0 },
                    Op::Pop,
                    Op::Ins {
                        cached: false,
                        n: 1,
                    },
                ]);
                if historic {
                    append_historic_merkle_root(program)?;
                }
                has_written = true;
                Op::Ins {
                    cached: true,
                    n: LogicalDepth(keys.len() + 1 + usize::from(historic))
                        .physical(root_depth)?
                        .0,
                }
            }
            Instruction::ListHead {
                slot,
                keys,
                schema,
                expressions,
            } => {
                let scalar_type = list_operation_scalar_type(plan, *slot, keys, schema)?;
                let (index, values) = native_index(plan, *slot, keys, false, &env)?;
                let read = plan
                    .reads
                    .get(read_index)
                    .ok_or_else(|| anyhow!("missing List head read"))?;
                ensure!(
                    read.guard.as_ref() == instruction_guard,
                    "List head guard mismatch"
                );
                let (_, head) = native_list_value(
                    plan,
                    if has_written {
                        &prefix_context
                    } else {
                        &context
                    },
                    *slot,
                    &values,
                    list_element_schema_at_path(plan, *slot, keys.len())?,
                )?;
                let head = head.ok_or_else(|| anyhow!("head of empty List"))?;
                if let Some(ty) = scalar_type {
                    ensure!(
                        expressions.len() == 1,
                        "scalar List head requires one expression"
                    );
                    let ty_name = schema
                        .as_str()
                        .ok_or_else(|| anyhow!("invalid scalar List schema"))?;
                    let value = decode_state_cell(&head, ty_name, &stored_alignment(&ty))?;
                    event = Some(bind_list_scalar_read(
                        read,
                        &expressions[0],
                        ty_name,
                        instruction_guard,
                        true,
                        value,
                        env,
                    )?);
                } else {
                    let checked = checked_list_record_schema(schema)?;
                    record_component_names(read, expressions, schema, &checked)?;
                    let values = decode_record_value(&checked, &head)?;
                    let produced = bind_record_values(read, &checked, &values, env)?;
                    event = Some(read_event(read, true, env, produced));
                }
                read_index += 1;
                program.extend([Op::Dup { n: 0 }, index, list_index(0)]);
                Op::Popeq {
                    cached: false,
                    result: head,
                }
            }
            Instruction::ListPushFront {
                slot,
                keys,
                schema,
                expressions,
            } => {
                let scalar_type = list_operation_scalar_type(plan, *slot, keys, schema)?;
                let (index, values) = native_index(plan, *slot, keys, true, &env)?;
                native_list_value(
                    plan,
                    if has_written {
                        &prefix_context
                    } else {
                        &context
                    },
                    *slot,
                    &values,
                    list_element_schema_at_path(plan, *slot, keys.len())?,
                )?;
                let aligned_head = if let Some(ty) = scalar_type {
                    ensure!(
                        expressions.len() == 1,
                        "scalar List push requires one expression"
                    );
                    let value = evaluate(&expressions[0], &env)?;
                    ensure!(
                        value.scalar_type() == ty,
                        "scalar List push expression type mismatch"
                    );
                    value.validate()?;
                    aligned_storage_cell(&value)?
                } else {
                    let checked = checked_list_record_schema(schema)?;
                    let fields = record_values_from_expressions(&checked, expressions, &env)?;
                    aligned_record_value(&checked, &fields)?
                };
                let node = StateValue::Array(
                    vec![
                        StateValue::Cell(Sp::new(aligned_head)),
                        StateValue::Null,
                        StateValue::Null,
                    ]
                    .into(),
                );
                program.extend([
                    index,
                    Op::Dup { n: 0 },
                    list_index(2),
                    Op::Addi { immediate: 1 },
                    push_native_state(node, true)?,
                    Op::Swap { n: 0 },
                    push_native_state(StateValue::Cell(Sp::new(2u8.into())), false)?,
                    Op::Swap { n: 0 },
                    Op::Ins {
                        cached: false,
                        n: 1,
                    },
                    Op::Swap { n: 0 },
                    push_native_state(StateValue::Cell(Sp::new(1u8.into())), false)?,
                    Op::Swap { n: 0 },
                ]);
                has_written = true;
                Op::Ins {
                    cached: false,
                    n: LogicalDepth::list_push(keys.len()).physical(root_depth)?.0,
                }
            }
            Instruction::ListPopFront { slot, keys } => {
                let schema = list_element_schema_at_path(plan, *slot, keys.len())?;
                let (index, values) = native_index(plan, *slot, keys, true, &env)?;
                native_list_value(
                    plan,
                    if has_written {
                        &prefix_context
                    } else {
                        &context
                    },
                    *slot,
                    &values,
                    schema,
                )?;
                // The head of an empty List is Null. The branch then skips the step to the tail.
                program.extend([
                    index,
                    Op::Dup { n: 0 },
                    list_index(0),
                    Op::Type,
                    Op::Branch { skip: 1 },
                    list_index(1),
                ]);
                has_written = true;
                Op::Ins {
                    cached: false,
                    n: LogicalDepth(keys.len() + 1).physical(root_depth)?.0,
                }
            }
            Instruction::MapRemove { slot, keys } => {
                ensure!(!keys.is_empty(), "map removal requires a key");
                let (_, values) = native_index(plan, *slot, keys, false, &env)?;
                push_last_key(program, &state_path(plan, *slot, &values)?)?;
                program.push(Op::Rem { cached: false });
                has_written = true;
                Op::Ins {
                    cached: false,
                    n: LogicalDepth::map_remove(keys.len()).physical(root_depth)?.0,
                }
            }
            Instruction::MapRemoveRecord {
                slot,
                keys,
                schema,
                expressions,
            } => {
                let (index, _) = native_index(plan, *slot, keys, true, &env)?;
                let record = checked_record_key_schema(schema)?;
                let fields = record_values_from_expressions(&record, expressions, &env)?;
                let key = aligned_record_value(&record, &fields)?;
                program.extend([
                    index,
                    push_native_state(StateValue::Cell(Sp::new(key)), false)?,
                    Op::Rem { cached: false },
                ]);
                has_written = true;
                Op::Ins {
                    cached: false,
                    n: LogicalDepth(keys.len() + 1).physical(root_depth)?.0,
                }
            }
            Instruction::ListReset { slot, keys } => {
                list_element_schema_at_path(plan, *slot, keys.len())?;
                let (_, values) = native_index(plan, *slot, keys, false, &env)?;
                push_last_key(program, &state_path(plan, *slot, &values)?)?;
                program.push(push_native_state(empty_native_list(), true)?);
                has_written = true;
                Op::Ins {
                    cached: false,
                    n: LogicalDepth(keys.len() + 1).physical(root_depth)?.0,
                }
            }
            Instruction::MerkleTreeReset {
                slot,
                keys,
                depth,
                empty_history,
            } => {
                let historic =
                    ensure_merkle_tree_reset_mode(plan, *slot, keys, *depth, *empty_history)?;
                let (_, values) = native_index(plan, *slot, keys, false, &env)?;
                push_last_key(program, &state_path(plan, *slot, &values)?)?;
                program.push(push_native_state(
                    merkle_tree_default_state(*depth, historic, *empty_history),
                    true,
                )?);
                has_written = true;
                Op::Ins {
                    cached: false,
                    n: LogicalDepth(keys.len() + 1).physical(root_depth)?.0,
                }
            }
            Instruction::MerkleTreeResetHistory { slot, keys, depth } => {
                ensure!(
                    ensure_merkle_tree_depth(plan, *slot, keys, *depth)?,
                    "resetHistory requires a historic MerkleTree"
                );
                let (root_index, values) = native_index(plan, *slot, keys, true, &env)?;
                let read_context = if has_written {
                    &prefix_context
                } else {
                    &context
                };
                let tree_state = read_state_value(plan, read_context, *slot, &values)?;
                merkle_tree_parts(&tree_state, *depth, true)?;
                program.extend([
                    root_index,
                    push_native_state(StateValue::Cell(Sp::new(AlignedValue::from(2u8))), false)?,
                    push_native_state(StateValue::Map(Default::default()), true)?,
                    Op::Dup { n: 2 },
                    merkle_tree_index(0, false),
                    Op::Root,
                    push_native_state(StateValue::Null, true)?,
                ]);
                has_written = true;
                Op::Ins {
                    cached: true,
                    n: LogicalDepth::tree_reset_history(keys.len())
                        .physical(root_depth)?
                        .0,
                }
            }
            Instruction::ClaimContractCall {
                address,
                entry_point_hash,
                commitment,
            } => {
                let address = claim_hash_output(evaluate(address, &env)?, "contract address")?;
                let entry_point_hash =
                    claim_hash_output(evaluate(entry_point_hash, &env)?, "entrypoint hash")?;
                let commitment = evaluate(commitment, &env)?.field()?;
                let claim_ops = onchain_runtime::program_fragments::kernel_claim_contract_call!(
                    (),
                    (),
                    AlignedValue::from(address),
                    AlignedValue::from(entry_point_hash),
                    field_value(commitment)
                );
                program.extend(claim_ops[..8].iter().cloned());
                claim_ops[8].clone()
            }
            Instruction::ClaimShielded { kind, digest } => {
                let digest = claim_hash_output(evaluate(digest, &env)?, "shielded claim digest")?;
                shielded::append_claim(program, *kind, digest)
            }
            Instruction::ReceiveShielded {
                nonce,
                color,
                amount,
                commitment,
            }
            | Instruction::OutputShielded {
                nonce,
                color,
                amount,
                commitment,
                ..
            } => {
                let coin = shielded::coin(nonce, color, amount, env)?;
                let (kind, recipient) = match instruction {
                    Instruction::OutputShielded {
                        is_contract,
                        recipient,
                        ..
                    } => (
                        ShieldedClaimKind::Spend,
                        explicit_shielded_recipient(is_contract, recipient, env)?,
                    ),
                    _ => (
                        ShieldedClaimKind::Receive,
                        Recipient::Contract(context.address),
                    ),
                };
                let digest =
                    claim_hash_output(evaluate(commitment, env)?, "shielded output commitment")?;
                shielded::stage_output(shielded_actions, coin, recipient, digest)?;
                shielded::append_claim(program, kind, digest)
            }
            Instruction::SpendShieldedInput {
                nonce,
                color,
                amount,
                nullifier,
            } => {
                let coin = shielded::coin(nonce, color, amount, env)?;
                let digest =
                    claim_hash_output(evaluate(nullifier, env)?, "shielded input nullifier")?;
                shielded::stage_input(shielded_actions, context.address, coin, digest)?;
                shielded::append_claim(program, ShieldedClaimKind::Nullifier, digest)
            }
            Instruction::MintShielded { domain, amount } => {
                let domain = claim_hash_output(evaluate(domain, &env)?, "shielded mint domain")?;
                let amount = mint_amount(amount, &env)?;
                append_token_accumulation(program, 4, domain.into(), amount.into())?
            }
            Instruction::MintUnshielded { domain, amount } => {
                let domain = claim_hash_output(evaluate(domain, &env)?, "unshielded mint domain")?;
                let amount = mint_amount(amount, &env)?;
                append_token_accumulation(program, 5, domain.into(), amount.into())?
            }
            Instruction::IncUnshieldedOutputs {
                color,
                amount,
                is_unshielded,
            } => {
                let color = claim_hash_output(evaluate(color, &env)?, "unshielded output color")?;
                let amount = unshielded_amount(amount, &env)?;
                let is_unshielded = evaluate(is_unshielded, &env)?.boolean()?;
                append_token_accumulation(
                    program,
                    7,
                    token_type(color, is_unshielded).into(),
                    amount.into(),
                )?
            }
            Instruction::IncUnshieldedInputs {
                color,
                amount,
                is_unshielded,
            } => {
                let color = claim_hash_output(evaluate(color, &env)?, "unshielded input color")?;
                let amount = unshielded_amount(amount, &env)?;
                let is_unshielded = evaluate(is_unshielded, &env)?.boolean()?;
                append_token_accumulation(
                    program,
                    6,
                    token_type(color, is_unshielded).into(),
                    amount.into(),
                )?
            }
            Instruction::ClaimUnshieldedCoinSpend {
                color,
                amount,
                is_unshielded,
                is_contract,
                recipient,
            } => {
                let color = claim_hash_output(evaluate(color, &env)?, "unshielded spend color")?;
                let amount = unshielded_amount(amount, &env)?;
                let is_unshielded = evaluate(is_unshielded, &env)?.boolean()?;
                let is_contract = evaluate(is_contract, &env)?.boolean()?;
                let recipient =
                    claim_hash_output(evaluate(recipient, &env)?, "unshielded recipient")?;
                append_unshielded_spend_claim(
                    program,
                    token_type(color, is_unshielded),
                    amount,
                    is_contract,
                    recipient,
                )?
            }
            Instruction::ReadTokenBalance {
                destination,
                color,
                is_unshielded,
                comparison,
            } => {
                let color = claim_hash_output(evaluate(color, &env)?, "balance token color")?;
                let token = token_type(color, evaluate(is_unshielded, &env)?.boolean()?);
                let amount = context
                    .call_context
                    .balance
                    .get(&token)
                    .map(|value| *value)
                    .unwrap_or(0);
                let (comparison, result, expected) = match comparison {
                    None => (None, balance_amount(amount), AlignedValue::from(amount)),
                    Some(comparison) => {
                        let limit = balance_limit(comparison.limit(), &env)?;
                        ensure!(
                            amount <= u128::from(u64::MAX) && limit <= u128::from(u64::MAX),
                            "native balance comparisons require UInt64 operands"
                        );
                        let less = matches!(comparison, BalanceComparison::LessThan(_));
                        let answer = if less { amount < limit } else { amount > limit };
                        (Some((less, limit)), Value::Bool(answer), answer.into())
                    }
                };
                append_balance_read(program, token, comparison)?;
                event = Some(bind_context_scalar(
                    plan.reads.get(read_index),
                    instruction_guard,
                    destination,
                    true,
                    result,
                    env,
                )?);
                read_index += 1;
                Op::Popeq {
                    cached: false,
                    result: expected,
                }
            }
            Instruction::RequireContractCaller { address } => {
                consume_contract_caller_reads(plan, &mut read_index, instruction_guard)?;
                let expected = PublicAddress::Contract(ContractAddress(claim_hash_output(
                    evaluate(address, &env)?,
                    "contract caller",
                )?));
                ensure!(
                    context.call_context.caller == Some(expected),
                    "required contract caller mismatch"
                );
                program.extend([Op::Dup { n: 2 }, list_index(6)]);
                Op::Popeq {
                    cached: false,
                    result: AlignedValue::from(expected),
                }
            }
            Instruction::ReadCaller {
                present,
                is_contract,
                contract_address,
                user_address,
            } => {
                let caller = context.call_context.caller;
                event = Some(bind_caller_reads(
                    plan,
                    &mut read_index,
                    instruction_guard,
                    [present, is_contract, contract_address, user_address],
                    true,
                    caller,
                    env,
                )?);
                append_caller_read(program, caller)?
            }
            Instruction::ReadContractAddress { destination } => {
                let address = context.address;
                event = Some(bind_contract_address(
                    plan.reads.get(read_index),
                    instruction_guard,
                    destination,
                    Some(address),
                    env,
                )?);
                read_index += 1;
                program.extend([Op::Dup { n: 2 }, list_index(0)]);
                Op::Popeq {
                    cached: false,
                    result: AlignedValue::from(address),
                }
            }
            Instruction::EmitEvent { tag, payload } => {
                let bytes = evaluated_bytes(payload, event_payload_length(*tag)?, &env)?;
                let value = StateValue::Array(
                    vec![
                        StateValue::Cell(Sp::new(1u32.into())),
                        StateValue::Cell(Sp::new((*tag).into())),
                        StateValue::Cell(Sp::new(aligned_bytes(&Value::Bytes(bytes))?)),
                    ]
                    .into(),
                );
                program.push(push_native_state(value, false)?);
                Op::Log
            }
            Instruction::BlockTimeCompare {
                destination,
                before,
                deadline,
            } => {
                ensure!(
                    *has_block_time,
                    "active time comparison requires explicit block context"
                );
                let Value::UInt { number, maximum } = evaluate(deadline, &env)? else {
                    bail!("block-time comparison requires a UInt64 deadline")
                };
                ensure!(
                    maximum == u64::MAX.into(),
                    "block-time deadline must be UInt64"
                );
                let seconds: u64 = number.try_into()?;
                let current = context.call_context.tblock.to_secs();
                let threshold =
                    push_native_state(StateValue::Cell(Sp::new(seconds.into())), false)?;
                let result = if *before {
                    program.extend([Op::Dup { n: 2 }, list_index(2), threshold]);
                    current < seconds
                } else {
                    program.extend([threshold, Op::Dup { n: 3 }, list_index(2)]);
                    seconds < current
                };
                program.push(Op::Lt);
                event = Some(bind_context_scalar(
                    plan.reads.get(read_index),
                    instruction_guard,
                    destination,
                    true,
                    Value::Bool(result),
                    env,
                )?);
                read_index += 1;
                Op::Popeq {
                    cached: false,
                    result: result.into(),
                }
            }
            Instruction::NumberedInsert { slot, key, advance } => {
                let ty = numbered_key(plan, *slot)?.context("expected NumberedSet state")?;
                ensure!(
                    key.alignment == stored_alignment(&ty).as_ref(),
                    "NumberedSet key alignment mismatch"
                );
                let key = aligned_ledger_key(&key.expression, &ty, &env)?;
                let push = push_native_state(StateValue::Cell(Sp::new(key)), false)?;
                let (root, _) = native_index(plan, *slot, &[], true, &env)?;
                program.extend([
                    root,
                    Op::Dup { n: 0 },
                    list_index(1),
                    push.clone(),
                    Op::Member,
                    Op::Branch {
                        skip: if *advance { 9 } else { 6 },
                    },
                    merkle_tree_index(1, true),
                    push,
                    Op::Dup { n: 3 },
                    list_index(0),
                    Op::Ins {
                        cached: false,
                        n: 1,
                    },
                    Op::Ins { cached: true, n: 1 },
                ]);
                if *advance {
                    program.extend([
                        merkle_tree_index(0, true),
                        Op::Addi { immediate: 1 },
                        Op::Ins { cached: true, n: 1 },
                    ]);
                }
                has_written = true;
                Op::Ins {
                    cached: true,
                    n: LogicalDepth(1).physical(root_depth)?.0,
                }
            }
            Instruction::CounterRaiseTo {
                slot,
                keys,
                threshold,
            }
            | Instruction::CounterLowerTo {
                slot,
                keys,
                threshold,
            } => {
                counter_path_field_count(plan, *slot, keys)?;
                let levels = LogicalDepth(keys.len() + 1).physical(root_depth)?;
                let (index, values) = native_index(plan, *slot, keys, true, &env)?;
                let bound = aligned(&evaluate(threshold, &env)?, "u64")?;
                read_state_cell(
                    plan,
                    if has_written {
                        &prefix_context
                    } else {
                        &context
                    },
                    *slot,
                    &values,
                    "UIntRange<18446744073709551616>",
                    "u64",
                )?;
                let (left, right) = if matches!(instruction, Instruction::CounterRaiseTo { .. }) {
                    (0, 2)
                } else {
                    (1, 1)
                };
                program.extend([
                    index,
                    push_native_state(StateValue::Cell(Sp::new(bound)), true)?,
                    Op::Dup { n: left },
                    Op::Dup { n: right },
                    Op::Lt,
                    Op::Branch { skip: 1 },
                    Op::Swap { n: 0 },
                    Op::Pop,
                ]);
                has_written = true;
                Op::Ins {
                    cached: false,
                    n: levels.0,
                }
            }
            Instruction::CounterLessThan {
                slot,
                keys,
                threshold,
                destination,
            } => {
                counter_path_field_count(plan, *slot, keys)?;
                let (index, values) = native_index(plan, *slot, keys, false, &env)?;
                let Value::UInt {
                    number: threshold_number,
                    maximum: threshold_maximum,
                } = evaluate(threshold, &env)?
                else {
                    bail!("counter comparison threshold must be UInt64")
                };
                ensure!(
                    threshold_maximum == u64::MAX.into(),
                    "counter comparison threshold must be UInt64"
                );
                let threshold_number = u64::try_from(threshold_number)
                    .map_err(|_| anyhow!("counter comparison threshold exceeds u64"))?;

                if has_written {
                    advance_native_state_prefix(
                        prefix_context,
                        &program,
                        &mut materialized_prefix,
                        mutation_boundary,
                        cost,
                    )?;
                }
                let read_context = if has_written {
                    &prefix_context
                } else {
                    &context
                };
                let Value::UInt {
                    number: counter_number,
                    ..
                } = read_state_cell(
                    plan,
                    read_context,
                    *slot,
                    &values,
                    "UIntRange<18446744073709551616>",
                    "u64",
                )?
                else {
                    bail!("counter comparison requires a UInt64 Counter")
                };
                let counter_number = u64::try_from(counter_number)
                    .map_err(|_| anyhow!("counter value exceeds u64"))?;
                let result = counter_number < threshold_number;
                program.extend([
                    Op::Dup { n: 0 },
                    index,
                    push_native_state(StateValue::Cell(Sp::new(threshold_number.into())), false)?,
                    Op::Lt,
                ]);
                event = Some(bind_context_scalar(
                    plan.reads.get(read_index),
                    instruction_guard,
                    destination,
                    true,
                    Value::Bool(result),
                    env,
                )?);
                read_index += 1;
                Op::Popeq {
                    cached: false,
                    result: result.into(),
                }
            }
            Instruction::Member => Op::Member,
            Instruction::AddImmediate { amount } | Instruction::SubImmediate { amount } => {
                let (slot, keys) = validate_counter_adjustment_path(plan, previous_index.as_ref())?;
                let amount = evaluate_immediate_amount(amount, &env)?;
                if has_written {
                    advance_native_state_prefix(
                        prefix_context,
                        &program,
                        &mut materialized_prefix,
                        mutation_boundary,
                        cost,
                    )?;
                }
                let read_context = if has_written {
                    &prefix_context
                } else {
                    &context
                };
                read_state_cell(
                    plan,
                    read_context,
                    *slot,
                    keys,
                    "UIntRange<18446744073709551616>",
                    "u64",
                )?;
                if matches!(instruction, Instruction::AddImmediate { .. }) {
                    Op::Addi { immediate: amount }
                } else {
                    Op::Subi { immediate: amount }
                }
            }
            Instruction::Insert { n } => {
                has_written = true;
                ensure!(
                    *n != 1 || inserts_named_field(plan, index),
                    "a root write does not start with its slot"
                );
                let levels = LogicalDepth(usize::from(*n)).physical(root_depth)?;
                Op::Ins {
                    cached: false,
                    n: levels.0,
                }
            }
        };
        previous_index = current_index;
        program.push(op);
        activity_schedule.extend(std::iter::repeat_n(None, program.len() - operation_start));
        member_result_pending = matches!(instruction, Instruction::Member);
        if matches!(
            instruction,
            Instruction::Insert { .. }
                | Instruction::NumberedInsert { .. }
                | Instruction::CounterRaiseTo { .. }
                | Instruction::CounterLowerTo { .. }
                | Instruction::MerkleTreeInsertHash { .. }
                | Instruction::MerkleTreeInsertHashIndex { .. }
                | Instruction::MerkleTreeReset { .. }
                | Instruction::MerkleTreeResetHistory { .. }
                | Instruction::ListPushFront { .. }
                | Instruction::ListPopFront { .. }
                | Instruction::ListReset { .. }
                | Instruction::MapRemove { .. }
                | Instruction::MapRemoveRecord { .. }
        ) {
            mutation_boundary = program.len();
        }
        *stored_next_operation += 1;
        *stored_read_index = read_index;
        *stored_materialized_prefix = materialized_prefix;
        *stored_mutation_boundary = mutation_boundary;
        *stored_member_result_pending = member_result_pending;
        *stored_has_written = has_written;
        *stored_previous_index = previous_index;
        Ok(PreparationStep::Operation { index, read: event })
    }

    /// Reject a poisoned or incomplete cursor and return an execution only after the ledger query succeeds.
    pub fn finish(self) -> Result<Execution> {
        ensure!(!self.poisoned, "preparation cursor is poisoned");
        ensure!(self.completed, "preparation cursor is not complete");
        let PreparationCursor {
            plan,
            env,
            context,
            params,
            user_offer,
            program,
            shielded_actions,
            activity_schedule,
            read_index,
            ..
        } = self;
        let cost = &params.cost_model.runtime_cost_model;
        ensure!(
            activity_schedule
                .iter()
                .filter(|entry| entry.is_none())
                .count()
                == program.len(),
            "native activity schedule does not match emitted operations"
        );
        ensure!(read_index == plan.reads.len(), "read schema mismatch");
        let queried = context.query(&program, None, cost).map_err(|_| {
            anyhow!("native state transcript rejected (spent nullifier or state mismatch)")
        })?;
        validate_declared_opaque_bytes_state(&plan, &queried.context.state)?;
        constructor::check_sealed_state(&plan, &context.state, &queried.context.state)?;
        ensure!(plan.returns.len() <= 256, "too many call returns");
        let mut return_values = Vec::with_capacity(plan.returns.len());
        let mut return_names = BTreeSet::new();
        for output in &plan.returns {
            ensure!(
                output.visibility == "public"
                    && !output.name.is_empty()
                    && return_names.insert(output.name.as_str()),
                "invalid call return declaration"
            );
            let ty = ScalarType::parse(&output.ty)?;
            let value = evaluate(&output.expression, &env)?;
            ensure!(value.scalar_type() == ty, "call return type mismatch");
            value.validate()?;
            return_values.push((output.name.clone(), value));
        }
        let grouped_return_fields = validate_return_views_specs(
            &plan.return_views,
            plan.returns.iter().map(|output| {
                (
                    output.name.as_str(),
                    output.ty.as_str(),
                    output.visibility.as_str(),
                )
            }),
        )?;
        let logical_return_views = reconstruct_return_views(&plan.return_views, &return_values)?;
        let output = aligned_call_returns(&return_values)?;
        let randomness = Fr::from(0u64); // Diagnostic checker context. Final transactions need fresh randomness.
        let call_input = aligned_call_inputs(&plan, &env)?;
        let comm =
            onchain_runtime::communication_commitment(call_input.clone(), output, randomness);
        let partition = transaction_shape::split_calls(
            &[PreTranscript {
                context: context.clone(),
                program: program.clone(),
                comm_comm: Some(comm),
            }],
            user_offer.as_ref(),
            &params,
        )
        .context("native transcript partitioning failed")?;
        let (guaranteed, fallible) = partition
            .into_iter()
            .next()
            .ok_or_else(|| anyhow!("missing transcript partition"))?;
        let mut after = context;
        if let Some(t) = &guaranteed {
            after = after
                .run_transcript(t, cost)
                .map_err(|error| anyhow!("{error}").context("guaranteed transcript failed"))?
                .context;
        }
        if let Some(t) = &fallible {
            after = after
                .run_transcript(t, cost)
                .map_err(|error| anyhow!("{error}").context("fallible transcript failed"))?
                .context;
        }
        let mut public_transcript_inputs = Vec::new();
        let mut public_transcript_outputs = Vec::new();
        for op in guaranteed
            .iter()
            .chain(fallible.iter())
            .flat_map(|t| t.program.iter_deref())
        {
            op.field_repr(&mut public_transcript_inputs);
            if let Op::Popeq { result, .. } = op {
                result.value_only_field_repr(&mut public_transcript_outputs);
            }
        }
        let mut private_transcript = Vec::new();
        let call_input_names: BTreeSet<_> = plan.call_inputs.iter().map(String::as_str).collect();
        for input in
            plan.circuit.inputs.iter().filter(|i| {
                i.visibility == "private" && !call_input_names.contains(i.name.as_str())
            })
        {
            match &env[&input.name] {
                Value::Bytes(bytes) if bytes.len() > scalars::MAX_BYTEWISE_INPUT_LENGTH => {
                    aligned_bytes(&env[&input.name])?.value_only_field_repr(&mut private_transcript)
                }
                Value::Bytes(bytes) => {
                    private_transcript.extend(bytes.iter().map(|byte| Fr::from(*byte as u64)))
                }
                Value::OpaqueBytes(_) | Value::BinaryKey(_) => {
                    aligned_opaque_bytes(&env[&input.name])?
                        .value_only_field_repr(&mut private_transcript)
                }
                Value::OpaqueString(_) => aligned_opaque_string(&env[&input.name])?
                    .value_only_field_repr(&mut private_transcript),
                Value::JubjubScalar(value) => {
                    private_transcript.push(jubjub::scalar_native(*value)?)
                }
                Value::JubjubPoint(value) => {
                    private_transcript.extend(jubjub::coordinates(*value)?)
                }
                Value::Foreign(value) => private_transcript.extend(value.encode()?),
                value => aligned(value, "field")?.value_only_field_repr(&mut private_transcript),
            }
        }
        let preimage = ProofPreimage {
            inputs: ValueReprAlignedValue(call_input.clone()).field_vec(),
            private_transcript,
            public_transcript_inputs,
            public_transcript_outputs,
            binding_input: Fr::from(0u64),
            communications_commitment: Some((comm, randomness)),
            key_location: KeyLocation(Cow::Owned(plan.entrypoint.clone())),
            inner_proofs: vec![],
        };
        let failed_assertion = plan
            .circuit
            .diagnostics
            .iter()
            .map_while(|(expr, diagnostic)| {
                Some((evaluate(expr, &env).ok()?.boolean().ok()?, diagnostic))
            })
            .find_map(|(passed, diagnostic)| (!passed).then(|| diagnostic.describe()));
        Ok(Execution {
            failed_assertion,
            shielded_actions,
            program,
            activity_schedule,
            after,
            logs: queried.events,
            guaranteed,
            fallible,
            preimage,
            call_input,
            call_input_header: call_input_header(&plan.circuit.inputs, &plan.call_inputs)?,
            return_values,
            logical_return_views,
            grouped_return_fields,
        })
    }
}
#[cfg(test)]
extern crate self as noctium_runtime;
#[cfg(test)]
#[path = "../tests/common/bundles.rs"]
mod bundles;
#[cfg(all(test, feature = "localnet"))]
#[path = "../tests/common/recorded_receipt.rs"]
mod recorded_receipt;
#[cfg(test)]
#[path = "../tests/common/refusal.rs"]
mod refusal;

/// Check one execution against one circuit and return its activity schedule.
///
/// This does not show that the circuit belongs to the execution's plan. A host obtains
/// both from [`CompilerRecord::load`] or a verified bundle, which compare them first.
pub fn check(execution: &Execution, circuit: &CheckedCircuit) -> Result<Vec<Option<usize>>> {
    let (commitment, randomness) = execution
        .preimage
        .communications_commitment
        .ok_or_else(|| anyhow!("missing call output commitment"))?;
    let circuit_json = serde_json::to_value(circuit)?;
    validate_call_input_header_json(&execution.call_input_header, &circuit_json)?;
    ensure!(
        onchain_runtime::communication_commitment(
            execution.call_input()?,
            execution.call_output()?,
            randomness
        ) == commitment,
        "call arguments or returns differ from the committed communication"
    );
    let active = execution.preimage.check(circuit.as_ir()).map_err(|error| {
        let reason = "native circuit assertion or preimage check failed";
        if error
            .chain()
            .any(|cause| cause.to_string() == "Failed direct assertion")
            && let Some(diagnostic) = &execution.failed_assertion
        {
            return anyhow!(diagnostic.clone()).context(reason);
        }
        anyhow!(reason)
    })?;
    ensure!(
        active == execution.activity_schedule,
        "activity metadata does not match source operation guards"
    );
    ensure!(
        active.iter().filter(|skip| skip.is_none()).count() == execution.program.len(),
        "active activity groups do not match native operations"
    );
    Ok(active)
}

mod jubjub;
mod scalars;
pub use scalars::{MAX_UINT_BITS, ScalarType, canonical_unsigned, max_uint};

pub mod foreign;

mod circuit;
pub use circuit::{CheckedCircuit, load_circuit};
mod compiler_record;
pub use compiler_record::{CompilerRecord, load_files};
pub mod state_layout;

/// Versioned portable artifact manifests.
pub mod artifacts;
/// Keys that this process makes from a circuit.
pub mod circuit_keys;
pub use artifacts::ContractBundleSet;

/// Native private transaction artifact assembly.
pub mod assembly;
/// Bounded replies for an explicit browser transaction host.
pub mod browser_transport;
/// Admission of a deployed caller and callee as one certified pair.
pub mod certified_pair;
pub mod chain_parameters;
mod composition_wire;

/// Scoped host providers and private journal transport.
pub mod host;
/// Pure private-state lifecycle model.
pub mod lifecycle;
pub mod witness;
/// Owned source witness execution, native proof and client handoff.
pub mod witness_execution;

pub use ::zkir;
mod abi_guard;
pub mod aggregates;
pub mod collection_ffi;
pub mod inner_proofs;
pub mod merkle;
pub mod native_ffi;
pub mod profile;
pub mod proof;
// Reply constructors live in explicitly selected native host adapters.
pub mod client;
pub mod control;
pub mod control_ffi;
#[cfg(feature = "localnet")]
pub mod deployment_audit;
pub mod funding;
#[cfg(feature = "localnet")]
pub mod localnet;
#[cfg(feature = "localnet")]
pub mod localnet_ffi;
mod transaction_shape;
mod unshielded_caller;
mod unshielded_mint;

mod native_client;

pub mod constructor;
pub use constructor::construct_state;
mod replay;
#[cfg(feature = "localnet")]
pub use replay::ledger_fields;
pub use replay::replay_state;

#[cfg(test)]
mod counter_bounds_tests;

#[cfg(test)]
mod opaque_bytes_codec_tests {
    use super::*;
    use crate::refusal::refused;
    use ledger::structure::INITIAL_PARAMETERS;
    use serde_json::json;

    fn plan() -> Plan {
        let plan = json!({
            "schemaVersion":2,
            "target":profile::NAME,
            "targetProfile":profile::target_json(),
            "opaqueBytesCodec":"suffix-01-v1",
            "entrypoint":"read",
            "circuit":{"inputs":[],"outputs":[],"sharedBindings":[]},
            "state":[{"name":"bytes","kind":{"cell":"OpaqueBytes"}}],
            "operations":[],"reads":[],
            "constructor":{"parameters":[],"initializers":[]}
        });
        serde_json::from_value(plan).unwrap()
    }

    fn input() -> BTreeMap<String, Json> {
        BTreeMap::from([(
            "bytes".into(),
            json!({"kind":"opaqueBytes","values":[0,255,0]}),
        )])
    }

    fn state_with_marker(marker: bool) -> ChargedState<Db> {
        let cell = StateValue::Cell(Sp::new(
            aligned_opaque_bytes(&Value::OpaqueBytes(vec![0, 255, 0])).unwrap(),
        ));
        let mut slots = vec![cell];
        if marker {
            slots.push(StateValue::Cell(Sp::new(field_value(Fr::from(2u64)))));
        }
        ChargedState::new(StateValue::Array(slots.into_iter().collect()))
    }

    #[test]
    fn codec_marker_rejects_old_plan_and_old_or_wrong_state() {
        let plan = plan();
        let state = create_state(&plan, &input()).unwrap();
        validate_opaque_bytes_state(plan.opaque_bytes_codec.as_deref(), true, 1, &state).unwrap();
        let constructed = construct_state(&plan, &BTreeMap::new()).unwrap();
        validate_opaque_bytes_state(plan.opaque_bytes_codec.as_deref(), true, 1, &constructed)
            .unwrap();
        let mut old_plan = plan.clone();
        old_plan.opaque_bytes_codec = None;
        refused(
            create_state(&old_plan, &input()),
            "opaque byte plan lacks codec marker",
        );
        refused(
            construct_state(&old_plan, &BTreeMap::new()),
            "opaque byte plan lacks codec marker",
        );
        let mut wrong_plan = plan.clone();
        wrong_plan.opaque_bytes_codec = Some("suffix-00-v0".into());
        refused(
            create_state(&wrong_plan, &input()),
            "unsupported opaque byte codec",
        );
        for (marker, reason) in [
            (false, "opaque byte state lacks codec marker"),
            (true, "opaque byte state codec marker mismatch"),
        ] {
            let old_state = state_with_marker(marker);
            refused(
                PreparationCursor::new(
                    &plan,
                    &BTreeMap::new(),
                    &old_state,
                    &INITIAL_PARAMETERS,
                    ContractAddress::default(),
                ),
                reason,
            );
        }
        PreparationCursor::new(
            &plan,
            &BTreeMap::new(),
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
        .unwrap();
    }

    #[test]
    fn input_only_opaque_entrypoint_shares_ordinary_sibling_state() {
        let ordinary_json = json!({
            "schemaVersion":2,
            "target":profile::NAME,
            "targetProfile":profile::target_json(),
            "entrypoint":"ordinary",
            "circuit":{"inputs":[],"outputs":[],"sharedBindings":[]},
            "state":[{"name":"counter","kind":{"cell":"Native"}}],
            "operations":[],"reads":[]
        });
        let ordinary: Plan = serde_json::from_value(ordinary_json.clone()).unwrap();
        let mut typed_json = ordinary_json;
        typed_json["entrypoint"] = json!("typed");
        typed_json["opaqueBytesCodec"] = json!("suffix-01-v1");
        typed_json["circuit"]["inputs"] = json!([{
            "name":"bytes", "type":"OpaqueBytes", "visibility":"private"
        }]);
        let typed: Plan = serde_json::from_value(typed_json).unwrap();
        let config = BTreeMap::from([("counter".into(), json!("0"))]);
        let state = create_state(&ordinary, &config).unwrap();
        assert_eq!(create_state(&typed, &config).unwrap(), state);
        let StateValue::Array(root) = state.get_ref() else {
            panic!("root array")
        };
        assert_eq!(root.len(), 1);
        PreparationCursor::new(
            &ordinary,
            &BTreeMap::new(),
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
        .unwrap();
        PreparationCursor::new(
            &typed,
            &BTreeMap::from([(
                "bytes".into(),
                json!({"kind":"opaqueBytes","values":[0,255,0]}),
            )]),
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
        .unwrap();
    }
}

#[cfg(test)]
mod shared_binding_tests {
    use super::*;
    use crate::refusal::refused;
    use serde_json::json;

    fn mk_plan(circuit: Json) -> Plan {
        let mut plan: Plan = serde_json::from_value(json!({
            "schemaVersion": 2,
            "entrypoint": "sharedBindings",
            "circuit": circuit,
            "state": [],
            "operations": [],
            "reads": []
        }))
        .unwrap();
        plan.target = Some(profile::NAME.into());
        plan.target_profile = Some(profile::target_json());
        plan
    }

    fn reference(name: &str) -> Json {
        json!({"tag":"reference", "name":name})
    }

    fn native(env: &Environment, name: &str) -> Fr {
        let Value::Native(value) = env.get(name).unwrap() else {
            panic!("expected Native circuit value")
        };
        *value
    }

    #[test]
    fn shared_prefix_runs_in_order_and_stays_local() {
        let plan = mk_plan(json!({
            "inputs": [{"name":"x", "type":"Native", "visibility":"public"}],
            "sharedBindings": [
                ["_noctium_shared_0", {"tag":"add", "left":reference("x"), "right":{"tag":"constant", "value":"1"}}],
                ["_noctium_shared_1", {"tag":"add", "left":reference("_noctium_shared_0"), "right":{"tag":"constant", "value":"1"}}]
            ],
            "outputs": [
                {"name":"first", "visibility":"public", "type":"Native", "expression":reference("_noctium_shared_1")},
                {"name":"second", "visibility":"public", "type":"Native", "expression":{"tag":"add", "left":reference("first"), "right":reference("_noctium_shared_0")}}
            ]
        }));
        let env = environment(&plan, &BTreeMap::from([("x".into(), json!("2"))])).unwrap();
        assert_eq!(field_decimal(native(&env, "first")), "4");
        assert_eq!(field_decimal(native(&env, "second")), "7");
        assert!(!env.contains_key("_noctium_shared_0"));
        assert!(!env.contains_key("_noctium_shared_1"));

        let mut wrong_schema = plan;
        wrong_schema.schema_version = 1;
        refused(
            validate_environment_schema(&wrong_schema),
            "unsupported plan schema",
        );
        wrong_schema.schema_version = 2;
        wrong_schema.circuit.shared_bindings.clear();
        refused(
            validate_environment_schema(&wrong_schema),
            "unbound circuit output reference",
        );
    }

    #[test]
    fn shared_prefix_defers_private_inputs_and_rejects_unsafe_shapes() {
        let plan = mk_plan(json!({
            "inputs": [
                {"name":"x", "type":"Native", "visibility":"public"},
                {"name":"later", "type":"Native", "visibility":"private"}
            ],
            "sharedBindings": [["_noctium_shared_0", {"tag":"add", "left":reference("x"), "right":reference("later")}]],
            "outputs": [
                {"name":"throughShared", "visibility":"public", "type":"Native", "expression":reference("_noctium_shared_0")},
                {"name":"direct", "visibility":"public", "type":"Native", "expression":{"tag":"constant", "value":"9"}}
            ]
        }));
        let mut env =
            parse_input_environment(&plan, &BTreeMap::from([("x".into(), json!("2"))]), true)
                .unwrap();
        let deferred = refresh_circuit_outputs(&plan, &mut env).unwrap();
        assert_eq!(deferred.len(), 2);
        assert_eq!(deferred["throughShared"][0].name, "later");
        assert_eq!(deferred["direct"][0].name, "later");
        assert!(!env.contains_key("direct"));
        assert!(!env.contains_key("_noctium_shared_0"));

        env.insert("later".into(), Value::Native(canonical_field("3").unwrap()));
        assert!(refresh_circuit_outputs(&plan, &mut env).unwrap().is_empty());
        assert_eq!(field_decimal(native(&env, "throughShared")), "5");
        assert!(!env.contains_key("_noctium_shared_0"));

        refused(
            serde_json::from_value::<Circuit>(json!({
                "inputs": [], "outputs": [], "sharedBindings": [["_bad"]]
            })),
            "invalid length 1, expected a tuple of size 2",
        );

        let output_dependency = mk_plan(json!({
            "inputs": [],
            "sharedBindings": [["_noctium_shared_0", reference("base")]],
            "outputs": [
                {"name":"base", "visibility":"public", "type":"Native", "expression":{"tag":"constant", "value":"1"}},
                {"name":"derived", "visibility":"public", "type":"Native", "expression":reference("_noctium_shared_0")}
            ]
        }));
        refused(
            environment(&output_dependency, &BTreeMap::new()),
            "shared binding depends on a circuit output",
        );

        let collision = mk_plan(json!({
            "inputs": [{"name":"x", "type":"Native", "visibility":"public"}],
            "sharedBindings": [["x", {"tag":"constant", "value":"1"}]],
            "outputs": []
        }));
        refused(
            environment(&collision, &BTreeMap::from([("x".into(), json!("2"))])),
            "shared binding shadows an existing name",
        );
    }
}

#[cfg(test)]
mod shielded_claim_tests {
    use super::*;
    use crate::refusal::refused;
    use coin_structure::coin::{Commitment, Nullifier};
    use serde_json::json;
    use transient_crypto::curve::Fr;

    const ADDRESS: [u8; 32] = [0; 32];

    fn bytes_json(value: &[u8; 32]) -> Json {
        json!({"kind":"bytes", "values":value.iter().copied().map(u64::from).collect::<Vec<_>>()})
    }

    fn reference(name: &str) -> Json {
        json!({"tag":"reference", "name":name})
    }

    fn raw_shielded_claim_plan(kind: &str, guarded: bool, duplicate: bool) -> Plan {
        let mut inputs = vec![json!({
            "name":"digest", "type":"Bytes<32>", "visibility":"private"
        })];
        if guarded {
            inputs.push(json!({
                "name":"enabled", "type":"Bool", "visibility":"private"
            }));
        }
        let raw_operation = json!({
            "op":"claimShielded", "kind":kind, "digest":reference("digest")
        });
        let operation = if guarded {
            json!({"op":"guarded", "guard":reference("enabled"), "operation":raw_operation})
        } else {
            raw_operation
        };
        let operations = if duplicate {
            vec![operation.clone(), operation]
        } else {
            vec![operation]
        };
        let mut plan: Plan = serde_json::from_value(json!({
            "schemaVersion":2,
            "entrypoint":"rawClaim",
            "circuit":{
                "sharedBindings":[],
                "inputs":inputs,
                "outputs":[]
            },
            "state":[],
            "operations":operations,
            "reads":[]
        }))
        .unwrap();
        plan.target = Some(profile::NAME.into());
        plan.target_profile = Some(profile::target_json());
        plan
    }

    #[test]
    fn raw_shielded_claims_use_the_words_of_the_circuit() {
        for (kind, digest_byte) in [("nullifier", 6), ("receive", 7), ("spend", 8)] {
            let plan = raw_shielded_claim_plan(kind, false, false);
            let state = create_state(&plan, &BTreeMap::new()).unwrap();
            let context = QueryContext::new(state, ContractAddress(HashOutput(ADDRESS)));
            let digest = [digest_byte; 32];
            let inputs = BTreeMap::from([("digest".into(), bytes_json(&digest))]);
            let execution = prepare_with_context(
                &plan,
                &inputs,
                context,
                &ledger::structure::INITIAL_PARAMETERS,
            )
            .unwrap();

            let next = prepare_with_context(
                &plan,
                &inputs,
                QueryContext::new(
                    execution.after.state.clone(),
                    ContractAddress(HashOutput(ADDRESS)),
                ),
                &ledger::structure::INITIAL_PARAMETERS,
            )
            .unwrap();
            assert_eq!(next.after.effects, execution.after.effects);

            // `tests/RawShieldedClaims.lean` pins the same words for the circuit.
            let slot = match kind {
                "nullifier" => 0,
                "receive" => 1,
                "spend" => 2,
                _ => unreachable!(),
            };
            let mut digest_words = vec![];
            AlignedValue::from(HashOutput(digest)).value_only_field_repr(&mut digest_words);
            let word = |value: u64| Fr::from(value);
            let mut expected = [0x40, 0x80, 1, 1, slot, 0x10, 1, 1, 32].map(word).to_vec();
            expected.extend(digest_words);
            expected.extend([0x10, 0x13, 0, 0x32, 0x32, 0x18, 0x60].map(word));
            expected.push(-word(1));
            expected.extend([0xa2, 0x40].map(word));
            let words = |operation: &Op<ResultModeVerify, Db>| {
                let mut words = vec![];
                operation.field_repr(&mut words);
                words
            };
            let groups: Vec<_> = execution.program.iter().map(words).collect();
            assert!(groups.concat().ends_with(&expected), "{kind}");
            let claim = &groups[groups.len() - shielded::CLAIM_FIELD_COUNTS.len()..];
            assert!(
                claim.iter().map(Vec::len).eq(shielded::CLAIM_FIELD_COUNTS),
                "{kind}"
            );

            match kind {
                "nullifier" => assert!(
                    execution
                        .after
                        .effects
                        .claimed_nullifiers
                        .member(&Nullifier(HashOutput(digest)))
                ),
                "receive" => assert!(
                    execution
                        .after
                        .effects
                        .claimed_shielded_receives
                        .member(&Commitment(HashOutput(digest)))
                ),
                "spend" => assert!(
                    execution
                        .after
                        .effects
                        .claimed_shielded_spends
                        .member(&Commitment(HashOutput(digest)))
                ),
                _ => unreachable!(),
            }
        }
    }

    #[test]
    fn raw_shielded_claims_honor_guards_and_refuse_repeated_digests() {
        for (kind, digest_byte) in [("nullifier", 6), ("receive", 7), ("spend", 8)] {
            for (repeated, enabled) in [(false, false), (false, true), (true, false), (true, true)]
            {
                let plan = raw_shielded_claim_plan(kind, true, repeated);
                let state = create_state(&plan, &BTreeMap::new()).unwrap();
                let context = QueryContext::new(state, ContractAddress(HashOutput(ADDRESS)));
                let digest = [digest_byte; 32];
                let inputs = BTreeMap::from([
                    ("digest".into(), bytes_json(&digest)),
                    ("enabled".into(), json!(enabled)),
                ]);
                let result = prepare_with_context(
                    &plan,
                    &inputs,
                    context,
                    &ledger::structure::INITIAL_PARAMETERS,
                );
                if repeated && enabled {
                    refused(
                        result,
                        "native state transcript rejected (spent nullifier or state mismatch)",
                    );
                    continue;
                }

                let execution = result.unwrap();
                if !enabled {
                    // The circuit skips the fields of each group of a claim that does not run.
                    let skipped = shielded::CLAIM_FIELD_COUNTS.map(Some);
                    let schedule = &execution.activity_schedule;
                    assert!(schedule.ends_with(&skipped), "{kind}: {schedule:?}");
                }
                let effects = execution.after.effects;
                let claims = match kind {
                    "nullifier" => effects.claimed_nullifiers.size(),
                    "receive" => effects.claimed_shielded_receives.size(),
                    "spend" => effects.claimed_shielded_spends.size(),
                    _ => unreachable!(),
                };
                assert_eq!(claims, usize::from(enabled));
            }
        }
    }
}

#[cfg(test)]
mod impact_vm_groups;
