//! Native execution of the bounded Noctium plan schema. No process or JavaScript API.
use crate::aggregates::Schema;
use crate::zkir::IrSource;
#[cfg(feature = "zkir-330")]
use crate::zkir::ir::IrMinorVersion;
use anyhow::{Context, Result, anyhow, bail, ensure};
use base_crypto::fab::{
    AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom, ValueSlice,
};
use base_crypto::hash::HashOutput;
use base_crypto::repr::BinaryHashRepr;
use coin_structure::coin::{
    Commitment, Info as ShieldedCoinInfo, Nonce, PublicAddress, PublicKey, QualifiedInfo,
    ShieldedTokenType, TokenType, UnshieldedTokenType, UserAddress,
};
use coin_structure::contract::ContractAddress;
use coin_structure::transfer::{Recipient, SenderEvidence};
use ledger::{
    construct::{PreTranscript, partition_transcripts},
    structure::LedgerParameters,
};
use num_bigint::BigUint;
#[cfg(feature = "zkir-330")]
use midnight_circuits_continuation::hash::poseidon::{
    permutation_cpu, round_skips::PreComputedRoundCPU,
};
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
#[cfg(feature = "zkir-330")]
use std::sync::OnceLock;
use storage::{arena::Sp, db::InMemoryDB, storage::HashMap};
use transient_crypto::{
    curve::{EmbeddedFr, EmbeddedGroupAffine, Fr},
    fab::{AlignedValueExt, AlignmentExt, ValueReprAlignedValue},
    hash::transient_hash,
    merkle_tree::MerkleTree,
    proofs::{KeyLocation, ProofPreimage},
    repr::FieldRepr,
};

pub const LEDGER_REVISION: &str = "a2b30128ca4b660b73a068e29b56b48ede8c9a74";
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
    UInt {
        number: BigUint,
        maximum: BigUint,
    },
    Bytes(Vec<u8>),
    OpaqueBytes(Vec<u8>),
    OpaqueString(String),
    JubjubScalar(EmbeddedFr),
    JubjubPoint(EmbeddedGroupAffine),
    #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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

fn booked_coin_recipient(
    instruction: &Instruction,
    context: &QueryContext<Db>,
    env: &Environment,
) -> Result<Recipient> {
    match instruction {
        Instruction::WriteShieldedCoinCellTo {
            is_contract,
            recipient,
            ..
        }
        | Instruction::InsertShieldedCoinSetTo {
            is_contract,
            recipient,
            ..
        }
        | Instruction::ListPushFrontCoinTo {
            is_contract,
            recipient,
            ..
        } => explicit_shielded_recipient(is_contract, recipient, env),
        Instruction::InsertShieldedCoinMap {
            is_contract,
            recipient,
            ..
        } => explicit_shielded_recipient(is_contract, recipient, env),
        Instruction::WriteShieldedCoinCell { .. }
        | Instruction::InsertShieldedCoinSet { .. }
        | Instruction::ListPushFrontCoin { .. } => {
            Ok(Recipient::Contract(context.address))
        }
        _ => bail!("instruction does not select a booked coin recipient"),
    }
}

fn qualify_booked_coin_for(
    context: &QueryContext<Db>,
    coin: &ShieldedCoinInfo,
    recipient: &Recipient,
) -> Option<QualifiedInfo> {
    context
        .call_context
        .com_indices
        .get(&coin.commitment(recipient))
        .map(|index| coin.qualify(*index))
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

fn aligned(value: &Value, alignment: &str) -> Result<AlignedValue> {
    if let Some(length) = byte_alignment_length(alignment)? {
        let Value::Bytes(bytes) = value else {
            bail!("expected bytes value")
        };
        ensure!(bytes.len() == length, "byte alignment length mismatch");
        return aligned_bytes(value);
    }
    match alignment {
        "compress" => match value {
            Value::OpaqueBytes(_) => aligned_opaque_bytes(value),
            Value::OpaqueString(_) => aligned_opaque_string(value),
            _ => bail!("Compress alignment requires an opaque byte or string value"),
        },
        "field" => match value {
            #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
            Value::Foreign(value) => Ok(aligned_fields(&value.encode()?)),
            _ => Ok(field_value(value.field_encoding()?)),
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
        "u128" => {
            let Value::UInt { number, maximum } = value else {
                bail!("u128 alignment requires UInt128")
            };
            ensure!(
                *maximum == BigUint::from(u128::MAX),
                "u128 alignment requires UInt128"
            );
            let number =
                u128::try_from(number.clone()).map_err(|_| anyhow!("value exceeds u128"))?;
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
    #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
    #[serde(rename = "foreignConstant")]
    ForeignConstant {
        #[serde(rename = "type")]
        ty: String,
        encoding: Vec<String>,
    },
    #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
    #[serde(rename = "foreignUnary")]
    ForeignUnary {
        operation: String,
        value: Box<Expr>,
    },
    #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
    #[serde(rename = "foreignBinary")]
    ForeignBinary {
        operation: String,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
    #[serde(rename = "foreignToBytes")]
    ForeignToBytes {
        value: Box<Expr>,
    },
    #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
    #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
    #[cfg(feature = "zkir-330")]
    #[serde(rename = "poseidonPermutationV1Lane")]
    PoseidonPermutationV1Lane {
        lane: usize,
        inputs: Vec<Expr>,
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
    ensure!(actual_maximum == maximum, "FAB unsigned field type mismatch");
    ensure!(number <= maximum, "FAB unsigned field outside declared type");
    let length = usize::try_from(maximum.bits().div_ceil(8).max(1))?;
    let bytes = ValueAtom(number.to_bytes_le()).normalize();
    AlignedValue::new(
        FabValue(vec![bytes]),
        Alignment::singleton(AlignmentAtom::Bytes {
            length: u32::try_from(length)?,
        }),
    )
    .ok_or_else(|| anyhow!("invalid FAB unsigned alignment"))
}

#[derive(Clone, Copy)]
enum FabCurveAlignment {
    Field,
    Bytes(usize),
}

fn fab_curve_alignments(ty: &ScalarType) -> Result<Vec<FabCurveAlignment>> {
    use FabCurveAlignment::{Bytes, Field};

    Ok(match ty {
        ScalarType::JubjubScalar => vec![Field],
        ScalarType::JubjubPoint => vec![Field, Field],
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
        ScalarType::Foreign(ty) => {
            use crate::foreign::{ForeignFamily, ForeignRole};
            match (ty.family(), ty.role()) {
                (_, ForeignRole::Base) => vec![Bytes(24), Bytes(8)],
                (ForeignFamily::Curve25519, ForeignRole::Scalar) => vec![Bytes(26), Bytes(7)],
                (_, ForeignRole::Scalar) => vec![Bytes(24), Bytes(8)],
                (ForeignFamily::Curve25519, ForeignRole::Point) => {
                    vec![Bytes(24), Bytes(8), Bytes(24), Bytes(8)]
                }
                (_, ForeignRole::Point) => vec![Bytes(24), Bytes(8), Bytes(24), Bytes(8), Field],
            }
        }
        _ => bail!("unsupported FAB curve alignment"),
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

fn aligned_fab_curve(value: &Value, expected: &ScalarType) -> Result<AlignedValue> {
    value.validate()?;
    ensure!(
        value.scalar_type() == *expected,
        "FAB curve value type differs from schema"
    );
    let fields = typed_scalar_fields(value)?;
    let alignments = fab_curve_alignments(expected)?;
    ensure!(
        fields.len() == alignments.len(),
        "FAB curve alignment field count differs from native encoding"
    );
    let parts = fields
        .into_iter()
        .zip(alignments)
        .map(|(field, alignment)| match alignment {
            FabCurveAlignment::Field => Ok(field_value(field)),
            FabCurveAlignment::Bytes(width) => aligned_fab_curve_bytes(field, width),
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
                    aligned_fab_curve(&value, &actual)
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
    let payload = aligned_fab_commit_payload(
        schema_json,
        values,
        env,
        aggregates::MAX_FAB_OPERANDS - 2,
    )?;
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
    let payload = aligned_fab_commit_payload(
        schema_json,
        values,
        env,
        MAX_TRANSIENT_HASH_FIELDS - 1,
    )?;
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
        )?,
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
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
        Expr::ForeignUnary { operation, value } => {
            let Value::Foreign(value) = evaluate(value, env)? else {
                bail!("foreign unary operation requires a foreign value")
            };
            Value::Foreign(value.unary(foreign::ForeignUnaryOp::parse(operation)?)?)
        }
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
        Expr::ForeignToBytes { value } => {
            let Value::Foreign(value) = evaluate(value, env)? else {
                bail!("foreign ToBytes requires a foreign value")
            };
            Value::Bytes(value.to_bytes()?)
        }
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
                    TransientHashOperand::OpaqueProjection(OpaqueProjection::OpaqueProjection {
                        value,
                    }) => {
                        let value = evaluate(value, env)?;
                        let aligned = match &value {
                            Value::OpaqueBytes(_) => aligned_opaque_bytes(&value)?,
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
        #[cfg(feature = "zkir-330")]
        Expr::PoseidonPermutationV1Lane { lane, inputs } => {
            ensure!(*lane < 3 && inputs.len() == 3, "invalid Poseidon permutation lane");
            let fields = inputs
                .iter()
                .map(|input| {
                    let value = evaluate(input, env)?;
                    ensure!(
                        value.scalar_type() == ScalarType::Native,
                        "Poseidon permutation requires Native inputs"
                    );
                    value.field()
                })
                .collect::<Result<Vec<_>>>()?;
            let mut state = [fields[0].0, fields[1].0, fields[2].0];
            static ROUNDS: OnceLock<PreComputedRoundCPU<transient_crypto::curve::outer::Scalar>> =
                OnceLock::new();
            permutation_cpu(ROUNDS.get_or_init(PreComputedRoundCPU::init), &mut state);
            Value::Native(Fr(state[*lane]))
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
        Expr::Sha512 { length, value } => {
            Value::Bytes(
                sha2::Sha512::digest(evaluated_operation_bytes(value, *length, env)?).to_vec(),
            )
        }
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
        Expr::Keccak256 { length, value } => {
            Value::Bytes(
                sha3::Keccak256::digest(evaluated_operation_bytes(value, *length, env)?).to_vec(),
            )
        }
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
        #[cfg(not(any(feature = "zkir-321", feature = "zkir-330")))]
        Expr::Keccak256Secp256k1Point { .. } => {
            bail!("keccak256Secp256k1Point requires the ZKIR 3.2.1 runtime")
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
    pub target: Option<String>,
    #[serde(default)]
    pub target_profile: Option<Json>,
    #[serde(default)]
    pub opaque_bytes_codec: Option<String>,
    #[serde(default)]
    pub paged_opaque: Vec<PagedOpaqueBinding>,
    #[serde(default)]
    pub paged_opaque_v2: Vec<PagedOpaqueV2Binding>,
    #[serde(default)]
    pub publish_paged_opaque: Option<String>,
    #[serde(default)]
    pub native_relation: Option<Json>,
    pub schema_version: u32,
    pub entrypoint: String,
    pub circuit: Circuit,
    pub state: Vec<StateDecl>,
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

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PagedOpaqueBinding {
    pub root: String,
    pub pages: String,
    pub marker: String,
    pub layout: String,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PagedOpaqueV2Binding {
    pub root: String,
    pub pages: String,
    pub marker: String,
    pub owner: String,
    pub owner_is_contract: String,
    pub session: String,
    pub cursor: String,
    pub logical_length: String,
    pub lane0: String,
    pub lane1: String,
    pub lane2: String,
    pub pending_rate_present: String,
    pub pending_rate_field: String,
    pub raw_carry: String,
    pub carry_length: String,
    pub expected_root: String,
    pub layout: String,
}

impl PagedOpaqueV2Binding {
    pub(crate) fn state_names(&self) -> [&str; 16] {
        [
            &self.root,
            &self.pages,
            &self.marker,
            &self.owner,
            &self.owner_is_contract,
            &self.session,
            &self.cursor,
            &self.logical_length,
            &self.lane0,
            &self.lane1,
            &self.lane2,
            &self.pending_rate_present,
            &self.pending_rate_field,
            &self.raw_carry,
            &self.carry_length,
            &self.expected_root,
        ]
    }
}

pub(crate) const OPAQUE_BYTES_CODEC: &str = "suffix-01-v1";
#[cfg(not(feature = "zkir-330"))]
const OPAQUE_BYTES_STATE_MARKER: u64 = 0x4e4f435449554d01;

#[cfg(not(feature = "zkir-330"))]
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
    ensure!(marker == Some(OPAQUE_BYTES_CODEC), "unsupported opaque byte codec");
    let StateValue::Array(root) = state.get_ref() else {
        bail!("opaque byte state requires a root array")
    };
    if !stored {
        ensure!(root.len() == declared_slots, "opaque byte input-only state shape mismatch");
        return Ok(());
    }
    ensure!(declared_slots < 16, "opaque byte state exceeds native root limit");
    ensure!(root.len() == declared_slots + 1, "opaque byte state lacks codec marker");
    #[cfg(feature = "zkir-330")]
    return opaque_paged::validate_sidecar(state, declared_slots);
    #[cfg(not(feature = "zkir-330"))]
    {
        ensure!(root.get(declared_slots) == Some(&opaque_bytes_marker_cell()),
            "opaque byte state codec marker mismatch");
        Ok(())
    }
}

/// Validate OpaqueBytes state through the Plan that selected its layout.
/// The V2 no-sidecar shape is admitted only after strict metadata validation.
pub(crate) fn validate_declared_opaque_bytes_state(
    plan: &Plan,
    state: &ChargedState<Db>,
) -> Result<()> {
    validate_opaque_bytes_codec(plan)?;
    if !plan.paged_opaque_v2.is_empty() {
        #[cfg(feature = "zkir-330")]
        {
            ensure!(plan.state.len() == 16, "paged OpaqueBytes V2 requires 16 state slots");
            let StateValue::Array(root) = state.get_ref() else {
                bail!("paged OpaqueBytes V2 state requires a root array")
            };
            ensure!(root.len() == plan.state.len(),
                "paged OpaqueBytes V2 state must not include a V1 sidecar");
            return opaque_paged::validate_declared_state(plan, state);
        }
        #[cfg(not(feature = "zkir-330"))]
        bail!("paged OpaqueBytes V2 requires target 330");
    }
    validate_opaque_bytes_state(
        plan.opaque_bytes_codec.as_deref(),
        stored_opaque_bytes(&plan.state),
        plan.state.len(),
        state,
    )?;
    #[cfg(feature = "zkir-330")]
    opaque_paged::validate_declared_state(plan, state)?;
    Ok(())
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
    ensure!(marker.is_none_or(|value| value == OPAQUE_BYTES_CODEC), "unsupported opaque byte codec");
    ensure!(!uses || marker == Some(OPAQUE_BYTES_CODEC), "opaque byte plan lacks codec marker");
    Ok(())
}

pub(crate) fn validate_opaque_bytes_codec(plan: &Plan) -> Result<()> {
    let uses = stored_opaque_bytes(&plan.state)
        || plan.circuit.inputs.iter().any(|input| input.ty == "OpaqueBytes")
        || plan.circuit.outputs.iter().any(|output| output.ty == "OpaqueBytes")
        || plan.reads.iter().any(|read| {
            read.ty == "OpaqueBytes" || read.schema.as_ref().is_some_and(json_uses_opaque_bytes)
        })
        || plan.returns.iter().any(|output| output.ty == "OpaqueBytes")
        || plan.return_views.iter().any(|view| json_uses_opaque_bytes(&view.schema));
    validate_opaque_bytes_codec_marker(plan.opaque_bytes_codec.as_deref(), uses)?;
    ensure!(uses == plan.opaque_bytes_codec.is_some(), "opaque byte codec marker mismatch");
    #[cfg(feature = "zkir-330")]
    opaque_paged::validate_declared_plan(plan)?;
    #[cfg(not(feature = "zkir-330"))]
    ensure!(plan.paged_opaque.is_empty() && plan.publish_paged_opaque.is_none()
        && plan.paged_opaque_v2.is_empty() && plan.native_relation.is_none(),
        "paged OpaqueBytes requires target 330");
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
    pub inputs: Vec<Input>,
    #[serde(default, rename = "sharedBindings")]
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
    #[serde(default, rename = "cellAlignment")]
    pub cell_alignment: Option<String>,
}

const U128_CELL_TYPE: &str = "UIntRange<340282366920938463463374607431768211456>";

fn declared_cell_alignment(declaration: &StateDecl) -> Result<Option<&'static str>> {
    match declaration.cell_alignment.as_deref() {
        None => Ok(None),
        Some("u128") => {
            ensure!(
                declaration.kind.as_object().is_some_and(|kind| kind.len() == 1)
                    && declaration.kind.get("cell").and_then(Json::as_str)
                        == Some(U128_CELL_TYPE),
                "u128 cellAlignment requires an ordinary UInt128 Cell"
            );
            Ok(Some("u128"))
        }
        Some(_) => bail!("unsupported cellAlignment"),
    }
}

fn validate_plan_cell_alignments(plan: &Plan) -> Result<()> {
    for declaration in &plan.state {
        declared_cell_alignment(declaration)?;
    }
    Ok(())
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
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PathPart {
    pub alignment: String,
    pub expression: Expr,
}

/// Scalar keys retain the bare expression wire format. A record carries
/// the same schema and component expressions as an ordinary record Map key.
#[derive(Clone, Debug, Deserialize)]
#[serde(untagged, deny_unknown_fields)]
pub enum BookedCoinMapKey {
    Scalar(Expr),
    Record {
        alignment: String,
        schema: Json,
        expressions: Vec<Expr>,
    },
}

impl BookedCoinMapKey {
    fn expressions(&self) -> &[Expr] {
        match self {
            Self::Scalar(expression) => std::slice::from_ref(expression),
            Self::Record { expressions, .. } => expressions,
        }
    }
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
        key: Option<Expr>,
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
    #[serde(rename = "listPushFrontCoin", rename_all = "camelCase")]
    ListPushFrontCoin {
        slot: u32,
        keys: Vec<PathPart>,
        schema: Json,
        nonce: Expr,
        color: Expr,
        amount: Expr,
        commitment: Expr,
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
        mt_index: Expr,
        immediate: bool,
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
    #[serde(rename = "receiveShieldedToMap", rename_all = "camelCase")]
    ReceiveShieldedToMap {
        slot: u32,
        #[serde(default)]
        keys: Vec<PathPart>,
        nonce: Expr,
        color: Expr,
        amount: Expr,
        commitment: Expr,
    },
    #[serde(rename = "insertShieldedCoinMap", rename_all = "camelCase")]
    InsertShieldedCoinMap {
        slot: u32,
        #[serde(default)]
        keys: Vec<PathPart>,
        key: BookedCoinMapKey,
        nonce: Expr,
        color: Expr,
        amount: Expr,
        is_contract: Expr,
        recipient: Expr,
        commitment: Expr,
    },
    #[serde(rename = "writeShieldedCoinCell", rename_all = "camelCase")]
    WriteShieldedCoinCell {
        slot: u32,
        nonce: Expr,
        color: Expr,
        amount: Expr,
        commitment: Expr,
    },
    #[serde(rename = "writeShieldedCoinCellTo", rename_all = "camelCase")]
    WriteShieldedCoinCellTo {
        slot: u32,
        nonce: Expr,
        color: Expr,
        amount: Expr,
        is_contract: Expr,
        recipient: Expr,
        commitment: Expr,
    },
    #[serde(rename = "insertShieldedCoinSet", rename_all = "camelCase")]
    InsertShieldedCoinSet {
        slot: u32,
        #[serde(default)]
        keys: Vec<PathPart>,
        nonce: Expr,
        color: Expr,
        amount: Expr,
        commitment: Expr,
    },
    #[serde(rename = "insertShieldedCoinSetTo", rename_all = "camelCase")]
    InsertShieldedCoinSetTo {
        slot: u32,
        #[serde(default)]
        keys: Vec<PathPart>,
        nonce: Expr,
        color: Expr,
        amount: Expr,
        is_contract: Expr,
        recipient: Expr,
        commitment: Expr,
    },
    #[serde(rename = "listPushFrontCoinTo", rename_all = "camelCase")]
    ListPushFrontCoinTo {
        slot: u32,
        keys: Vec<PathPart>,
        schema: Json,
        nonce: Expr,
        color: Expr,
        amount: Expr,
        is_contract: Expr,
        recipient: Expr,
        commitment: Expr,
    },
    #[serde(rename = "spendShieldedFromMap", rename_all = "camelCase")]
    SpendShieldedFromMap {
        nonce: Expr,
        color: Expr,
        amount: Expr,
        recipient: Expr,
        nullifier: Expr,
        #[serde(rename = "outputCommitment")]
        output_commitment: Expr,
    },
    #[serde(rename = "sendShieldedFromMap", rename_all = "camelCase")]
    SendShieldedFromMap {
        nonce: Expr,
        color: Expr,
        #[serde(rename = "inputAmount")]
        input_amount: Expr,
        #[serde(rename = "sendAmount")]
        send_amount: Expr,
        recipient: Expr,
        #[serde(default)]
        recipient_is_contract: bool,
        nullifier: Expr,
        #[serde(rename = "outputCommitment")]
        output_commitment: Expr,
        #[serde(rename = "changeCommitment")]
        change_commitment: Expr,
    },
    #[serde(rename = "mergeShieldedFromMap", rename_all = "camelCase")]
    MergeShieldedFromMap {
        nonce_a: Expr,
        color_a: Expr,
        amount_a: Expr,
        nonce_b: Expr,
        color_b: Expr,
        amount_b: Expr,
        #[serde(rename = "outputNonce")]
        output_nonce: Expr,
        #[serde(rename = "outputColor")]
        output_color: Expr,
        #[serde(rename = "outputAmount")]
        output_amount: Expr,
        #[serde(rename = "nullifierA")]
        nullifier_a: Expr,
        #[serde(rename = "nullifierB")]
        nullifier_b: Expr,
        #[serde(rename = "outputCommitment")]
        output_commitment: Expr,
        #[serde(default, rename = "stagedCommitment")]
        staged_commitment: Option<Expr>,
    },
    #[serde(rename = "relayShieldedImmediate", rename_all = "camelCase")]
    RelayShieldedImmediate {
        nonce: Expr,
        color: Expr,
        amount: Expr,
        recipient: Expr,
        #[serde(rename = "inputCommitment")]
        input_commitment: Expr,
        nullifier: Expr,
        #[serde(rename = "outputCommitment")]
        output_commitment: Expr,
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

fn path_field_count(plan: &Plan, slot: u32, keys: &[PathPart]) -> Result<usize> {
    let types = map_path_key_types(plan, slot, keys.len())?;
    let mut fields = 4;
    for (part, ty) in keys.iter().zip(types) {
        ensure!(
            part.alignment == key_alignment(&ty).as_ref(),
            "map path key alignment mismatch"
        );
        fields += ledger_key_aligned_field_count(&ty);
    }
    Ok(fields)
}

fn deep_booked_coin_map_field_counts(
    plan: &Plan,
    slot: u32,
    parents: &[PathPart],
    key_fields: usize,
) -> Result<Vec<usize>> {
    let mut counts = vec![1, 6, 5, 11, 1, 2];

    // Qualify the booked coin, then insert it into the selected leaf Map.
    counts.extend([
        1,
        path_field_count(plan, slot, parents)?,
        key_fields,
        1,
        1,
        1,
    ]);

    append_deep_booked_coin_rebuild_field_counts(&mut counts, plan, slot, parents)?;
    Ok(counts)
}

fn append_deep_booked_coin_rebuild_field_counts(
    counts: &mut Vec<usize>,
    plan: &Plan,
    slot: u32,
    parents: &[PathPart],
) -> Result<()> {
    // Rebuild each parent from the leaf toward the root. Prefix length one
    // selects the state slot's root Map and inserts parent[0].
    let types = map_path_key_types(plan, slot, parents.len())?;
    for prefix_len in (1..=parents.len()).rev() {
        counts.extend([
            1,
            path_field_count(plan, slot, &parents[..prefix_len - 1])?,
            2 + ledger_key_aligned_field_count(&types[prefix_len - 1]),
            1,
            1,
            1,
        ]);
    }

    // Insert the rebuilt root Map back into the state array.
    counts.extend([5, 1, 1]);
    Ok(())
}

fn deep_booked_coin_set_field_counts(
    plan: &Plan,
    slot: u32,
    parents: &[PathPart],
) -> Result<Vec<usize>> {
    let mut counts = vec![
        1,
        6,
        5,
        11,
        1,
        2,
        1,
        path_field_count(plan, slot, parents)?,
        1,
        2,
        1,
    ];
    append_deep_booked_coin_rebuild_field_counts(&mut counts, plan, slot, parents)?;
    Ok(counts)
}

fn counter_path_field_count(plan: &Plan, slot: u32, keys: &[PathPart]) -> Result<usize> {
    let fields = path_field_count(plan, slot, keys)?;
    ensure!(
        tree_schema_at_path(plan, slot, keys.len())?.get("counter") == Some(&Json::Bool(true)),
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
        tree_schema_at_path(plan, *slot, keys.len())?.get("counter") == Some(&Json::Bool(true)),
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
    reject_jubjub_map_key(&ty)?;
    ensure!(
        !matches!(&ty, ScalarType::OpaqueBytes) && ty != ScalarType::OpaqueString,
        "only fixed-width byte map keys are supported"
    );
    Ok(ty)
}

fn booked_scalar_key_type(key: &Json) -> Result<ScalarType> {
    match key.as_str() {
        Some("OpaqueBytes") => Ok(ScalarType::OpaqueBytes),
        Some("OpaqueString") => Ok(ScalarType::OpaqueString),
        _ => ledger_key_type(key),
    }
}

// Compress keys are admitted here only on paths to booked collections.
// Other Maps retain their existing key restrictions.
fn tree_map_key_type(parts: &[Json]) -> Result<ScalarType> {
    if matches!(parts[0].as_str(), Some("OpaqueBytes" | "OpaqueString")) {
        let mut leaf = &parts[1];
        while let Some(inner) = leaf
            .get("map")
            .and_then(Json::as_array)
            .filter(|p| p.len() == 2)
        {
            leaf = &inner[1];
        }
        let element = leaf.get("list").or_else(|| leaf.get("set")).unwrap_or(leaf);
        if element
            .get("composite")
            .is_some_and(is_shielded_coin_record_schema)
        {
            return booked_scalar_key_type(&parts[0]);
        }
    }
    ledger_key_type(&parts[0])
}

fn ledger_key_aligned_field_count(ty: &ScalarType) -> usize {
    match ty {
        ScalarType::Bytes32 => 4,
        ScalarType::Bytes(length) => 2 + length.div_ceil(31),
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
        | ScalarType::OpaqueString => {
            ensure!(value.scalar_type() == *ty, "map key type mismatch");
        }
        _ => {}
    }
    #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
    if matches!(ty, ScalarType::Foreign(_)) || matches!(value, Value::Foreign(_)) {
        ensure!(value.scalar_type() == *ty, "map key type mismatch");
    }
    Ok(())
}

#[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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

#[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
fn validate_foreign_key_pushes(plan: &Plan) -> Result<()> {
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
        Instruction::ReceiveShieldedToMap { slot, keys, .. } => {
            shielded_receive_to_map_field_counts(plan, *slot, keys)?
        }
        Instruction::InsertShieldedCoinMap { slot, keys, key, .. } => {
            let (path_fields, layout) = booked_coin_map_layout(plan, *slot, keys, key)?;
            let key_fields = layout.push_width();
            if keys.len() <= 5 {
                vec![path_fields, key_fields, 1, 6, 5, 11, 1, 2, 1, 1]
            } else {
                deep_booked_coin_map_field_counts(plan, *slot, keys, key_fields)?
            }
        }
        Instruction::WriteShieldedCoinCell { .. } => WRITE_SHIELDED_COIN_CELL_FIELD_COUNTS.to_vec(),
        Instruction::WriteShieldedCoinCellTo { .. } => {
            WRITE_SHIELDED_COIN_CELL_FIELD_COUNTS.to_vec()
        }
        Instruction::ListPushFrontCoin { .. } => {
            bail!("qualified coin List push must be unguarded")
        }
        Instruction::ListPushFrontCoinTo { .. } => {
            bail!("qualified coin List push must be unguarded")
        }
        Instruction::InsertShieldedCoinSet { slot, keys, .. }
        | Instruction::InsertShieldedCoinSetTo { slot, keys, .. } => {
            shielded_coin_set_field_counts(plan, *slot, keys)?
        }
        Instruction::SpendShieldedFromMap { .. } => SPEND_SHIELDED_FROM_MAP_FIELD_COUNTS.to_vec(),
        Instruction::SendShieldedFromMap { .. } => SEND_SHIELDED_FROM_MAP_FIELD_COUNTS.to_vec(),
        Instruction::MergeShieldedFromMap { staged_commitment, .. } => {
            let mut counts = MERGE_SHIELDED_FROM_MAP_FIELD_COUNTS.to_vec();
            if staged_commitment.is_some() {
                counts.extend_from_slice(&[1, 4, 6, 2, 1, 1]);
            }
            counts
        }
        Instruction::RelayShieldedImmediate { .. } => {
            RELAY_SHIELDED_IMMEDIATE_FIELD_COUNTS.to_vec()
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
            if let Some((_, parents)) = keys.split_last() {
                let full = path_field_count(plan, *slot, keys)?;
                let parent = path_field_count(plan, *slot, parents)?;
                // The final key is a Push, with two more header fields than a path key.
                vec![parent, full - parent + 2, default_fields, 1]
            } else {
                vec![5, default_fields, 1]
            }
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
            vec![path_field_count(plan, *slot, keys)?, 1, 4, 1, 4, 1]
        }
        Instruction::MapRemove { slot, keys } => {
            let (_, parents) = keys
                .split_last()
                .ok_or_else(|| anyhow!("map removal requires a key"))?;
            let full = path_field_count(plan, *slot, keys)?;
            let parent = path_field_count(plan, *slot, parents)?;
            vec![parent, 2 + full - parent, 1, 1]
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
            let record = checked_typed_record_schema(schema)?;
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
            if let Some((_, parents)) = keys.split_last() {
                let full = path_field_count(plan, *slot, keys)?;
                let parent = path_field_count(plan, *slot, parents)?;
                vec![parent, 2 + full - parent, 8, 1]
            } else {
                vec![5, 8, 1]
            }
        }
        Instruction::ClaimContractCall { .. } => vec![1, 4, 1, 1, 11, 2, 2, 1, 1],
        Instruction::ClaimShielded { .. }
        | Instruction::ReceiveShielded { .. }
        | Instruction::SpendShieldedInput { .. }
        | Instruction::OutputShielded { .. } => vec![1, 4, 6, 2, 1, 1],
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
            "field" | "bit" | "u64" | "u128" | "compress" => Ok(1),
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
        | Instruction::OutputShielded { .. } => 15,
        Instruction::ReceiveShieldedToMap { .. } => {
            bail!("shielded receive must be unguarded")
        }
        Instruction::InsertShieldedCoinMap { .. } => {
            bail!("shielded coin Map insertion must be unguarded")
        }
        Instruction::WriteShieldedCoinCell { .. } => {
            bail!("shielded coin Cell write must be unguarded")
        }
        Instruction::WriteShieldedCoinCellTo { .. } => {
            bail!("shielded coin Cell write must be unguarded")
        }
        Instruction::ListPushFrontCoin { .. } => {
            bail!("qualified coin List push must be unguarded")
        }
        Instruction::ListPushFrontCoinTo { .. } => {
            bail!("qualified coin List push must be unguarded")
        }
        Instruction::InsertShieldedCoinSet { .. } => {
            bail!("shielded coin Set insertion must be unguarded")
        }
        Instruction::InsertShieldedCoinSetTo { .. } => {
            bail!("shielded coin Set insertion must be unguarded")
        }
        Instruction::SpendShieldedFromMap { .. } => {
            bail!("shielded spend must be unguarded")
        }
        Instruction::SendShieldedFromMap { .. } => {
            bail!("shielded send must be unguarded")
        }
        Instruction::MergeShieldedFromMap { .. } => {
            bail!("shielded merge must be unguarded")
        }
        Instruction::RelayShieldedImmediate { .. } => {
            bail!("immediate shielded relay must be unguarded")
        }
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
        Instruction::CounterLessThan { .. } => {
            impact_field_counts(instruction, plan)?.into_iter().sum()
        }
        Instruction::EmitEvent { .. } => impact_field_counts(instruction, plan)?.into_iter().sum(),
        Instruction::Dup
        | Instruction::Checkpoint
        | Instruction::Member
        | Instruction::Insert { .. }
        | Instruction::New => 1,
        Instruction::Index { key: None, .. } => 4,
        Instruction::Index {
            slot, key: Some(_), ..
        } => {
            let key_type = map_key_type(plan, *slot)?;
            4 + ledger_key_aligned_field_count(&key_type)
        }
        Instruction::IndexPath { slot, keys, .. } => path_field_count(plan, *slot, keys)?,
        Instruction::IndexRecordPath {
            slot,
            schema,
            expressions,
            keys,
        } => {
            let record = checked_typed_record_schema(schema)?;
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
                    checked_typed_record_schema(schema)?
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
const RECEIVE_SHIELDED_TO_MAP_FIELD_COUNTS: [usize; 16] =
    [1, 4, 6, 2, 1, 1, 4, 6, 1, 6, 5, 11, 1, 2, 1, 1];
const WRITE_SHIELDED_COIN_CELL_FIELD_COUNTS: [usize; 8] = [5, 1, 6, 5, 11, 1, 2, 1];
const INSERT_SHIELDED_COIN_SET_FIELD_COUNTS: [usize; 10] = [4, 1, 6, 5, 11, 1, 2, 2, 1, 1];
const SPEND_SHIELDED_FROM_MAP_FIELD_COUNTS: [usize; 12] = [1, 4, 6, 2, 1, 1, 1, 4, 6, 2, 1, 1];
const SEND_SHIELDED_FROM_MAP_FIELD_COUNTS: [usize; 18] =
    [1, 4, 6, 2, 1, 1, 1, 4, 6, 2, 1, 1, 1, 4, 6, 2, 1, 1];
const MERGE_SHIELDED_FROM_MAP_FIELD_COUNTS: [usize; 18] =
    [1, 4, 6, 2, 1, 1, 1, 4, 6, 2, 1, 1, 1, 4, 6, 2, 1, 1];
const RELAY_SHIELDED_IMMEDIATE_FIELD_COUNTS: [usize; 18] =
    [1, 4, 6, 2, 1, 1, 1, 4, 6, 2, 1, 1, 1, 4, 6, 2, 1, 1];

fn shielded_coin_set_field_counts(plan: &Plan, slot: u32, keys: &[PathPart]) -> Result<Vec<usize>> {
    validate_shielded_coin_set(plan, slot, keys)?;
    if keys.len() > 5 {
        return deep_booked_coin_set_field_counts(plan, slot, keys);
    }
    let mut counts = INSERT_SHIELDED_COIN_SET_FIELD_COUNTS.to_vec();
    counts[0] = path_field_count(plan, slot, keys)?;
    Ok(counts)
}

fn token_accumulation_fields(key_push: usize) -> [usize; 16] {
    [1, 4, key_push, 1, 1, 1, 5, 1, 1, 2, 1, 1, 2, 1, 1, 1]
}

fn reject_unqualified_foreign_storage(ty: &ScalarType) -> Result<()> {
    #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
    ensure!(
        !matches!(ty, ScalarType::Foreign(_)),
        "foreign ledger storage is unsupported"
    );
    #[cfg(not(any(feature = "zkir-321", feature = "zkir-330")))]
    let _ = ty;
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

fn validate_cell_alignment_access(
    plan: &Plan,
    path: Option<(u32, usize)>,
    ty: &ScalarType,
    alignment: &str,
) -> Result<()> {
    let Some((slot, depth)) = path else {
        ensure!(
            alignment != "u128",
            "u128 alignment requires a root Cell path"
        );
        return Ok(());
    };
    let declaration = plan
        .state
        .get(slot as usize)
        .ok_or_else(|| anyhow!("state slot out of range"))?;
    if declaration.cell_alignment.is_none() && alignment != "u128" {
        return Ok(());
    }
    match declared_cell_alignment(declaration)? {
        Some("u128") => ensure!(
            depth == 0
                && *ty == ScalarType::UInt(BigUint::from(u128::MAX))
                && alignment == "u128",
            "u128 Cell access differs from its declared type or alignment"
        ),
        None => ensure!(
            alignment != "u128",
            "u128 alignment requires cellAlignment metadata"
        ),
        Some(_) => bail!("unsupported cellAlignment"),
    }
    Ok(())
}

fn static_state_path_before(
    plan: &Plan,
    operation_index: usize,
    guard: Option<&Expr>,
) -> Result<Option<(u32, usize)>> {
    let Some(previous) = operation_index
        .checked_sub(1)
        .and_then(|index| plan.operations.get(index))
    else {
        return Ok(None);
    };
    let (previous, previous_guard) = unguarded_operation(previous);
    if previous_guard != guard {
        return Ok(None);
    }
    match previous {
        Instruction::Index {
            slot,
            push_path: false,
            key,
        } => Ok(Some((*slot, if key.is_some() { 1 } else { 0 }))),
        Instruction::IndexPath {
            slot,
            push_path: false,
            keys,
        } => Ok(Some((*slot, keys.len()))),
        _ => Ok(None),
    }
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
    if alignment != "field" {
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

fn reject_jubjub_map_key(ty: &ScalarType) -> Result<()> {
    ensure!(
        !matches!(ty, ScalarType::JubjubScalar | ScalarType::JubjubPoint),
        "Jubjub ledger values cannot be map keys"
    );
    Ok(())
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
            types.push(tree_map_key_type(parts)?);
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
                ty != ScalarType::OpaqueString
                    || depth == 0
                    || (depth <= 2 && bytes32_parents),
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
        if is_shielded_coin_record_schema(schema) {
            return Ok(());
        }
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
            if is_shielded_coin_record_schema(record) {
                checked_record_schema(record)?;
            } else {
                ensure!(
                    depth + 1 < 16,
                    "record Set path exceeds native insertion depth"
                );
                checked_typed_record_schema(record)?;
            }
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
            if is_shielded_coin_record_schema(value_record) {
                // Cached rebuilds avoid the ordinary record insertion's depth limit.
                ensure!(
                    depth <= 14,
                    "shielded coin Map parent path exceeds native indexed path limit"
                );
                checked_typed_record_schema(record)?;
                return Ok(());
            }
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
        checked_typed_record_schema(record)?;
        return validate_tree_schema(&parts[1], depth + 1, false);
    }
    let key_type = tree_map_key_type(parts)?;
    validate_tree_schema(
        &parts[1],
        depth + 1,
        bytes32_parents && key_type == ScalarType::Bytes32,
    )
}

fn is_shielded_coin_record_schema(schema: &Json) -> bool {
    let Some(object) = schema.as_object() else {
        return false;
    };
    if object.len() != 2 || !object.contains_key("id") || !object.contains_key("fields") {
        return false;
    }
    let Some(id) = object.get("id").and_then(Json::as_str) else {
        return false;
    };
    if !valid_record_identifier(id, true) {
        return false;
    }
    let Some(fields) = object.get("fields").and_then(Json::as_array) else {
        return false;
    };
    let expected = [
        ("nonce", "Bytes<32>"),
        ("color", "Bytes<32>"),
        (
            "value",
            "UIntRange<340282366920938463463374607431768211456>",
        ),
        ("mtIndex", "UIntRange<18446744073709551616>"),
    ];
    fields.len() == expected.len()
        && fields.iter().zip(expected).all(|(field, (name, ty))| {
            field.as_object().is_some_and(|field| {
                field.len() == 2
                    && field.get("name").and_then(Json::as_str) == Some(name)
                    && field.get("type").and_then(Json::as_str) == Some(ty)
            })
        })
}

fn validate_shielded_coin_map(plan: &Plan, slot: u32) -> Result<()> {
    validate_shielded_coin_map_path(plan, slot, &[]).map(|_| ())
}

fn validate_shielded_receive_to_map_path(
    plan: &Plan,
    slot: u32,
    keys: &[PathPart],
) -> Result<usize> {
    ensure!(
        keys.len() <= 1,
        "shielded receive supports at most one parent Map"
    );
    validate_shielded_coin_map_path(plan, slot, keys)
}

fn shielded_receive_to_map_field_counts(
    plan: &Plan,
    slot: u32,
    keys: &[PathPart],
) -> Result<Vec<usize>> {
    let path_fields = validate_shielded_receive_to_map_path(plan, slot, keys)?;
    let mut counts = RECEIVE_SHIELDED_TO_MAP_FIELD_COUNTS.to_vec();
    counts[6] = path_fields;
    Ok(counts)
}

// Receive, spend and merge index coins by nonce. Only an explicit booked
// insertion takes a separate key with the layout declared by the destination.
fn validate_shielded_coin_map_path(plan: &Plan, slot: u32, keys: &[PathPart]) -> Result<usize> {
    let (fields, key) = shielded_coin_map_layout(plan, slot, keys)?;
    ensure!(
        ledger_key_type(key)? == ScalarType::Bytes32,
        "shielded coin Map key must be Bytes32"
    );
    ensure!(
        map_path_key_types(plan, slot, keys.len())?
            .iter()
            .all(|ty| ty == &ScalarType::Bytes32),
        "shielded coin Map parent keys must be Bytes32"
    );
    Ok(fields)
}

enum BookedCoinKeyLayout<'a> {
    Scalar(ScalarType, &'a Expr),
    Record(CheckedRecordSchema, &'a [Expr]),
}

impl BookedCoinKeyLayout<'_> {
    fn push_width(&self) -> usize {
        match self {
            Self::Scalar(ty, _) => 2 + ledger_key_aligned_field_count(ty),
            Self::Record(schema, _) => schema.push_impact_width(),
        }
    }

    fn aligned(&self, env: &Environment) -> Result<AlignedValue> {
        match self {
            Self::Scalar(ty, expression) => aligned_ledger_key(expression, ty, env),
            Self::Record(schema, expressions) => {
                let values = record_values_from_expressions(schema, expressions, env)?;
                aligned_record_value(schema, &values)
            }
        }
    }
}

fn booked_coin_map_layout<'a>(
    plan: &Plan,
    slot: u32,
    keys: &[PathPart],
    key: &'a BookedCoinMapKey,
) -> Result<(usize, BookedCoinKeyLayout<'a>)> {
    let (fields, declared) = shielded_coin_map_layout(plan, slot, keys)?;
    ensure!(
        !plan.state[slot as usize].sealed,
        "shielded coin Map is sealed"
    );
    let layout = match key {
        BookedCoinMapKey::Scalar(expression) => {
            BookedCoinKeyLayout::Scalar(booked_scalar_key_type(declared)?, expression)
        }
        BookedCoinMapKey::Record {
            alignment,
            schema,
            expressions,
        } => {
            ensure!(
                alignment == "record" && ordinary_record_key_schema(declared) == Some(schema),
                "booked coin record key differs from state schema"
            );
            let checked = checked_typed_record_schema(schema)?;
            ensure!(
                expressions.len() == checked.fields.len(),
                "record expression count mismatch"
            );
            BookedCoinKeyLayout::Record(checked, expressions)
        }
    };
    Ok((fields, layout))
}

fn shielded_coin_map_layout<'a>(
    plan: &'a Plan,
    slot: u32,
    keys: &[PathPart],
) -> Result<(usize, &'a Json)> {
    ensure!(
        slot < 16 && (slot as usize) < plan.state.len(),
        "shielded coin Map slot exceeds the native state limit"
    );
    // Deep paths use one cached lookup per parent, while Idx paths still fit
    // the VM's sixteen-key limit.
    ensure!(
        keys.len() <= 14,
        "shielded coin Map parent path exceeds native indexed path limit"
    );
    let field_count = path_field_count(plan, slot, keys)?;
    let schema = tree_schema_at_path(plan, slot, keys.len())?;
    let object = schema
        .as_object()
        .ok_or_else(|| anyhow!("shielded coin storage requires a tree Map"))?;
    ensure!(
        object.len() == 1 && object.contains_key("map"),
        "shielded coin storage requires a root tree Map"
    );
    let parts = schema
        .get("map")
        .and_then(Json::as_array)
        .filter(|parts| parts.len() == 2)
        .ok_or_else(|| anyhow!("shielded coin storage requires a Map"))?;
    let value = parts[1]
        .as_object()
        .filter(|value| value.len() == 1)
        .and_then(|value| value.get("composite"))
        .ok_or_else(|| anyhow!("shielded coin Map value must be the coin record"))?;
    ensure!(
        is_shielded_coin_record_schema(value),
        "shielded coin Map must use the fixed qualified coin record schema"
    );
    Ok((field_count, &parts[0]))
}

fn validate_shielded_coin_cell(plan: &Plan, slot: u32) -> Result<()> {
    let schema = tree_schema_at_path(plan, slot, 0)?;
    ensure!(
        !plan.state[slot as usize].sealed,
        "shielded coin Cell is sealed"
    );
    let record = schema
        .as_object()
        .filter(|object| object.len() == 1)
        .and_then(|object| object.get("composite"))
        .ok_or_else(|| anyhow!("shielded coin write requires a root composite Cell"))?;
    ensure!(
        is_shielded_coin_record_schema(record),
        "shielded coin Cell must use the fixed qualified coin record schema"
    );
    Ok(())
}

fn validate_record_cell(plan: &Plan, slot: u32, operation_schema: &Json) -> Result<()> {
    ensure!(slot < 16, "record Cell slot exceeds native state limit");
    let schema = tree_schema_at_path(plan, slot, 0)?;
    let record = schema
        .as_object()
        .filter(|object| object.len() == 1)
        .and_then(|object| object.get("composite"))
        .ok_or_else(|| anyhow!("record write requires a root composite Cell"))?;
    if plan.state[slot as usize].sealed {
        if is_shielded_coin_record_schema(record) {
            bail!("shielded coin Cell is sealed");
        }
        bail!("record Cell is sealed");
    }
    ensure!(
        record == operation_schema,
        "record Cell write differs from state schema"
    );
    checked_root_cell_record_schema(record)?;
    Ok(())
}

fn validate_shielded_coin_list(
    plan: &Plan,
    slot: u32,
    keys: &[PathPart],
    operation_schema: &Json,
) -> Result<()> {
    ensure!(
        slot < 16 && (slot as usize) < plan.state.len(),
        "qualified coin List slot exceeds the native state limit"
    );
    ensure!(
        keys.len() <= 13,
        "qualified coin List supports at most thirteen parent keys"
    );
    path_field_count(plan, slot, keys)?;
    ensure!(
        !plan.state[slot as usize].sealed,
        "qualified coin List is sealed"
    );
    let schema = list_element_schema_at_path(plan, slot, keys.len())?;
    let record = schema
        .as_object()
        .filter(|object| object.len() == 1)
        .and_then(|object| object.get("composite"))
        .ok_or_else(|| anyhow!("qualified coin List must contain coin records"))?;
    ensure!(
        is_shielded_coin_record_schema(record),
        "qualified coin List must use the fixed coin record schema"
    );
    ensure!(
        operation_schema == record,
        "qualified coin List operation differs from state schema"
    );
    checked_record_schema(operation_schema)?;
    Ok(())
}

fn validate_shielded_coin_set(plan: &Plan, slot: u32, keys: &[PathPart]) -> Result<()> {
    ensure!(
        plan.state.len() <= 16 && slot < 16,
        "shielded coin Set slot exceeds the native state limit"
    );
    ensure!(
        keys.len() <= 14,
        "shielded coin Set supports at most fourteen parent keys"
    );
    path_field_count(plan, slot, keys)?;
    let declaration = plan
        .state
        .get(slot as usize)
        .ok_or_else(|| anyhow!("shielded coin Set slot out of range"))?;
    ensure!(!declaration.sealed, "shielded coin Set is sealed");
    let schema = tree_schema_at_path(plan, slot, keys.len())?;
    let set = schema
        .as_object()
        .filter(|object| object.len() == 1)
        .and_then(|object| object.get("set"))
        .ok_or_else(|| anyhow!("shielded coin insertion requires a root Set"))?;
    let record = set
        .as_object()
        .filter(|object| object.len() == 1)
        .and_then(|object| object.get("composite"))
        .ok_or_else(|| anyhow!("shielded coin Set must store qualified coin records"))?;
    ensure!(
        is_shielded_coin_record_schema(record),
        "shielded coin Set must use the fixed qualified coin record schema"
    );
    checked_record_schema(record)?;
    Ok(())
}

fn validate_tree_scalar_type(ty: &str) -> Result<ScalarType> {
    let ty = ScalarType::parse(ty)?;
    validate_storage_scalar_type(&ty)?;
    #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
    if !matches!(&ty, ScalarType::Foreign(_)) {
        reject_unqualified_foreign_storage(&ty)?;
    }
    #[cfg(not(any(feature = "zkir-321", feature = "zkir-330")))]
    reject_unqualified_foreign_storage(&ty)?;
    Ok(ty)
}

struct RecordField {
    name: Option<String>,
    ty: ScalarType,
}

struct CheckedRecordSchema {
    fields: Vec<RecordField>,
    aggregate: Option<aggregates::Schema>,
    shielded_coin: bool,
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
            _ => bail!(
                "nested List record fields must be Native, Bool, or bounded UInt scalars"
            ),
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

    fn field_type(
        layout: &Json,
        leaf_types: &[String],
        offset: &mut usize,
    ) -> Result<ScalarType> {
        match layout.get("kind").and_then(Json::as_str) {
            Some("scalar") => {
                let leaf_type = leaf_types
                    .get(*offset)
                    .ok_or_else(|| anyhow!("nested Cell record leaf count mismatch"))?;
                *offset += 1;
                let ty = ScalarType::parse(leaf_type)?;
                ensure!(
                    matches!(ty, ScalarType::Native | ScalarType::Bool | ScalarType::UInt(_)),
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

fn checked_typed_record_schema(json: &Json) -> Result<CheckedRecordSchema> {
    checked_record_schema_fields(json, RecordScope::Typed)
}

fn checked_ordinary_map_value_schema(record: &Json) -> Result<CheckedRecordSchema> {
    ensure!(
        !is_shielded_coin_record_schema(record),
        "qualified coin Map writes require a current booking"
    );
    checked_typed_record_schema(record)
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
    if is_shielded_coin_record_schema(json) {
        let fields = [
            ("nonce", "Bytes<32>"),
            ("color", "Bytes<32>"),
            (
                "value",
                "UIntRange<340282366920938463463374607431768211456>",
            ),
            ("mtIndex", "UIntRange<18446744073709551616>"),
        ]
        .into_iter()
        .map(|(name, ty)| {
            Ok(RecordField {
                name: Some(name.to_owned()),
                ty: ScalarType::parse(ty)?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
        return Ok(CheckedRecordSchema {
            fields,
            aggregate: None,
            shielded_coin: true,
        });
    }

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
                _ => bail!("record requires Native leaves or a nested Native/Bool/UInt List record"),
            }
        };
        return Ok(CheckedRecordSchema {
            fields,
            aggregate: Some(schema),
            shielded_coin: false,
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
        if matches!(&scope, RecordScope::Typed | RecordScope::Cell) {
            validate_storage_scalar_type(&ty)?;
        }
        let admitted = match &ty {
            ScalarType::Native | ScalarType::Bytes32 | ScalarType::JubjubPoint => true,
            ScalarType::Bool | ScalarType::UInt(_) => !matches!(scope, RecordScope::Legacy),
            ScalarType::Bytes(_) => matches!(
                scope,
                RecordScope::Typed | RecordScope::Cell | RecordScope::RootCell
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
        shielded_coin: false,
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
                Value::UInt { number, .. } => {
                    leaves.push(Json::String(number.to_str_radix(10)))
                }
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

fn mutates_contract_state(operation: &Instruction) -> bool {
    let (operation, _) = unguarded_operation(operation);
    matches!(
        operation,
        Instruction::Push { storage: true, .. }
            | Instruction::PushFields { storage: true, .. }
            | Instruction::Insert { .. }
            | Instruction::MapRemove { .. }
            | Instruction::MapRemoveRecord { .. }
            | Instruction::ListPushFront { .. }
            | Instruction::ListPushFrontCoin { .. }
            | Instruction::ListPushFrontCoinTo { .. }
            | Instruction::ListPopFront { .. }
            | Instruction::ListReset { .. }
            | Instruction::MerkleTreeInsertHash { .. }
            | Instruction::MerkleTreeInsertHashIndex { .. }
            | Instruction::MerkleTreeReset { .. }
            | Instruction::MerkleTreeResetHistory { .. }
            | Instruction::ReceiveShieldedToMap { .. }
            | Instruction::InsertShieldedCoinMap { .. }
            | Instruction::WriteShieldedCoinCell { .. }
            | Instruction::WriteShieldedCoinCellTo { .. }
            | Instruction::InsertShieldedCoinSet { .. }
            | Instruction::InsertShieldedCoinSetTo { .. }
    )
}

fn is_shielded_send_read_only(operation: &Instruction) -> bool {
    let (operation, _) = unguarded_operation(operation);
    matches!(
        operation,
        Instruction::Dup
            | Instruction::Checkpoint
            | Instruction::Index {
                push_path: false,
                ..
            }
            | Instruction::IndexPath {
                push_path: false,
                ..
            }
            | Instruction::IndexRecordPath { .. }
            | Instruction::Push { storage: false, .. }
            | Instruction::Popeq { .. }
            | Instruction::PopeqFields { .. }
            | Instruction::Member
            | Instruction::ListLength { .. }
            | Instruction::MapSize { .. }
            | Instruction::MapIsEmpty { .. }
            | Instruction::ListHead { .. }
            | Instruction::MerkleTreeIsFull { .. }
            | Instruction::MerkleTreeCheckRoot { .. }
            | Instruction::ReadCaller { .. }
            | Instruction::ReadTokenBalance { .. }
            | Instruction::BlockTimeCompare { .. }
            | Instruction::CounterLessThan { .. }
    )
}

fn validate_shielded_spend_layout(
    plan: &Plan,
    operation_index: usize,
    nonce: &Expr,
    color: &Expr,
    amount: &Expr,
) -> Result<(u32, PathPart)> {
    let removal = plan
        .operations
        .get(operation_index + 1)
        .ok_or_else(|| anyhow!("shielded spend must be followed by Map removal"))?;
    let (removal, removal_guard) = unguarded_operation(removal);
    ensure!(
        removal_guard.is_none(),
        "shielded spend removal must be unguarded"
    );
    let Instruction::MapRemove { slot, keys } = removal else {
        bail!("shielded spend must be followed by Map removal")
    };
    ensure!(keys.len() == 1, "shielded spend requires one Map key");
    ensure!(
        keys[0].alignment == "bytes32",
        "shielded spend Map key must be Bytes32"
    );
    validate_shielded_coin_map(plan, *slot)?;

    let (record_index, record_read) = (0..operation_index)
        .rev()
        .find_map(|index| {
            let (candidate, guard) = unguarded_operation(&plan.operations[index]);
            match candidate {
                Instruction::PopeqFields { schema, .. }
                    if is_shielded_coin_record_schema(schema) =>
                {
                    Some((index, (candidate, guard)))
                }
                _ => None,
            }
        })
        .ok_or_else(|| anyhow!("shielded spend has no exact coin record read"))?;
    let (record_read, record_guard) = record_read;
    ensure!(
        record_guard.is_none(),
        "shielded coin read must be unguarded"
    );
    let Instruction::PopeqFields {
        expressions,
        schema,
    } = record_read
    else {
        unreachable!("the selected operation is a record read")
    };
    ensure!(
        expressions.len() == 4
            && expressions[0] == *nonce
            && expressions[1] == *color
            && expressions[2] == *amount,
        "shielded spend operands differ from the coin record read"
    );

    if let Instruction::SpendShieldedInput { mt_index, .. } = &plan.operations[operation_index] {
        ensure!(expressions[3] == *mt_index, "shielded input index differs from the coin record read");
    }

    let path_operation = record_index
        .checked_sub(1)
        .and_then(|index| plan.operations.get(index))
        .ok_or_else(|| anyhow!("shielded coin read has no indexed Map path"))?;
    let (path_operation, path_guard) = unguarded_operation(path_operation);
    ensure!(path_guard.is_none(), "shielded coin path must be unguarded");
    let Instruction::IndexPath {
        slot: read_slot,
        push_path: false,
        keys: read_keys,
    } = path_operation
    else {
        bail!("shielded coin read has no indexed Map path")
    };
    ensure!(
        *read_slot == *slot
            && read_keys.len() == 1
            && read_keys[0].alignment == "bytes32"
            && read_keys[0].expression == keys[0].expression,
        "shielded spend removal differs from the coin read path"
    );
    ensure!(
        tree_schema_at_path(plan, *read_slot, read_keys.len())?.get("composite") == Some(schema),
        "shielded spend read differs from the coin Map schema"
    );
    ensure!(
        plan.operations[record_index + 1..operation_index]
            .iter()
            .any(|operation| {
                let (operation, guard) = unguarded_operation(operation);
                guard.is_none()
                    && matches!(operation, Instruction::ReadContractAddress { .. })
            }),
        "shielded spend requires a current contract address read"
    );
    ensure!(
        !plan.operations[record_index + 1..operation_index]
            .iter()
            .any(mutates_contract_state),
        "shielded coin row changes between read and spend"
    );
    Ok((*slot, read_keys[0].clone()))
}

fn validate_shielded_merge_layout(
    plan: &Plan,
    operation_index: usize,
    nonce_a: &Expr,
    color_a: &Expr,
    amount_a: &Expr,
    nonce_b: &Expr,
    color_b: &Expr,
    amount_b: &Expr,
    output_nonce: &Expr,
    output_color: &Expr,
    output_amount: &Expr,
    output_commitment: &Expr,
    staged: bool,
) -> Result<(u32, PathPart, Option<PathPart>, usize)> {
    let removal_a = plan
        .operations
        .get(operation_index + 1)
        .ok_or_else(|| anyhow!("shielded merge must remove its first input"))?;
    let (removal_a, guard_a) = unguarded_operation(removal_a);
    let Instruction::MapRemove { slot: slot_a, keys: keys_a } = removal_a else {
        bail!("shielded merge must be followed by a Map removal")
    };
    ensure!(guard_a.is_none(), "shielded merge removals must be unguarded");
    ensure!(
        keys_a.len() == 1 && keys_a[0].alignment == "bytes32",
        "shielded merge requires root Bytes32 Map keys"
    );
    validate_shielded_coin_map(plan, *slot_a)?;

    let second_key = if staged {
        None
    } else {
        let removal = plan
            .operations
            .get(operation_index + 2)
            .ok_or_else(|| anyhow!("shielded merge must remove its second input"))?;
        let (removal, guard) = unguarded_operation(removal);
        let Instruction::MapRemove {slot, keys} = removal else {
            bail!("shielded merge must be followed by two Map removals")
        };
        ensure!(
            guard.is_none() && slot == slot_a && keys.len() == 1
                && keys[0].alignment == "bytes32" && keys[0].expression != keys_a[0].expression,
            "shielded merge requires two distinct unguarded removals from the same Map"
        );
        Some(&keys[0])
    };

    let mut record_indices = (0..operation_index)
        .rev()
        .filter(|index| {
            let (candidate, guard) = unguarded_operation(&plan.operations[*index]);
            guard.is_none()
                && matches!(candidate,
                    Instruction::PopeqFields { schema, .. }
                        if is_shielded_coin_record_schema(schema))
        });

    let validate_read = |record_index: usize,
                         nonce: &Expr,
                         color: &Expr,
                         amount: &Expr,
                         removal_key: &PathPart|
     -> Result<PathPart> {
        let (record, guard) = unguarded_operation(&plan.operations[record_index]);
        ensure!(guard.is_none(), "shielded merge coin reads must be unguarded");
        let Instruction::PopeqFields { expressions, schema } = record else {
            bail!("shielded merge input has no exact coin record read")
        };
        ensure!(
            expressions.len() == 4
                && expressions[0] == *nonce
                && expressions[1] == *color
                && expressions[2] == *amount,
            "shielded merge operands differ from the coin record read"
        );
        let path = record_index
            .checked_sub(1)
            .and_then(|index| plan.operations.get(index))
            .ok_or_else(|| anyhow!("shielded merge coin read has no indexed Map path"))?;
        let (path, path_guard) = unguarded_operation(path);
        ensure!(path_guard.is_none(), "shielded merge coin paths must be unguarded");
        let Instruction::IndexPath { slot, push_path: false, keys } = path else {
            bail!("shielded merge coin read has no indexed Map path")
        };
        ensure!(
            *slot == *slot_a
                && keys.len() == 1
                && keys[0].alignment == "bytes32"
                && keys[0].alignment == removal_key.alignment
                && keys[0].expression == removal_key.expression,
            "shielded merge removal differs from the coin read path"
        );
        ensure!(
            tree_schema_at_path(plan, *slot, keys.len())?.get("composite") == Some(schema),
            "shielded merge read differs from its coin Map schema"
        );
        ensure!(
            plan.operations[record_index + 1..operation_index]
                .iter()
                .any(|operation| {
                    let (operation, guard) = unguarded_operation(operation);
                    guard.is_none() && matches!(operation, Instruction::ReadContractAddress { .. })
                }),
            "shielded merge requires a current contract address read"
        );
        ensure!(
            !plan.operations[record_index + 1..operation_index]
                .iter()
                .any(mutates_contract_state),
            "shielded merge input changes between read and merge"
        );
        Ok(keys[0].clone())
    };

    let key_b = second_key
        .map(|key| {
            let index = record_indices.next()
                .ok_or_else(|| anyhow!("shielded merge requires its second exact coin read"))?;
            validate_read(index, nonce_b, color_b, amount_b, key)
        })
        .transpose()?;
    let record_a_index = record_indices.next()
        .ok_or_else(|| anyhow!("shielded merge requires its first exact coin read"))?;
    let key_a = validate_read(record_a_index, nonce_a, color_a, amount_a, &keys_a[0])?;
    let receive_index = operation_index + if staged { 2 } else { 3 };
    let receive = plan
        .operations
        .get(receive_index)
        .ok_or_else(|| anyhow!("shielded merge must receive its combined output"))?;
    let (receive, receive_guard) = unguarded_operation(receive);
    ensure!(receive_guard.is_none(), "shielded merge output receive must be unguarded");
    let Instruction::ReceiveShieldedToMap {
        slot: receive_slot,
        keys: receive_keys,
        nonce: receive_nonce,
        color: receive_color,
        amount: receive_amount,
        commitment: receive_commitment,
    } = receive
    else {
        bail!("shielded merge must be followed by its output receive")
    };
    ensure!(
        *receive_slot == *slot_a
            && receive_keys.is_empty()
            && receive_nonce == output_nonce
            && receive_color == output_color
            && receive_amount == output_amount
            && receive_commitment == output_commitment,
        "shielded merge receive differs from the derived output"
    );
    Ok((*slot_a, key_a, key_b, receive_index))
}

fn validate_shielded_send_layout(
    plan: &Plan,
    operation_index: usize,
    nonce: &Expr,
    color: &Expr,
    input_amount: &Expr,
    change_commitment: &Expr,
) -> Result<(u32, PathPart, usize)> {
    let (slot, read_key) =
        validate_shielded_spend_layout(plan, operation_index, nonce, color, input_amount)?;
    let removal_index = operation_index + 1;
    let mut receive_index = None;
    for index in removal_index + 1..plan.operations.len() {
        let operation = &plan.operations[index];
        let (candidate, guard) = unguarded_operation(operation);
        if matches!(candidate, Instruction::ReceiveShieldedToMap { .. }) {
            ensure!(guard.is_none(), "shielded change receive must be unguarded");
            receive_index = Some(index);
            break;
        }
        ensure!(
            !mutates_contract_state(operation) && is_shielded_send_read_only(operation),
            "shielded change receive must be the next state mutation after removal"
        );
    }
    let receive_index =
        receive_index.ok_or_else(|| anyhow!("shielded send must be followed by change receive"))?;
    let receive_operation = &plan.operations[receive_index];
    let (receive_operation, receive_guard) = unguarded_operation(receive_operation);
    ensure!(
        receive_guard.is_none(),
        "shielded change receive must be unguarded"
    );
    let Instruction::ReceiveShieldedToMap {
        slot: receive_slot,
        keys: receive_keys,
        color: receive_color,
        commitment: receive_commitment,
        ..
    } = receive_operation
    else {
        bail!("shielded send must be followed by change receive")
    };
    ensure!(
        *receive_slot == slot && receive_keys.is_empty(),
        "shielded change receive uses a different Map"
    );
    validate_shielded_coin_map(plan, *receive_slot)?;
    ensure!(
        receive_color == color && receive_commitment == change_commitment,
        "shielded change receive differs from the send output"
    );
    Ok((slot, read_key, receive_index))
}

fn validate_relay_shielded_immediate_layout(
    plan: &Plan,
    operation_index: usize,
    recipient: &Expr,
) -> Result<()> {
    let address_read_index = operation_index
        .checked_sub(1)
        .ok_or_else(|| anyhow!("immediate shielded relay requires a current address read"))?;
    let address_read = &plan.operations[address_read_index];
    let (address_read, address_guard) = unguarded_operation(address_read);
    ensure!(
        address_guard.is_none()
            && matches!(address_read, Instruction::ReadContractAddress { .. }),
        "immediate shielded relay requires an unguarded current address read"
    );

    let call_index = operation_index
        .checked_add(1)
        .ok_or_else(|| anyhow!("immediate shielded relay has no recipient call"))?;
    let call = plan
        .operations
        .get(call_index)
        .ok_or_else(|| anyhow!("immediate shielded relay has no recipient call"))?;
    let (call, guard) = unguarded_operation(call);
    ensure!(
        guard.is_none(),
        "immediate shielded recipient call must be unguarded"
    );
    let Instruction::ClaimContractCall { address, .. } = call else {
        bail!("immediate shielded relay must be followed by its recipient call")
    };
    ensure!(
        address == recipient,
        "immediate shielded recipient call differs from the output owner"
    );
    Ok(())
}

fn is_record_schema(schema: &Json) -> bool {
    schema.get("schemaVersion").is_some()
        || schema
            .as_object()
            .is_some_and(|object| object.contains_key("id") && object.contains_key("fields"))
}

fn ordinary_record_key_schema(key: &Json) -> Option<&Json> {
    let descriptor = key.as_object().filter(|object| object.len() == 1)?;
    let record = descriptor.get("composite")?;
    (!is_shielded_coin_record_schema(record)).then_some(record)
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
    let value = parts[1].as_object().filter(|descriptor| descriptor.len() == 1);
    let Some(value) = value else {
        return Ok(None);
    };
    let scalar_value = value.get("scalar").and_then(Json::as_str).is_some();
    let record_value = value
        .get("composite")
        .is_some_and(is_record_schema);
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
    if tree_schema_at_path(plan, slot, keys.len())?.get("map").is_some() {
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
                let indexed_collection = if let Some(previous) =
                    index.checked_sub(1).and_then(|previous| plan.operations.get(previous))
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
                    checked_typed_record_schema(schema)?;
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
                                if let Some((Instruction::Push { storage: true, .. }, value_guard)) =
                                    plan.operations.get(index + 1).map(unguarded_operation)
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
                slot,
                keys,
                schema,
                ..
            } => {
                let expected = record_removal_key_schema(plan, *slot, keys)?;
                ensure!(
                    expected == Some(schema),
                    "record key removal differs from state schema"
                );
                checked_typed_record_schema(schema)?;
            }
            Instruction::IndexRecordPath {
                slot,
                schema,
                keys,
                ..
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
                    matches!(read, Instruction::Popeq { .. } | Instruction::PopeqFields { .. })
                        && read_guard == guard,
                    "record Map index and read guards differ"
                );
                checked_typed_record_schema(schema)?;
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
                        alignment == "field" && value == &slot.to_string(),
                        "record Cell slot must be a canonical field"
                    );
                    validate_record_cell(plan, slot, schema)?;
                    continue;
                }
                checked_ordinary_map_value_schema(schema)?;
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
                            ordinary_record_map_schema_at_path(
                                plan,
                                *slot,
                                keys,
                                false,
                            )? == Some(key_schema),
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
            Instruction::ReceiveShieldedToMap { slot, keys, .. } => {
                ensure!(guard.is_none(), "shielded receive must be unguarded");
                validate_shielded_receive_to_map_path(plan, *slot, keys)?;
            }
            Instruction::SpendShieldedInput { immediate: false, nonce, color, amount, .. }
            | Instruction::SpendShieldedFromMap {
                nonce,
                color,
                amount,
                ..
            } => {
                ensure!(guard.is_none(), "shielded spend must be unguarded");
                validate_shielded_spend_layout(plan, index, nonce, color, amount)?;
            }
            Instruction::InsertShieldedCoinMap { slot, keys, key, .. } => {
                ensure!(
                    guard.is_none(),
                    "shielded coin Map insertion must be unguarded"
                );
                booked_coin_map_layout(plan, *slot, keys, key)?;
            }
            Instruction::SendShieldedFromMap {
                nonce,
                color,
                input_amount,
                change_commitment,
                ..
            } => {
                ensure!(guard.is_none(), "shielded send must be unguarded");
                validate_shielded_send_layout(
                    plan,
                    index,
                    nonce,
                    color,
                    input_amount,
                    change_commitment,
                )?;
            }
            Instruction::MergeShieldedFromMap {
                nonce_a,
                color_a,
                amount_a,
                nonce_b,
                color_b,
                amount_b,
                output_nonce,
                output_color,
                output_amount,
                output_commitment,
                staged_commitment,
                ..
            } => {
                ensure!(guard.is_none(), "shielded merge must be unguarded");
                validate_shielded_merge_layout(
                    plan,
                    index,
                    nonce_a,
                    color_a,
                    amount_a,
                    nonce_b,
                    color_b,
                    amount_b,
                    output_nonce,
                    output_color,
                    output_amount,
                    output_commitment,
                    staged_commitment.is_some(),
                )?;
            }
            Instruction::RelayShieldedImmediate { recipient, .. } => {
                ensure!(guard.is_none(), "immediate shielded relay must be unguarded");
                validate_relay_shielded_immediate_layout(plan, index, recipient)?;
            }
            Instruction::ListPushFrontCoin {
                slot,
                keys,
                schema,
                ..
            } => {
                ensure!(guard.is_none(), "qualified coin List push must be unguarded");
                validate_shielded_coin_list(plan, *slot, keys, schema)?;
            }
            Instruction::ListPushFrontCoinTo {
                slot,
                keys,
                schema,
                ..
            } => {
                ensure!(guard.is_none(), "qualified coin List push must be unguarded");
                validate_shielded_coin_list(plan, *slot, keys, schema)?;
            }
            Instruction::WriteShieldedCoinCellTo { slot, .. } => {
                ensure!(guard.is_none(), "shielded coin Cell write must be unguarded");
                validate_shielded_coin_cell(plan, *slot)?;
            }
            Instruction::InsertShieldedCoinSet { slot, keys, .. }
            | Instruction::InsertShieldedCoinSetTo { slot, keys, .. } => {
                ensure!(guard.is_none(), "shielded coin Set insertion must be unguarded");
                validate_shielded_coin_set(plan, *slot, keys)?;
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

fn shielded_qualified_coin(values: &[Value]) -> Result<QualifiedInfo> {
    ensure!(values.len() == 4, "qualified coin record field count mismatch");
    let Value::UInt {
        number: amount,
        maximum: amount_maximum,
    } = &values[2]
    else {
        bail!("qualified coin amount must be UInt128")
    };
    let Value::UInt {
        number: mt_index,
        maximum: mt_index_maximum,
    } = &values[3]
    else {
        bail!("qualified coin index must be UInt64")
    };
    ensure!(
        *amount_maximum == u128::MAX.into() && *mt_index_maximum == u64::MAX.into(),
        "qualified coin integer widths differ from the ledger"
    );
    Ok(QualifiedInfo {
        nonce: Nonce(claim_hash_output(values[0].clone(), "qualified coin nonce")?),
        type_: ShieldedTokenType(claim_hash_output(
            values[1].clone(),
            "qualified coin color",
        )?),
        value: u128::try_from(amount.clone())?,
        mt_index: u64::try_from(mt_index.clone())?,
    })
}

fn aligned_record_value(schema: &CheckedRecordSchema, values: &[Value]) -> Result<AlignedValue> {
    validate_record_values(schema, values)?;
    if schema.shielded_coin {
        return Ok(AlignedValue::from(shielded_qualified_coin(values)?));
    }
    let parts = values
        .iter()
        .map(aligned_storage_cell)
        .collect::<Result<Vec<_>>>()?;
    Ok(AlignedValue::concat(parts.iter()))
}

fn decode_record_value(schema: &CheckedRecordSchema, value: &AlignedValue) -> Result<Vec<Value>> {
    if schema.shielded_coin {
        let empty = AlignedValue::from(QualifiedInfo::default());
        ensure!(
            value.alignment == empty.alignment && value.alignment.fits(&value.value),
            "qualified coin record alignment mismatch"
        );
        let value_slice: &ValueSlice = &value.value;
        let qualified = QualifiedInfo::try_from(value_slice)
            .map_err(|_| anyhow!("qualified coin record encoding mismatch"))?;
        ensure!(
            AlignedValue::from(qualified) == *value,
            "qualified coin record is not canonically encoded"
        );
        let values = vec![
            Value::Bytes(qualified.nonce.0.0.to_vec()),
            Value::Bytes(qualified.type_.0.0.to_vec()),
            Value::UInt {
                number: qualified.value.into(),
                maximum: u128::MAX.into(),
            },
            Value::UInt {
                number: qualified.mt_index.into(),
                maximum: u64::MAX.into(),
            },
        ];
        validate_record_values(schema, &values)?;
        return Ok(values);
    }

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
        values.push(decode_state_cell(
            &part,
            record_type_name(&field.ty)?.as_ref(),
            &scalar_storage_alignment(&field.ty),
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
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
        ScalarType::Foreign(_) => true,
        _ => false,
    }
}

fn typed_scalar_field_count(ty: &ScalarType) -> Result<usize> {
    Ok(match ty {
        ScalarType::JubjubScalar => 1,
        ScalarType::JubjubPoint => 2,
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
        ScalarType::Foreign(ty) => ty.native_type().encoded_len(),
        _ => bail!("unsupported typed storage scalar"),
    })
}

fn typed_scalar_fields(value: &Value) -> Result<Vec<Fr>> {
    Ok(match value {
        Value::JubjubScalar(value) => vec![jubjub::scalar_native(*value)?],
        Value::JubjubPoint(value) => jubjub::coordinates(*value)?.to_vec(),
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
        ScalarType::Foreign(ty) => Value::Foreign(foreign::ForeignValue::decode(*ty, fields)?),
        _ => bail!("unsupported typed storage scalar"),
    })
}

fn aligned_storage_cell(value: &Value) -> Result<AlignedValue> {
    match value {
        Value::Bytes(_) => aligned_bytes(value),
        Value::OpaqueBytes(_) => aligned_opaque_bytes(value),
        Value::OpaqueString(_) => aligned_opaque_string(value),
        Value::JubjubScalar(_) | Value::JubjubPoint(_) => {
            Ok(aligned_fields(&typed_scalar_fields(value)?))
        }
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
        Value::Foreign(_) => Ok(aligned_fields(&typed_scalar_fields(value)?)),
        _ => aligned(value, "field"),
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

pub(crate) fn key_alignment(ty: &ScalarType) -> Cow<'static, str> {
    match ty {
        ScalarType::Bytes32 => Cow::Borrowed("bytes32"),
        ScalarType::Bytes(length) => Cow::Owned(format!("bytes:{length}")),
        ScalarType::OpaqueBytes | ScalarType::OpaqueString => Cow::Borrowed("compress"),
        _ => Cow::Borrowed("field"),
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
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
#[derive(Clone, Deserialize)]
pub struct NegativeCase {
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
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
    validate_opaque_bytes_codec(plan)?;
    let expected_schema = if plan.circuit.shared_bindings.is_empty() { 1 } else { 2 };
    ensure!(plan.schema_version == expected_schema, "unsupported plan schema");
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
    #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
    validate_foreign_key_pushes(plan)?;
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
                #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
                packed.byte_length <= leaf_types.len()
                    && packed.leaf_offset <= leaf_types.len(),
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
                packed.fields.iter().all(|field| packed_names.insert(field.as_str())),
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
                    view.fields.get(physical_index..physical_index + field.fields.len())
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
            ensure!(!nominal_field.name.is_empty(), "missing nominal UInt return identity");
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
            env.insert(
                input.name.clone(),
                input_value(&input.ty, value)
                    .with_context(|| format!("invalid input '{}'", input.name))?,
            );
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
    ensure!(plan.state.len() <= 16, "state array exceeds native limit");
    ensure!(!stored_opaque_bytes(&plan.state) || !plan.paged_opaque_v2.is_empty()
        || plan.state.len() < 16,
        "opaque byte state exceeds native root limit");
    ensure!(
        config.len() == plan.state.len(),
        "initial state schema mismatch"
    );
    let mut values = Vec::new();
    for d in &plan.state {
        let cell_alignment = declared_cell_alignment(d)?;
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
            let aligned = match cell_alignment {
                Some("u128") => aligned(&value, "u128")?,
                None => aligned_storage_cell(&value)?,
                Some(_) => bail!("unsupported cellAlignment"),
            };
            values.push(StateValue::Cell(Sp::new(aligned)));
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
            if schema.get("list").is_some() {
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
    if stored_opaque_bytes(&plan.state) && plan.paged_opaque_v2.is_empty() {
        #[cfg(feature = "zkir-330")]
        values.push(opaque_paged::initial_sidecar());
        #[cfg(not(feature = "zkir-330"))]
        values.push(opaque_bytes_marker_cell());
    }
    let state = ChargedState::new(StateValue::Array(
        values.into_iter().collect(),
    ));
    #[cfg(feature = "zkir-330")]
    opaque_paged::validate_declared_state(plan, &state)?;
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
            has_current_root
                || (history.is_empty() && count == 0 && current == Fr::from(0u64)),
            "historic MerkleTree root map is missing its current root"
        );
        Some(history)
    } else {
        None
    };
    Ok((tree, count, history))
}

fn read_state_value(
    context: &QueryContext<Db>,
    slot: u32,
    keys: &[AlignedValue],
) -> Result<StateValue<Db>> {
    let StateValue::Array(array) = context.state.get_ref() else {
        bail!("expected array state")
    };
    let mut cell = Sp::new(
        array
            .get(slot as usize)
            .ok_or_else(|| anyhow!("state slot out of range"))?
            .clone(),
    );
    for key in keys {
        cell = match &*cell {
            StateValue::Map(map) => map
                .get(key)
                .ok_or_else(|| anyhow!("missing map path key"))?,
            _ => bail!("state path does not address a map"),
        };
    }
    Ok((*cell).clone())
}

fn read_state_aligned(
    context: &QueryContext<Db>,
    slot: u32,
    keys: &[AlignedValue],
) -> Result<AlignedValue> {
    let StateValue::Cell(ref value) = read_state_value(context, slot, keys)? else {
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
    let stored = read_state_aligned(context, slot, keys)?;
    #[cfg(feature = "zkir-330")]
    if ty == "OpaqueBytes"
        && keys.is_empty()
        && stored.alignment == Alignment::singleton(AlignmentAtom::Field)
    {
        if let Some(value) = opaque_paged::read_declared(plan, &context.state, slot as usize)? {
            ensure!(alignment == "field", "published OpaqueBytes requires explicit typed read");
            return Ok(value);
        }
        ensure!(alignment == "compress", "opaque Field read has unsupported alignment");
        return opaque_paged::read_uploaded(&context.state, slot as usize)?
            .ok_or_else(|| anyhow!("paged opaque Field root lacks a finalized sidecar"));
    }
    decode_state_cell(&stored, ty, alignment)
}

fn decode_state_cell(value: &AlignedValue, ty: &str, alignment: &str) -> Result<Value> {
    ensure!(
        value.alignment.fits(&value.value),
        "state cell encoding mismatch"
    );
    let parsed = ScalarType::parse(ty)?;
    validate_storage_scalar_type(&parsed)?;
    let decoded = if alignment == "u128" {
        ensure!(
            parsed == ScalarType::UInt(BigUint::from(u128::MAX)),
            "u128 state read requires UInt128"
        );
        ensure!(
            value.alignment
                == Alignment::singleton(AlignmentAtom::Bytes { length: 16 }),
            "u128 state cell alignment mismatch"
        );
        ensure!(value.value.0.len() == 1, "invalid u128 atom count");
        let mut fields = Vec::new();
        value.value_only_field_repr(&mut fields);
        ensure!(fields.len() == 1, "expected UInt128 state cell");
        input_value(ty, &Json::String(field_decimal(fields[0])))?
    } else if matches!(parsed, ScalarType::OpaqueBytes | ScalarType::OpaqueString) {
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
            #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
            ScalarType::Foreign(_) => decode_typed_scalar(&parsed, &fields)?,
        }
    };
    let typed_scalar = match &parsed {
        ScalarType::JubjubScalar | ScalarType::JubjubPoint => true,
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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

fn scalar_storage_alignment(ty: &ScalarType) -> String {
    match ty {
        ScalarType::Bytes32 => "bytes32".to_owned(),
        ScalarType::Bytes(length) => format!("bytes:{length}"),
        ScalarType::OpaqueBytes | ScalarType::OpaqueString => "compress".to_owned(),
        _ => "field".to_owned(),
    }
}

fn list_scalar_atom_count(ty: &ScalarType) -> usize {
    match ty {
        ScalarType::JubjubPoint => 2,
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
        ScalarType::Foreign(ty) => ty.native_type().encoded_len(),
        _ => 1,
    }
}

fn scalar_payload_field_count(ty: &ScalarType) -> usize {
    match ty {
        ScalarType::Bytes32 => 2,
        ScalarType::Bytes(length) => length.div_ceil(31),
        ScalarType::JubjubPoint => 2,
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
            checked_typed_record_schema(record)?;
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
    context: &QueryContext<Db>,
    slot: u32,
    keys: &[AlignedValue],
    schema: &Json,
) -> Result<(u64, Option<AlignedValue>)> {
    let StateValue::Array(ref node) = read_state_value(context, slot, keys)? else {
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
        decode_state_cell(head, ty_name, &scalar_storage_alignment(&ty))?;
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

fn aligned_ledger_key(
    expression: &Expr,
    ty: &ScalarType,
    env: &Environment,
) -> Result<AlignedValue> {
    let key = evaluate(expression, env)?;
    validate_ledger_key_value(ty, &key)?;
    aligned(&key, key_alignment(ty).as_ref())
}

fn native_index(
    plan: &Plan,
    slot: u32,
    keys: &[PathPart],
    push_path: bool,
    env: &Environment,
) -> Result<(Op<ResultModeVerify, Db>, Vec<AlignedValue>)> {
    let types = map_path_key_types(plan, slot, keys.len())?;
    let mut path = vec![Key::Value(
        field_value(Fr::from(slot as u64))
            .try_into()
            .map_err(|_| anyhow!("invalid native index key"))?,
    )];
    let mut values = Vec::with_capacity(keys.len());
    for (part, ty) in keys.iter().zip(types) {
        ensure!(
            part.alignment == key_alignment(&ty).as_ref(),
            "map path key alignment mismatch"
        );
        let value = aligned_ledger_key(&part.expression, &ty, env)?;
        path.push(Key::Value(
            value
                .clone()
                .try_into()
                .map_err(|_| anyhow!("invalid native map key"))?,
        ));
        values.push(value);
    }
    Ok((
        Op::Idx {
            cached: false,
            push_path,
            path: path.into_iter().collect(),
        },
        values,
    ))
}

fn native_index_from_aligned_values(
    slot: u32,
    keys: &[AlignedValue],
    cached: bool,
) -> Result<Op<ResultModeVerify, Db>> {
    let mut path = vec![Key::Value(
        AlignedValue::from(u8::try_from(slot)?)
            .try_into()
            .map_err(|_| anyhow!("invalid native index key"))?,
    )];
    for key in keys {
        path.push(Key::Value(
            key.clone()
                .try_into()
                .map_err(|_| anyhow!("invalid native map key"))?,
        ));
    }
    Ok(Op::Idx {
        cached,
        push_path: false,
        path: path.into_iter().collect(),
    })
}

fn append_deep_booked_coin_map_rebuild_ops(
    ops: &mut Vec<Op<ResultModeVerify, Db>>,
    slot: u32,
    parent_keys: &[AlignedValue],
) -> Result<()> {
    for prefix_len in (1..=parent_keys.len()).rev() {
        ops.extend([
            Op::Dup { n: 1 },
            native_index_from_aligned_values(slot, &parent_keys[..prefix_len - 1], true)?,
            push_native_state(
                StateValue::Cell(Sp::new(parent_keys[prefix_len - 1].clone())),
                false,
            )?,
            Op::Swap { n: 0 },
            Op::Swap { n: 1 },
            Op::Ins {
                cached: true,
                n: 1,
            },
        ]);
    }

    ops.extend([
        push_native_state(
            StateValue::Cell(Sp::new(AlignedValue::from(u8::try_from(slot)?))),
            false,
        )?,
        Op::Swap { n: 0 },
        Op::Ins {
            cached: true,
            n: 1,
        },
    ]);
    Ok(())
}

fn deep_booked_coin_qualification_ops(
    coin: &ShieldedCoinInfo,
    commitment: Commitment,
) -> Result<Vec<Op<ResultModeVerify, Db>>> {
    Ok(vec![
        // QueryContext::to_vm_stack leaves call context, effects, then state.
        // Qualify before path expansion so Dup2 stays shallow.
        Op::Dup { n: 2 },
        push_native_state(
            StateValue::Cell(Sp::new(AlignedValue::from(commitment))),
            false,
        )?,
        Op::Idx {
            cached: true,
            push_path: false,
            path: vec![
                Key::Value(
                    AlignedValue::from(1u8)
                        .try_into()
                        .map_err(|_| anyhow!("invalid booked coin index key"))?,
                ),
                Key::Stack,
            ]
            .into_iter()
            .collect(),
        },
        push_native_state(
            StateValue::Cell(Sp::new(AlignedValue::from(coin.clone()))),
            false,
        )?,
        Op::Swap { n: 0 },
        Op::Concat {
            cached: true,
            n: 91,
        },
    ])
}

fn deep_booked_coin_map_insert_ops(
    slot: u32,
    parent_keys: &[AlignedValue],
    key: &AlignedValue,
    coin: &ShieldedCoinInfo,
    commitment: Commitment,
) -> Result<Vec<Op<ResultModeVerify, Db>>> {
    let mut ops = vec![
        // QueryContext::to_vm_stack leaves call context, effects, then state.
        // Dup2 copies the context containing the booked commitment index.
        Op::Dup { n: 2 },
        push_native_state(
            StateValue::Cell(Sp::new(AlignedValue::from(commitment))),
            false,
        )?,
        Op::Idx {
            cached: true,
            push_path: false,
            path: vec![
                Key::Value(
                    AlignedValue::from(1u8)
                        .try_into()
                        .map_err(|_| anyhow!("invalid booked coin index key"))?,
                ),
                Key::Stack,
            ]
            .into_iter()
            .collect(),
        },
        push_native_state(
            StateValue::Cell(Sp::new(AlignedValue::from(coin.clone()))),
            false,
        )?,
        Op::Swap { n: 0 },
        Op::Concat {
            cached: true,
            n: 91,
        },
        Op::Dup { n: 1 },
        native_index_from_aligned_values(slot, parent_keys, false)?,
        push_native_state(StateValue::Cell(Sp::new(key.clone())), false)?,
        Op::Swap { n: 0 },
        Op::Swap { n: 1 },
        Op::Ins {
            cached: false,
            n: 1,
        },
    ];

    append_deep_booked_coin_map_rebuild_ops(&mut ops, slot, parent_keys)?;
    Ok(ops)
}

fn deep_booked_coin_set_insert_ops(
    slot: u32,
    parent_keys: &[AlignedValue],
    coin: &ShieldedCoinInfo,
    commitment: Commitment,
) -> Result<Vec<Op<ResultModeVerify, Db>>> {
    let mut ops = deep_booked_coin_qualification_ops(coin, commitment)?;
    ops.extend([
        Op::Dup { n: 1 },
        native_index_from_aligned_values(slot, parent_keys, false)?,
        Op::Swap { n: 0 },
        push_native_state(StateValue::Null, true)?,
        Op::Ins {
            cached: false,
            n: 1,
        },
    ]);
    append_deep_booked_coin_map_rebuild_ops(&mut ops, slot, parent_keys)?;
    Ok(ops)
}

fn deep_booked_coin_list_push_ops(
    slot: u32,
    parent_keys: &[AlignedValue],
    coin: &ShieldedCoinInfo,
    commitment: Commitment,
) -> Result<Vec<Op<ResultModeVerify, Db>>> {
    let mut ops = vec![
        // Qualify the coin before path expansion keeps the context Dup shallow.
        Op::Dup { n: 2 },
        push_native_state(
            StateValue::Cell(Sp::new(AlignedValue::from(commitment))),
            false,
        )?,
        Op::Idx {
            cached: true,
            push_path: false,
            path: vec![
                Key::Value(
                    AlignedValue::from(1u8)
                        .try_into()
                        .map_err(|_| anyhow!("invalid booked coin index key"))?,
                ),
                Key::Stack,
            ]
            .into_iter()
            .collect(),
        },
        push_native_state(
            StateValue::Cell(Sp::new(AlignedValue::from(coin.clone()))),
            false,
        )?,
        Op::Swap { n: 0 },
        Op::Concat {
            cached: true,
            n: 91,
        },
        Op::Dup { n: 1 },
        native_index_from_aligned_values(slot, parent_keys, false)?,
        Op::Dup { n: 0 },
        list_index(2),
        Op::Addi { immediate: 1 },
        push_native_state(
            StateValue::Array(vec![StateValue::Null; 3].into()),
            true,
        )?,
        Op::Swap { n: 0 },
        push_native_state(StateValue::Cell(Sp::new(AlignedValue::from(2u8))), false)?,
        Op::Swap { n: 0 },
        Op::Ins {
            cached: false,
            n: 1,
        },
        Op::Swap { n: 0 },
        push_native_state(StateValue::Cell(Sp::new(AlignedValue::from(1u8))), false)?,
        Op::Swap { n: 0 },
        Op::Ins {
            cached: false,
            n: 1,
        },
        Op::Swap { n: 0 },
        push_native_state(StateValue::Cell(Sp::new(AlignedValue::from(0u8))), false)?,
        Op::Swap { n: 0 },
        Op::Ins {
            cached: false,
            n: 1,
        },
    ];

    if let Some((key, map_parents)) = parent_keys.split_last() {
        ops.extend([
            Op::Dup { n: 1 },
            native_index_from_aligned_values(slot, map_parents, true)?,
            push_native_state(StateValue::Cell(Sp::new(key.clone())), false)?,
            Op::Swap { n: 0 },
            Op::Swap { n: 1 },
            Op::Ins {
                cached: true,
                n: 1,
            },
        ]);
        append_deep_booked_coin_map_rebuild_ops(&mut ops, slot, map_parents)?;
    } else {
        append_deep_booked_coin_map_rebuild_ops(&mut ops, slot, &[])?;
    }

    Ok(ops)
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
            Value::OpaqueBytes(_) => {
                aligned_opaque_bytes(value)?.value_only_field_repr(&mut fields)
            }
            Value::OpaqueString(_) => {
                aligned_opaque_string(value)?.value_only_field_repr(&mut fields)
            }
            Value::JubjubScalar(value) => fields.push(jubjub::scalar_native(*value)?),
            Value::JubjubPoint(value) => fields.extend(jubjub::coordinates(*value)?),
            #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
                        view.fields.get(physical_index..physical_index + packed.fields.len())
                            == Some(packed.fields.as_slice()),
                        "packed return fields do not follow logical schema order"
                    );
                    let mut high_first_chunks = Vec::with_capacity(packed.fields.len());
                    for (field_name, width) in packed.fields.iter().zip(&packed.chunk_widths) {
                        let value = match values.get(field_name.as_str()).copied() {
                            Some(Value::Native(value)) => BigUint::parse_bytes(
                                field_decimal(*value).as_bytes(), 10,
                            )
                            .ok_or_else(|| anyhow!("invalid packed Native return"))?,
                            Some(_) => bail!("packed composite return field is not Native"),
                            None => bail!("packed composite return field is missing"),
                        };
                        let exclusive = BigUint::from(1u8) << (width * 8);
                        ensure!(value < exclusive, "packed byte return chunk exceeds its declared width");
                        let mut bytes = value.to_bytes_le();
                        ensure!(bytes.len() <= *width, "packed byte return chunk is too wide");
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
                        ("OpaqueBytes", Some(value @ Value::OpaqueBytes(_)))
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
            ensure!(physical_index == view.fields.len(), "composite return fields were not consumed");
            ensure!(leaves.len() == leaf_types.len(), "composite return expansion count mismatch");
            let encoded = schema.from_typed_return_leaves_json(&leaves)?;
            Ok((view.name.clone(), serde_json::from_slice(&encoded)?))
        })
        .collect()
}

#[cfg(test)]
mod packed_return_view_tests {
    use super::*;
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
        bytes.iter().enumerate().fold(BigUint::from(0u8), |value, (index, byte)| {
            value + (BigUint::from(*byte) << (index * 8))
        })
    }

    fn native(value: BigUint) -> Value {
        Value::Native(canonical_field(&value.to_str_radix(10)).unwrap())
    }

    #[test]
    fn packed_returns_expand_across_the_31_32_byte_boundary() {
        let view = return_view();
        let names = (0..5).map(|index| format!("result_{index}")).collect::<Vec<_>>();
        let returns = names
            .iter()
            .map(|name| (name.as_str(), "Native", "public"))
            .collect::<Vec<_>>();
        validate_return_views_specs(std::slice::from_ref(&view), returns).unwrap();

        let left = (0..32).map(|index| (index as u8).wrapping_mul(7)).collect::<Vec<_>>();
        let right = (0..32).map(|index| (index as u8).wrapping_mul(11)).collect::<Vec<_>>();
        let values = vec![
            ("result_0".into(), Value::Native(canonical_field("1").unwrap())),
            ("result_1".into(), native(BigUint::from(left[31]))),
            ("result_2".into(), native(pack(&left[..31]))),
            ("result_3".into(), native(BigUint::from(right[31]))),
            ("result_4".into(), native(pack(&right[..31]))),
        ];
        let reconstructed = reconstruct_return_views(&[view], &values).unwrap();
        let expected_bytes = |bytes: &[u8]| {
            json!({"kind":"bytes", "values":bytes.iter().copied().map(u64::from).collect::<Vec<_>>()})
        };
        assert_eq!(reconstructed[0].1["fields"][0]["value"], json!({"kind":"bool", "value":true}));
        assert_eq!(reconstructed[0].1["fields"][1]["value"]["fields"][0]["value"], expected_bytes(&left));
        assert_eq!(reconstructed[0].1["fields"][2]["value"]["fields"][0]["value"], expected_bytes(&right));

        let mut too_wide = values;
        too_wide[1].1 = native(BigUint::from(256u16));
        assert!(reconstruct_return_views(&[return_view()], &too_wide)
            .unwrap_err()
            .to_string()
            .contains("declared width"));
    }

    #[test]
    fn packed_return_validation_rejects_non_byte_schema_ranges() {
        let mut view = return_view();
        view.packed_bytes_fields[0].leaf_offset = 0;
        let names = (0..5).map(|index| format!("result_{index}")).collect::<Vec<_>>();
        let returns = names
            .iter()
            .map(|name| (name.as_str(), "Native", "public"))
            .collect::<Vec<_>>();
        assert!(validate_return_views_specs(&[view], returns).is_err());
    }

    #[test]
    fn packed_return_validation_rejects_zero_length_ranges() {
        let mut view = return_view();
        view.packed_bytes_fields[0].byte_length = 0;
        let names = (0..5).map(|index| format!("result_{index}")).collect::<Vec<_>>();
        let returns = names
            .iter()
            .map(|name| (name.as_str(), "Native", "public"))
            .collect::<Vec<_>>();
        assert!(validate_return_views_specs(&[view], returns).is_err());
    }

    #[test]
    fn packed_return_validation_rejects_out_of_schema_ranges_before_width_allocation() {
        let mut view = return_view();
        view.packed_bytes_fields[0].leaf_offset = usize::MAX;
        let names = (0..5).map(|index| format!("result_{index}")).collect::<Vec<_>>();
        let returns = names
            .iter()
            .map(|name| (name.as_str(), "Native", "public"))
            .collect::<Vec<_>>();
        assert!(validate_return_views_specs(&[view], returns).is_err());

        let mut view = return_view();
        view.packed_bytes_fields[0].byte_length = usize::MAX;
        let names = (0..5).map(|index| format!("result_{index}")).collect::<Vec<_>>();
        let returns = names
            .iter()
            .map(|name| (name.as_str(), "Native", "public"))
            .collect::<Vec<_>>();
        assert!(validate_return_views_specs(&[view], returns).is_err());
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
        let names = (0..5).map(|index| format!("result_{index}")).collect::<Vec<_>>();
        let returns = names
            .iter()
            .map(|name| (name.as_str(), "Native", "public"))
            .collect::<Vec<_>>();
        assert!(validate_return_views_specs(&[view], returns).is_err());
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
                    Value::OpaqueBytes(_) => aligned_opaque_bytes(&value).unwrap(),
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

            assert!(
                schema
                    .from_native_leaves_json(&[json!("0"), json!("0")])
                    .is_err()
            );
            assert!(schema
                .encode_json_value(br#"{"kind":"tuple","items":[{"kind":"bool","value":false},{"kind":"opaqueBytes","values":[1]}]}"#)
                .is_err());
            assert!(schema.decode_wire(&[]).is_err());
        }
    }

    #[test]
    fn optional_opaque_return_views_reject_wrong_schema_carriers_and_payloads() {
        let view = optional_opaque_view("OpaqueBytes", "O");
        let mut invalid_schema = optional_opaque_schema("OpaqueBytes", "O");
        invalid_schema["layout"]["items"][1]["type"] = json!("OpaqueSecret");
        assert!(Schema::from_json(&serde_json::to_vec(&invalid_schema).unwrap()).is_err());

        assert!(
            validate_return_views_specs(
                std::slice::from_ref(&view),
                [
                    ("result_is_some", "Native", "public"),
                    ("result_value", "OpaqueString", "public"),
                ],
            )
            .is_err()
        );

        let values = vec![
            (
                "result_is_some".into(),
                Value::Native(canonical_field("0").unwrap()),
            ),
            ("result_value".into(), Value::OpaqueString("wrong".into())),
        ];
        assert!(reconstruct_return_views(&[view], &values).is_err());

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
        assert!(
            schema
                .validate_value_json(&serde_json::to_vec(&malformed).unwrap())
                .is_err()
        );
    }
}

mod shielded;
pub use shielded::ShieldedAction;

pub struct Execution {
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
    #[cfg(feature = "zkir-330")]
    paged_publish: bool,
    #[cfg(feature = "zkir-330")]
    native_relation: Option<Json>,
}
impl Execution {
    /// Ordered descriptors staged by receiveShielded, sendShielded and
    /// sendImmediateShielded. These are local inputs to offer construction.
    /// Check the execution before using them. Claims alone do not imply settlement.
    pub fn shielded_actions(&self) -> &[ShieldedAction] {
        &self.shielded_actions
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
            .map(|key| probe_expression(key, plan, env, deferred_outputs))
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
        Instruction::ListPushFrontCoin {
            keys,
            nonce,
            color,
            amount,
            commitment,
            ..
        } => {
            if let Some(input) = probe_paths(keys, plan, env, deferred_outputs)? {
                Ok(Some(input))
            } else {
                probe_expressions(
                    [nonce, color, amount, commitment],
                    plan,
                    env,
                    deferred_outputs,
                )
            }
        }
        Instruction::ListPushFrontCoinTo {
            keys,
            nonce,
            color,
            amount,
            is_contract,
            recipient,
            commitment,
            ..
        } => {
            if let Some(input) = probe_paths(keys, plan, env, deferred_outputs)? {
                Ok(Some(input))
            } else {
                probe_expressions(
                    [nonce, color, amount, is_contract, recipient, commitment],
                    plan,
                    env,
                    deferred_outputs,
                )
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
        } => {
            probe_expressions(
                keys.iter()
                    .map(|part| &part.expression)
                    .chain(expressions.iter()),
                plan,
                env,
                deferred_outputs,
            )
        }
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
        Instruction::SpendShieldedInput { nonce, color, amount, mt_index, nullifier, .. } =>
            probe_expressions([nonce, color, amount, mt_index, nullifier], plan, env, deferred_outputs),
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
        Instruction::ReceiveShieldedToMap {
            keys,
            nonce,
            color,
            amount,
            commitment,
            ..
        } => {
            if let Some(input) = probe_paths(keys, plan, env, deferred_outputs)? {
                Ok(Some(input))
            } else {
                probe_expressions(
                    [nonce, color, amount, commitment],
                    plan,
                    env,
                    deferred_outputs,
                )
            }
        }
        Instruction::ReceiveShielded { nonce, color, amount, commitment }
        | Instruction::WriteShieldedCoinCell {
            nonce,
            color,
            amount,
            commitment,
            ..
        } => probe_expressions(
            [nonce, color, amount, commitment],
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::InsertShieldedCoinMap {
            keys,
            key,
            nonce,
            color,
            amount,
            is_contract,
            recipient,
            commitment,
            ..
        } => {
            if let Some(input) = probe_paths(keys, plan, env, deferred_outputs)? {
                Ok(Some(input))
            } else {
                probe_expressions(
                    key.expressions().iter().chain([
                        nonce, color, amount, is_contract, recipient, commitment,
                    ]),
                    plan,
                    env,
                    deferred_outputs,
                )
            }
        }
        Instruction::InsertShieldedCoinSet {
            slot: _,
            keys,
            nonce,
            color,
            amount,
            commitment,
        } => {
            if let Some(input) = probe_paths(keys, plan, env, deferred_outputs)? {
                Ok(Some(input))
            } else {
                probe_expressions([nonce, color, amount, commitment], plan, env, deferred_outputs)
            }
        }
        Instruction::OutputShielded { nonce, color, amount, is_contract, recipient, commitment }
        | Instruction::WriteShieldedCoinCellTo {
            nonce,
            color,
            amount,
            is_contract,
            recipient,
            commitment,
            ..
        } => probe_expressions(
            [nonce, color, amount, is_contract, recipient, commitment],
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::InsertShieldedCoinSetTo {
            slot: _,
            keys,
            nonce,
            color,
            amount,
            is_contract,
            recipient,
            commitment,
        } => {
            if let Some(input) = probe_paths(keys, plan, env, deferred_outputs)? {
                Ok(Some(input))
            } else {
                probe_expressions(
                    [nonce, color, amount, is_contract, recipient, commitment],
                    plan,
                    env,
                    deferred_outputs,
                )
            }
        }
        Instruction::SpendShieldedFromMap {
            nonce,
            color,
            amount,
            recipient,
            nullifier,
            output_commitment,
        } => probe_expressions(
            [
                nonce,
                color,
                amount,
                recipient,
                nullifier,
                output_commitment,
            ],
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::SendShieldedFromMap {
            nonce,
            color,
            input_amount,
            send_amount,
            recipient,
            recipient_is_contract: _,
            nullifier,
            output_commitment,
            change_commitment,
        } => probe_expressions(
            [
                nonce,
                color,
                input_amount,
                send_amount,
                recipient,
                nullifier,
                output_commitment,
                change_commitment,
            ],
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::MergeShieldedFromMap {
            nonce_a,
            color_a,
            amount_a,
            nonce_b,
            color_b,
            amount_b,
            output_nonce,
            output_color,
            output_amount,
            nullifier_a,
            nullifier_b,
            output_commitment,
            staged_commitment,
        } => probe_expressions(
            [
                nonce_a,
                color_a,
                amount_a,
                nonce_b,
                color_b,
                amount_b,
                output_nonce,
                output_color,
                output_amount,
                nullifier_a,
                nullifier_b,
                output_commitment,
            ].into_iter().chain(staged_commitment),
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::RelayShieldedImmediate {
            nonce,
            color,
            amount,
            recipient,
            input_commitment,
            nullifier,
            output_commitment,
        } => probe_expressions(
            [
                nonce,
                color,
                amount,
                recipient,
                input_commitment,
                nullifier,
                output_commitment,
            ],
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
        Instruction::CounterLessThan {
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
        validate_plan_cell_alignments(plan)?;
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
                input_value(&input.ty, json)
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
    prepare_with_context_and_block_time(plan, inputs, context, params, true)
}

pub(crate) fn prepare_with_context_and_block_time(
    plan: &Plan,
    inputs: &BTreeMap<String, Json>,
    context: QueryContext<Db>,
    params: &LedgerParameters,
    has_block_time: bool,
) -> Result<Execution> {
    finish_preparation(PreparationCursor::from_context(
        plan,
        inputs,
        context,
        params,
        has_block_time,
    )?)
}

fn finish_preparation(mut cursor: PreparationCursor) -> Result<Execution> {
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
                    activity_schedule.extend(
                        impact_field_counts(operation.as_ref(), plan)?
                            .into_iter()
                            .map(Some),
                    );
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
                        let access_path = static_state_path_before(plan, index, Some(guard))?;
                        if alignment == "u128"
                            || access_path.is_some_and(|(slot, _)| {
                                plan.state
                                    .get(slot as usize)
                                    .is_some_and(|state| state.cell_alignment.is_some())
                            })
                        {
                            validate_cell_alignment_access(
                                plan,
                                access_path,
                                &read_type,
                                alignment,
                            )?;
                        }
                        if read_type == ScalarType::OpaqueString {
                            ensure!(
                                alignment == "compress",
                                "OpaqueString read requires Compress alignment"
                            );
                            let (slot, keys) = previous_index
                                .as_ref()
                                .ok_or_else(|| anyhow!("OpaqueString read has no state path"))?;
                            validate_scalar_storage_type(plan, *slot, keys.len(), &read_type)?;
                        }
                        if let Some(length) = byte_alignment_length(alignment)? {
                            ensure!(
                                read_type.bytes_length() == Some(length),
                                "inactive byte read alignment mismatch"
                            );
                            validate_byte_read_projections(read, &read_type)?;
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
                                matches!(alignment.as_str(), "field" | "bit" | "u64" | "u128"),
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
                                .map(|field| inactive_read_value(record_type_name(&field.ty)?.as_ref()))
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
                                    .map(|field| inactive_read_value(record_type_name(&field.ty)?.as_ref()))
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
                        let value = evaluate(key, &env)?;
                        validate_ledger_key_value(&key_type, &value)?;
                        aligned(&value, key_alignment(&key_type).as_ref())
                    })
                    .transpose()?;
                let mut path = vec![Key::Value(
                    field_value(Fr::from(*slot as u64))
                        .try_into()
                        .map_err(|_| anyhow!("invalid native index key"))?,
                )];
                if let Some(key) = map_key.as_ref() {
                    path.push(Key::Value(
                        key.clone()
                            .try_into()
                            .map_err(|_| anyhow!("invalid native map key"))?,
                    ));
                }
                current_index = Some((*slot, map_key.into_iter().collect::<Vec<_>>()));
                Op::Idx {
                    cached: false,
                    push_path: *push_path,
                    path: path.into_iter().collect(),
                }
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
                let record = checked_typed_record_schema(schema)?;
                let fields = record_values_from_expressions(&record, expressions, &env)?;
                let key = aligned_record_value(&record, &fields)?;
                let (_, mut values) = native_index(plan, *slot, keys, false, &env)?;
                let mut path = vec![Key::Value(
                    field_value(Fr::from(*slot as u64))
                        .try_into()
                        .map_err(|_| anyhow!("invalid native index key"))?,
                )];
                path.extend(values.iter().map(|value| {
                    value
                        .clone()
                        .try_into()
                        .map(Key::Value)
                        .map_err(|_| anyhow!("invalid native map key"))
                }).collect::<Result<Vec<_>>>()?);
                path.push(Key::Value(
                    key.clone()
                        .try_into()
                        .map_err(|_| anyhow!("invalid native record Map key"))?,
                ));
                values.push(key);
                current_index = Some((*slot, values));
                Op::Idx {
                    cached: false,
                    push_path: false,
                    path: path.into_iter().collect(),
                }
            }
            Instruction::New => Op::New,
            Instruction::Push {
                storage,
                expression,
                alignment,
            } => {
                let value = evaluate(expression, &env)?;
                if *storage {
                    validate_storage_scalar_type(&value.scalar_type())?;
                }
                if *storage
                    && (alignment == "u128"
                        || plan
                            .state
                            .iter()
                            .any(|state| state.cell_alignment.is_some()))
                {
                    let root_slot = direct_root_storage_slot(plan, index, instruction_guard)?;
                    let has_declared_alignment = root_slot.is_some_and(|slot| {
                        plan.state
                            .get(slot as usize)
                            .is_some_and(|state| state.cell_alignment.is_some())
                    });
                    if alignment == "u128" || has_declared_alignment {
                        validate_cell_alignment_access(
                            plan,
                            root_slot.map(|slot| (slot, 0)),
                            &value.scalar_type(),
                            alignment,
                        )?;
                    }
                }
                if *storage && matches!(&value, Value::OpaqueBytes(_) | Value::OpaqueString(_)) {
                    let ty = value.scalar_type();
                    opaque_compressed_storage_path(plan, index, instruction_guard, &ty)?;
                }
                #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
                ensure!(
                    !matches!(&value, Value::Foreign(_)),
                    "foreign pushes require a typed field schema"
                );
                Op::Push {
                    storage: *storage,
                    value: StateValue::Cell(Sp::new(aligned(&value, alignment)?))
                        .try_into_checked()
                        .map_err(|_| anyhow!("invalid native pushed value"))?,
                }
            }
            Instruction::PushFields {
                storage,
                expressions,
                schema,
            } => {
                if *storage && plan.state.iter().any(|state| state.cell_alignment.is_some()) {
                    if let Some(slot) = direct_root_storage_slot(plan, index, instruction_guard)? {
                        ensure!(
                            !plan.state.get(slot as usize)
                                .is_some_and(|state| state.cell_alignment.is_some()),
                            "byte-aligned UInt128 Cell requires a scalar u128 push"
                        );
                    }
                }
                if let Some(name) = typed_scalar_schema_token(schema) {
                    let ty = ScalarType::parse(name)?;
                    ensure!(
                        expressions.len() == typed_scalar_field_count(&ty)?,
                        "typed storage field count mismatch"
                    );
                    let value = {
                        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
                        #[cfg(not(any(feature = "zkir-321", feature = "zkir-330")))]
                        {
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
                        checked_typed_record_schema(schema)?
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
                let access_path = previous_index
                    .as_ref()
                    .map(|(slot, keys)| (*slot, keys.len()))
                    .or(static_state_path_before(plan, index, instruction_guard)?);
                if alignment == "u128"
                    || access_path.is_some_and(|(slot, _)| {
                        plan.state
                            .get(slot as usize)
                            .is_some_and(|state| state.cell_alignment.is_some())
                    })
                {
                    validate_cell_alignment_access(plan, access_path, &read_type, alignment)?;
                }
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
                                    tree_schema_at_path(plan, *slot, keys.len())?.get("counter")
                                        == Some(&Json::Bool(true)),
                                    "counter read path schema mismatch"
                                );
                            }
                            if read_type.bytes_length().is_some() {
                                validate_byte_read_projections(read, &read_type)?;
                            }
                            if (keys.len() == 1 && ordinary_record_map_schema(plan, *slot).is_some())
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
                #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
                ensure!(
                    !matches!(&value, Value::Foreign(_)),
                    "foreign comparisons require a typed field schema"
                );
                if !env.contains_key(&read.name) {
                    env.insert(read.name.clone(), value.clone());
                    produced.push(read.name.clone());
                }
                #[allow(unused_mut)]
                let mut paged_comparison = None;
                #[cfg(feature = "zkir-330")]
                if read_type == ScalarType::OpaqueBytes && alignment == "field" {
                    let Some((slot, keys)) = previous_index.as_ref() else {
                        bail!("published OpaqueBytes read lacks root Cell path")
                    };
                    ensure!(keys.is_empty(), "published OpaqueBytes read requires a root Cell");
                    let Value::OpaqueBytes(bytes) = &value else {
                        bail!("published OpaqueBytes comparison requires bytes")
                    };
                    let read_state = if has_written { &prefix_context.state } else { &context.state };
                    ensure!(opaque_paged::read_declared(plan, read_state, *slot as usize)?.is_some(),
                        "published OpaqueBytes read lacks declared pages");
                    paged_comparison = Some(field_value(opaque_paged::transcript(bytes)?));
                }
                #[cfg(feature = "zkir-330")]
                if read_type == ScalarType::OpaqueBytes && alignment == "compress" {
                    if let Some((slot, keys)) = previous_index.as_ref()
                        && keys.is_empty()
                    {
                        if has_written {
                            advance_native_state_prefix(
                                prefix_context,
                                &program,
                                &mut materialized_prefix,
                                mutation_boundary,
                                cost,
                            )?;
                        }
                        let read_context = if has_written { &prefix_context } else { &context };
                        let stored = read_state_aligned(read_context, *slot, keys)?;
                        if stored.alignment == Alignment::singleton(AlignmentAtom::Field) {
                            ensure!(opaque_paged::read_uploaded(&read_context.state, *slot as usize)?.is_some(),
                                "paged opaque Field root lacks a finalized sidecar");
                            let Value::OpaqueBytes(bytes) = &value else {
                                bail!("paged opaque comparison requires OpaqueBytes")
                            };
                            paged_comparison =
                                Some(field_value(opaque_paged::transcript(bytes)?));
                        }
                    }
                }
                let comparison = match paged_comparison {
                    Some(value) => value,
                    None => aligned(&value, alignment)?,
                };
                event = Some(read_event(read, true, env, produced));
                Op::Popeq {
                    cached: false,
                    result: comparison,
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
                    let value = read_state_aligned(read_context, *slot, keys)?;
                    let decoded = decode_state_cell(&value, &read.ty, "field")?;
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
                    let value = read_state_aligned(read_context, *slot, keys)?;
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
                let StateValue::Map(ref map) = read_state_value(read_context, *slot, &values)?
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
                let StateValue::Map(ref map) = read_state_value(read_context, *slot, &values)?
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
                let tree_state = read_state_value(read_context, *slot, &values)?;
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
                    n: (keys.len() + 2).try_into()?,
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
                let tree_state = read_state_value(read_context, *slot, &values)?;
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
                    n: (keys.len() + 1 + usize::from(historic)).try_into()?,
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
                    let value =
                        decode_state_cell(&head, ty_name, &scalar_storage_alignment(&ty))?;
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
                    n: (keys.len() + 2).try_into()?,
                }
            }
            Instruction::ListPopFront { slot, keys } => {
                let schema = list_element_schema_at_path(plan, *slot, keys.len())?;
                let (index, values) = native_index(plan, *slot, keys, true, &env)?;
                native_list_value(
                    if has_written {
                        &prefix_context
                    } else {
                        &context
                    },
                    *slot,
                    &values,
                    schema,
                )?;
                // On an empty List the Ledger fragment replaces the node with its Null tail.
                program.extend([index, Op::Dup { n: 0 }, list_index(2), Op::Pop, list_index(1)]);
                has_written = true;
                Op::Ins {
                    cached: false,
                    n: (keys.len() + 1).try_into()?,
                }
            }
            Instruction::MapRemove { slot, keys } => {
                let (_, parents) = keys
                    .split_last()
                    .ok_or_else(|| anyhow!("map removal requires a key"))?;
                let (_, values) = native_index(plan, *slot, keys, false, &env)?;
                let (index, _) = native_index(plan, *slot, parents, true, &env)?;
                program.extend([
                    index,
                    push_native_state(
                        StateValue::Cell(Sp::new(values.last().expect("nonempty path").clone())),
                        false,
                    )?,
                    Op::Rem { cached: false },
                ]);
                has_written = true;
                Op::Ins {
                    cached: false,
                    n: keys.len().try_into()?,
                }
            }
            Instruction::MapRemoveRecord {
                slot,
                keys,
                schema,
                expressions,
            } => {
                let (index, _) = native_index(plan, *slot, keys, true, &env)?;
                let record = checked_typed_record_schema(schema)?;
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
                    n: (keys.len() + 1).try_into()?,
                }
            }
            Instruction::ListReset { slot, keys } => {
                list_element_schema_at_path(plan, *slot, keys.len())?;
                let (_, values) = native_index(plan, *slot, keys, false, &env)?;
                if let Some((_, parents)) = keys.split_last() {
                    let (index, _) = native_index(plan, *slot, parents, true, &env)?;
                    program.push(index);
                    program.push(push_native_state(
                        StateValue::Cell(Sp::new(values.last().expect("nonempty path").clone())),
                        false,
                    )?);
                } else {
                    program.push(push_native_state(
                        StateValue::Cell(Sp::new(field_value(Fr::from(*slot as u64)))),
                        false,
                    )?);
                }
                program.push(push_native_state(empty_native_list(), true)?);
                has_written = true;
                Op::Ins {
                    cached: false,
                    n: (keys.len() + 1).try_into()?,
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
                let key = if let Some((_, parents)) = keys.split_last() {
                    let (_, mut values) = native_index(plan, *slot, keys, false, &env)?;
                    let (parent, _) = native_index(plan, *slot, parents, true, &env)?;
                    program.push(parent);
                    values.pop().expect("nonempty MerkleTree path")
                } else {
                    field_value(Fr::from(*slot as u64))
                };
                program.extend([
                    push_native_state(StateValue::Cell(Sp::new(key)), false)?,
                    push_native_state(
                        merkle_tree_default_state(*depth, historic, *empty_history),
                        true,
                    )?,
                ]);
                has_written = true;
                Op::Ins {
                    cached: false,
                    n: (keys.len() + 1).try_into()?,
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
                let tree_state = read_state_value(read_context, *slot, &values)?;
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
                    n: (keys.len() + 3).try_into()?,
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
            Instruction::ReceiveShielded { nonce, color, amount, commitment }
            | Instruction::OutputShielded { nonce, color, amount, commitment, .. } => {
                let coin = shielded::coin(nonce, color, amount, env)?;
                let (kind, recipient) = match instruction {
                    Instruction::OutputShielded { is_contract, recipient, .. } => (
                        ShieldedClaimKind::Spend,
                        explicit_shielded_recipient(is_contract, recipient, env)?,
                    ),
                    _ => (ShieldedClaimKind::Receive, Recipient::Contract(context.address)),
                };
                let digest = claim_hash_output(evaluate(commitment, env)?, "shielded output commitment")?;
                shielded::stage_output(shielded_actions, context, coin, recipient, digest)?;
                shielded::append_claim(program, kind, digest)
            }
            Instruction::SpendShieldedInput { nonce, color, amount, mt_index, immediate, nullifier } => {
                let coin = shielded::coin(nonce, color, amount, env)?;
                if !immediate {
                    let (_, key) = validate_shielded_spend_layout(plan, index, nonce, color, amount)?;
                    ensure!(
                        claim_hash_output(evaluate(&key.expression, env)?, "shielded input key")? == coin.nonce.0,
                        "shielded input nonce differs from its Map key"
                    );
                }
                let Value::UInt { number, maximum } = evaluate(mt_index, env)? else {
                    bail!("shielded input index must be UInt64")
                };
                ensure!(maximum == u64::MAX.into(), "shielded input index must be UInt64");
                let digest = claim_hash_output(evaluate(nullifier, env)?, "shielded input nullifier")?;
                shielded::stage_input(shielded_actions, context, coin, number.try_into()?, *immediate, digest)?;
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
            Instruction::InsertShieldedCoinMap {
                slot,
                keys,
                key,
                nonce,
                color,
                amount,
                commitment,
                ..
            } => {
                let (_, key_layout) = booked_coin_map_layout(plan, *slot, keys, key)?;
                let coin = ShieldedCoinInfo {
                    nonce: Nonce(claim_hash_output(
                        evaluate(nonce, &env)?,
                        "shielded coin nonce",
                    )?),
                    type_: ShieldedTokenType(claim_hash_output(
                        evaluate(color, &env)?,
                        "shielded coin color",
                    )?),
                    value: unshielded_amount(amount, &env)?,
                };
                let recipient = booked_coin_recipient(i, &context, &env)?;
                let key = key_layout.aligned(&env)?;
                let expected_commitment =
                    claim_hash_output(evaluate(commitment, &env)?, "shielded coin commitment")?;
                let coin_commitment = coin.commitment(&recipient);
                ensure!(
                    coin_commitment.0 == expected_commitment,
                    "shielded coin Map commitment mismatch"
                );
                let qualified =
                    qualify_booked_coin_for(&context, &coin, &recipient).ok_or_else(|| {
                        anyhow!(
                            "shielded coin Map commitment is absent from the current transaction"
                        )
                    })?;
                ensure!(
                    context.call_context.com_indices.get(&coin_commitment)
                        == Some(&qualified.mt_index),
                    "shielded coin Map transaction index mismatch"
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
                let current = if has_written {
                    &prefix_context
                } else {
                    &context
                };
                let (_, parent_keys) = native_index(plan, *slot, keys, false, &env)?;
                if !parent_keys.is_empty() {
                    ensure!(
                        matches!(read_state_value(current, *slot, &parent_keys)?, StateValue::Map(_)),
                        "shielded coin Map parent is not a Map"
                    );
                }
                let insert_final = if keys.len() > 5 {
                    let mut map_ops = deep_booked_coin_map_insert_ops(
                        *slot,
                        &parent_keys,
                        &key,
                        &coin,
                        coin_commitment,
                    )?;
                    let insert_final = map_ops
                        .pop()
                        .ok_or_else(|| anyhow!("deep booked coin Map fragment is empty"))?;
                    program.extend(map_ops);
                    insert_final
                } else {
                    let mut path = vec![Key::Value(
                        AlignedValue::from(u8::try_from(*slot)?)
                            .try_into()
                            .map_err(|_| anyhow!("invalid shielded coin Map slot"))?,
                    )];
                    for parent_key in &parent_keys {
                        path.push(Key::Value(
                            parent_key
                                .clone()
                                .try_into()
                                .map_err(|_| anyhow!("invalid shielded coin Map parent key"))?,
                        ));
                    }
                    let mut map_ops = onchain_runtime::program_fragments::Map_insert_coin!(
                        path,
                        false,
                        AlignedValue,
                        ShieldedCoinInfo,
                        key,
                        coin,
                        recipient
                    );
                    ensure!(
                        map_ops.len() == 10,
                        "shielded coin Map fragment operation count changed"
                    );
                    let Some(Op::Dup { n }) = map_ops.get_mut(2) else {
                        bail!("shielded coin Map fragment has no context lookup duplicate")
                    };
                    *n = u8::try_from(5 + 2 * keys.len())?;
                    ensure!(
                        matches!(map_ops.get(9), Some(Op::Ins { cached: true, n }) if usize::from(*n) == keys.len() + 1),
                        "shielded coin Map fragment final insertion depth changed"
                    );
                    let insert_final = map_ops[9].clone();
                    program.extend(map_ops.into_iter().take(9));
                    insert_final
                };
                has_written = true;
                insert_final
            }
            Instruction::ReceiveShieldedToMap {
                slot,
                keys,
                nonce,
                color,
                amount,
                commitment,
            } => {
                validate_shielded_receive_to_map_path(plan, *slot, keys)?;
                let coin = ShieldedCoinInfo {
                    nonce: Nonce(claim_hash_output(
                        evaluate(nonce, &env)?,
                        "shielded coin nonce",
                    )?),
                    type_: ShieldedTokenType(claim_hash_output(
                        evaluate(color, &env)?,
                        "shielded coin color",
                    )?),
                    value: unshielded_amount(amount, &env)?,
                };
                let recipient = Recipient::Contract(context.address);
                let source_commitment =
                    claim_hash_output(evaluate(commitment, &env)?, "shielded receive commitment")?;
                let coin_commitment = coin.commitment(&recipient);
                ensure!(
                    coin_commitment.0 == source_commitment,
                    "shielded receive commitment mismatch"
                );
                context
                    .qualify(&coin)
                    .ok_or_else(|| anyhow!("shielded receive commitment is absent from context"))?;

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
                let (_, parent_keys) = native_index(plan, *slot, keys, false, &env)?;
                let coin_state = read_state_value(read_context, *slot, &parent_keys)?;
                let StateValue::Map(coins) = &coin_state else {
                    bail!("shielded receive parent is not a Map")
                };
                let key = AlignedValue::from(coin.nonce);
                ensure!(
                    coins.get(&key).is_none(),
                    "shielded receive nonce already exists"
                );

                let mut path = vec![Key::Value(
                    AlignedValue::from(u8::try_from(*slot)?)
                        .try_into()
                        .map_err(|_| anyhow!("invalid shielded receive Map slot"))?,
                )];
                for parent_key in &parent_keys {
                    path.push(Key::Value(
                        parent_key
                            .clone()
                            .try_into()
                            .map_err(|_| anyhow!("invalid shielded receive parent key"))?,
                    ));
                }
                let mut map_ops = onchain_runtime::program_fragments::Map_insert_coin!(
                    path,
                    false,
                    AlignedValue,
                    ShieldedCoinInfo,
                    key,
                    coin,
                    recipient
                );
                ensure!(
                    map_ops.len() == 10,
                    "shielded receive Map fragment operation count changed"
                );
                map_ops[2] = Op::Dup {
                    n: u8::try_from(5 + 2 * keys.len())?,
                };
                ensure!(
                    matches!(map_ops.get(9), Some(Op::Ins { cached: true, n }) if usize::from(*n) == keys.len() + 1),
                    "shielded receive insertion depth changed"
                );
                let insert_final = map_ops[9].clone();
                program.extend(
                    onchain_runtime::program_fragments::kernel_claim_zswap_coin_receive!(
                        (),
                        (),
                        coin_commitment
                    ),
                );
                program.extend(map_ops.into_iter().take(9));
                has_written = true;
                insert_final
            }
            Instruction::WriteShieldedCoinCell {
                slot,
                nonce,
                color,
                amount,
                commitment,
            }
            | Instruction::WriteShieldedCoinCellTo {
                slot,
                nonce,
                color,
                amount,
                commitment,
                ..
            } => {
                validate_shielded_coin_cell(plan, *slot)?;
                let coin = ShieldedCoinInfo {
                    nonce: Nonce(claim_hash_output(
                        evaluate(nonce, &env)?,
                        "shielded coin nonce",
                    )?),
                    type_: ShieldedTokenType(claim_hash_output(
                        evaluate(color, &env)?,
                        "shielded coin color",
                    )?),
                    value: unshielded_amount(amount, &env)?,
                };
                let recipient = booked_coin_recipient(i, &context, &env)?;
                let expected_commitment =
                    claim_hash_output(evaluate(commitment, &env)?, "shielded coin commitment")?;
                let coin_commitment = coin.commitment(&recipient);
                ensure!(
                    coin_commitment.0 == expected_commitment,
                    "shielded coin Cell commitment mismatch"
                );
                let qualified = qualify_booked_coin_for(&context, &coin, &recipient).ok_or_else(
                    || anyhow!("shielded coin Cell commitment is absent from the current transaction"),
                )?;
                ensure!(
                    context.call_context.com_indices.get(&coin_commitment)
                        == Some(&qualified.mt_index),
                    "shielded coin Cell transaction index mismatch"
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
                let current = if has_written {
                    &prefix_context
                } else {
                    &context
                };
                ensure!(
                    matches!(read_state_value(current, *slot, &[])?, StateValue::Cell(_)),
                    "shielded coin destination is not a Cell"
                );
                let path = vec![Key::Value(
                    AlignedValue::from(u8::try_from(*slot)?)
                        .try_into()
                        .map_err(|_| anyhow!("invalid shielded coin Cell slot"))?,
                )];
                let [
                    _,
                    slot_push,
                    duplicate,
                    commitment_push,
                    lookup,
                    coin_push,
                    swap,
                    concatenate,
                    insert,
                    _,
                ] = onchain_runtime::program_fragments::Cell_write_coin!(
                    path,
                    false,
                    QualifiedInfo,
                    coin,
                    recipient
                );
                program.extend([
                    slot_push,
                    duplicate,
                    commitment_push,
                    lookup,
                    coin_push,
                    swap,
                    concatenate,
                ]);
                has_written = true;
                insert
            }
            Instruction::ListPushFrontCoin {
                slot,
                keys,
                schema,
                nonce,
                color,
                amount,
                commitment,
            }
            | Instruction::ListPushFrontCoinTo {
                slot,
                keys,
                schema,
                nonce,
                color,
                amount,
                commitment,
                ..
            } => {
                validate_shielded_coin_list(plan, *slot, keys, schema)?;
                let coin = ShieldedCoinInfo {
                    nonce: Nonce(claim_hash_output(
                        evaluate(nonce, &env)?,
                        "qualified coin List nonce",
                    )?),
                    type_: ShieldedTokenType(claim_hash_output(
                        evaluate(color, &env)?,
                        "qualified coin List color",
                    )?),
                    value: unshielded_amount(amount, &env)?,
                };
                let recipient = booked_coin_recipient(i, &context, &env)?;
                let expected_commitment = claim_hash_output(
                    evaluate(commitment, &env)?,
                    "qualified coin List commitment",
                )?;
                let coin_commitment = coin.commitment(&recipient);
                ensure!(
                    coin_commitment.0 == expected_commitment,
                    "qualified coin List commitment mismatch"
                );
                let qualified = qualify_booked_coin_for(&context, &coin, &recipient).ok_or_else(
                    || anyhow!("qualified coin List commitment is absent from the current transaction"),
                )?;
                ensure!(
                    context.call_context.com_indices.get(&coin_commitment)
                        == Some(&qualified.mt_index),
                    "qualified coin List transaction index mismatch"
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
                let current = if has_written {
                    &prefix_context
                } else {
                    &context
                };
                let (_, parent_keys) = native_index(plan, *slot, keys, false, &env)?;
                native_list_value(
                    current,
                    *slot,
                    &parent_keys,
                    list_element_schema_at_path(plan, *slot, keys.len())?,
                )?;
                let mut operations = if parent_keys.len() > 4 {
                    // The pinned fragment's context Dup only fits four parent keys.
                    deep_booked_coin_list_push_ops(
                        *slot,
                        &parent_keys,
                        &coin,
                        coin_commitment,
                    )?
                } else {
                    let mut path = vec![Key::Value(
                        AlignedValue::from(u8::try_from(*slot)?)
                            .try_into()
                            .map_err(|_| anyhow!("invalid qualified coin List slot"))?,
                    )];
                    path.extend(
                        parent_keys
                            .iter()
                            .cloned()
                            .map(|key| {
                                key.try_into().map(Key::Value).map_err(|_| {
                                    anyhow!("invalid qualified coin List parent key")
                                })
                            })
                            .collect::<Result<Vec<_>>>()?,
                    );
                    let path_length = path.len();
                    let mut operations = Vec::from(
                        onchain_runtime::program_fragments::List_push_front_coin!(
                            path,
                            false,
                            QualifiedInfo,
                            coin,
                            recipient
                        ),
                    );
                    ensure!(
                        matches!(
                            operations.get(4),
                            Some(Op::Push {
                                storage: false,
                                value: StateValue::Cell(_),
                            })
                        ) && matches!(
                            operations.get(5),
                            Some(Op::Push {
                                storage: true,
                                value: StateValue::Array(node),
                            }) if node.len() == 3
                        ),
                        "qualified coin List fragment initial pushes changed"
                    );
                    // Compact pushes the empty node before the index key.
                    operations.swap(4, 5);
                    let Some(Op::Dup { n }) = operations.get_mut(6) else {
                        bail!("qualified coin List fragment has no context lookup duplicate")
                    };
                    ensure!(
                        *n == u8::try_from(4 + 2 * path_length)?,
                        "qualified coin List fragment duplicate depth changed"
                    );
                    // This depth selects effects, while the commitment lookup needs context.
                    *n = n
                        .checked_add(1)
                        .ok_or_else(|| anyhow!("qualified coin List duplicate depth overflow"))?;
                    operations
                };
                let insert = operations
                    .pop()
                    .ok_or_else(|| anyhow!("qualified coin List operation is empty"))?;
                program.extend(operations);
                has_written = true;
                insert
            }
            Instruction::InsertShieldedCoinSet {
                slot,
                keys,
                nonce,
                color,
                amount,
                commitment,
            }
            | Instruction::InsertShieldedCoinSetTo {
                slot,
                keys,
                nonce,
                color,
                amount,
                commitment,
                ..
            } => {
                validate_shielded_coin_set(plan, *slot, keys)?;
                let coin = ShieldedCoinInfo {
                    nonce: Nonce(claim_hash_output(
                        evaluate(nonce, &env)?,
                        "shielded Set coin nonce",
                    )?),
                    type_: ShieldedTokenType(claim_hash_output(
                        evaluate(color, &env)?,
                        "shielded Set coin color",
                    )?),
                    value: unshielded_amount(amount, &env)?,
                };
                let recipient = booked_coin_recipient(i, &context, &env)?;
                let expected_commitment = claim_hash_output(
                    evaluate(commitment, &env)?,
                    "shielded Set coin commitment",
                )?;
                let coin_commitment = coin.commitment(&recipient);
                ensure!(
                    coin_commitment.0 == expected_commitment,
                    "shielded coin Set commitment mismatch"
                );
                let qualified = qualify_booked_coin_for(&context, &coin, &recipient).ok_or_else(
                    || anyhow!("shielded coin Set commitment is absent from the current transaction"),
                )?;
                let qualified_key = AlignedValue::from(qualified);
                ensure!(
                    qualified_key.alignment.fits(&qualified_key.value),
                    "shielded coin Set record alignment mismatch"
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
                let current = if has_written {
                    &prefix_context
                } else {
                    &context
                };
                let (_, parent_keys) = native_index(plan, *slot, keys, false, &env)?;
                let set_state = read_state_value(current, *slot, &parent_keys)?;
                let StateValue::Map(members) = &set_state else {
                    bail!("shielded coin Set state is not a Map")
                };
                if let Some(marker) = members.get(&qualified_key) {
                    ensure!(
                        matches!(*marker, StateValue::Null),
                        "shielded coin Set member marker is invalid"
                    );
                }

                let insert_final = if keys.len() > 5 {
                    let mut set_ops = deep_booked_coin_set_insert_ops(
                        *slot,
                        &parent_keys,
                        &coin,
                        coin_commitment,
                    )?;
                    let insert_final = set_ops
                        .pop()
                        .ok_or_else(|| anyhow!("deep booked coin Set fragment is empty"))?;
                    program.extend(set_ops);
                    insert_final
                } else {
                    let mut path = vec![Key::Value(
                        AlignedValue::from(u8::try_from(*slot)?)
                            .try_into()
                            .map_err(|_| anyhow!("invalid shielded coin Set slot"))?,
                    )];
                    path.extend(
                        parent_keys
                            .iter()
                            .cloned()
                            .map(|key| {
                                key.try_into()
                                    .map(Key::Value)
                                    .map_err(|_| anyhow!("invalid shielded coin Set parent key"))
                            })
                            .collect::<Result<Vec<_>>>()?,
                    );
                    let set_ops = onchain_runtime::program_fragments::Set_insert_coin!(
                        path,
                        false,
                        QualifiedInfo,
                        coin,
                        recipient
                    );
                    program.extend([
                        set_ops[0].clone(),
                        set_ops[1].clone(),
                        set_ops[2].clone(),
                        set_ops[3].clone(),
                        set_ops[5].clone(),
                        set_ops[6].clone(),
                        set_ops[4].clone(),
                        set_ops[7].clone(),
                        set_ops[8].clone(),
                    ]);
                    set_ops[9].clone()
                };
                has_written = true;
                insert_final
            }
            Instruction::SpendShieldedFromMap {
                nonce,
                color,
                amount,
                recipient,
                nullifier,
                output_commitment,
            } => {
                let (_, read_key) =
                    validate_shielded_spend_layout(plan, index, nonce, color, amount)?;
                let coin = ShieldedCoinInfo {
                    nonce: Nonce(claim_hash_output(
                        evaluate(nonce, &env)?,
                        "shielded spend coin nonce",
                    )?),
                    type_: ShieldedTokenType(claim_hash_output(
                        evaluate(color, &env)?,
                        "shielded spend coin color",
                    )?),
                    value: unshielded_amount(amount, &env)?,
                };
                let key = claim_hash_output(
                    evaluate(&read_key.expression, &env)?,
                    "shielded spend Map key",
                )?;
                ensure!(
                    coin.nonce.0 == key,
                    "shielded spend coin nonce differs from its Map key"
                );

                let coin_nullifier = coin.nullifier(&SenderEvidence::Contract(context.address));
                let source_nullifier =
                    claim_hash_output(evaluate(nullifier, &env)?, "shielded spend nullifier")?;
                ensure!(
                    coin_nullifier.0 == source_nullifier,
                    "shielded spend nullifier mismatch"
                );

                let recipient =
                    claim_hash_output(evaluate(recipient, &env)?, "shielded spend recipient")?;
                let output_coin =
                    coin.evolve_from(b"midnight:kernel:nonce_evolve", coin.value, coin.type_);
                let coin_commitment =
                    output_coin.commitment(&Recipient::User(PublicKey(recipient)));
                let source_commitment = claim_hash_output(
                    evaluate(output_commitment, &env)?,
                    "shielded spend output commitment",
                )?;
                ensure!(
                    coin_commitment.0 == source_commitment,
                    "shielded spend output commitment mismatch"
                );

                let nullifier_ops = onchain_runtime::program_fragments::kernel_claim_zswap_nullifier!(
                    (),
                    (),
                    coin_nullifier
                );
                let spend_ops = onchain_runtime::program_fragments::kernel_claim_zswap_coin_spend!(
                    (),
                    (),
                    coin_commitment
                );
                program.extend(nullifier_ops);
                program.extend(spend_ops[..5].iter().cloned());
                spend_ops[5].clone()
            }
            Instruction::MergeShieldedFromMap {
                nonce_a,
                color_a,
                amount_a,
                nonce_b,
                color_b,
                amount_b,
                output_nonce,
                output_color,
                output_amount,
                nullifier_a: source_nullifier_a_expr,
                nullifier_b: source_nullifier_b_expr,
                output_commitment: source_output_commitment_expr,
                staged_commitment,
            } => {
                let (_, read_key_a, read_key_b, receive_index) =
                    validate_shielded_merge_layout(
                        plan,
                        index,
                        nonce_a,
                        color_a,
                        amount_a,
                        nonce_b,
                        color_b,
                        amount_b,
                        output_nonce,
                        output_color,
                        output_amount,
                        source_output_commitment_expr,
                        staged_commitment.is_some(),
                    )?;
                let coin_a = ShieldedCoinInfo {
                    nonce: Nonce(claim_hash_output(
                        evaluate(nonce_a, &env)?,
                        "first shielded merge coin nonce",
                    )?),
                    type_: ShieldedTokenType(claim_hash_output(
                        evaluate(color_a, &env)?,
                        "first shielded merge coin color",
                    )?),
                    value: unshielded_amount(amount_a, &env)?,
                };
                let coin_b = ShieldedCoinInfo {
                    nonce: Nonce(claim_hash_output(
                        evaluate(nonce_b, &env)?,
                        "second shielded merge coin nonce",
                    )?),
                    type_: ShieldedTokenType(claim_hash_output(
                        evaluate(color_b, &env)?,
                        "second shielded merge coin color",
                    )?),
                    value: unshielded_amount(amount_b, &env)?,
                };
                let key_a = claim_hash_output(
                    evaluate(&read_key_a.expression, &env)?,
                    "first shielded merge Map key",
                )?;
                ensure!(coin_a.nonce.0 == key_a, "first merge coin nonce differs from its Map key");
                if let Some(read_key_b) = read_key_b {
                    let key_b = claim_hash_output(
                        evaluate(&read_key_b.expression, &env)?,
                        "second shielded merge Map key",
                    )?;
                    ensure!(coin_b.nonce.0 == key_b, "second merge coin nonce differs from its Map key");
                }
                ensure!(
                    coin_a.nonce != coin_b.nonce,
                    "shielded merge inputs must be distinct"
                );
                ensure!(
                    coin_a.type_ == coin_b.type_,
                    "shielded merge inputs must have the same color"
                );
                let merged_amount = coin_a
                    .value
                    .checked_add(coin_b.value)
                    .ok_or_else(|| anyhow!("shielded merge amount overflows UInt128"))?;
                ensure!(
                    u64::try_from(merged_amount).is_ok(),
                    "shielded merge exceeds UInt64 booking limit"
                );
                let merged_coin = coin_a.evolve_from(
                    b"midnight:kernel:nonce_evolve",
                    merged_amount,
                    coin_a.type_,
                );
                ensure!(
                    claim_hash_output(evaluate(output_nonce, &env)?, "shielded merge output nonce")?
                        == merged_coin.nonce.0
                        && claim_hash_output(
                            evaluate(output_color, &env)?,
                            "shielded merge output color",
                        )? == merged_coin.type_.0
                        && unshielded_amount(output_amount, &env)? == merged_amount,
                    "shielded merge derived output fields mismatch"
                );

                let nullifier_a =
                    coin_a.nullifier(&SenderEvidence::Contract(context.address));
                let source_nullifier_a = claim_hash_output(
                    evaluate(source_nullifier_a_expr, &env)?,
                    "first shielded merge nullifier",
                )?;
                let nullifier_b =
                    coin_b.nullifier(&SenderEvidence::Contract(context.address));
                let source_nullifier_b = claim_hash_output(
                    evaluate(source_nullifier_b_expr, &env)?,
                    "second shielded merge nullifier",
                )?;
                ensure!(
                    nullifier_a.0 == source_nullifier_a
                        && nullifier_b.0 == source_nullifier_b,
                    "shielded merge nullifier mismatch"
                );

                let output_commitment =
                    merged_coin.commitment(&Recipient::Contract(context.address));
                let source_output_commitment = claim_hash_output(
                    evaluate(source_output_commitment_expr, &env)?,
                    "shielded merge output commitment",
                )?;
                ensure!(
                    output_commitment.0 == source_output_commitment,
                    "shielded merge output commitment mismatch"
                );

                let receive = plan
                    .operations
                    .get(receive_index)
                    .ok_or_else(|| anyhow!("shielded merge receive is missing"))?;
                let (receive, receive_guard) = unguarded_operation(receive);
                ensure!(receive_guard.is_none(), "shielded merge receive must be unguarded");
                let Instruction::ReceiveShieldedToMap {
                    nonce,
                    color,
                    amount,
                    commitment,
                    ..
                } = receive
                else {
                    bail!("shielded merge receive is missing")
                };
                ensure!(
                    claim_hash_output(evaluate(nonce, &env)?, "shielded merge receive nonce")?
                        == merged_coin.nonce.0
                        && claim_hash_output(evaluate(color, &env)?, "shielded merge receive color")?
                            == merged_coin.type_.0
                        && unshielded_amount(amount, &env)? == merged_amount
                        && claim_hash_output(
                            evaluate(commitment, &env)?,
                            "shielded merge receive commitment",
                        )? == source_output_commitment,
                    "shielded merge receive differs from the derived output"
                );

                let nullifier_a_ops =
                    onchain_runtime::program_fragments::kernel_claim_zswap_nullifier!(
                        (),
                        (),
                        nullifier_a
                    );
                let nullifier_b_ops =
                    onchain_runtime::program_fragments::kernel_claim_zswap_nullifier!(
                        (),
                        (),
                        nullifier_b
                    );
                let output_ops =
                    onchain_runtime::program_fragments::kernel_claim_zswap_coin_spend!(
                        (),
                        (),
                        output_commitment
                    );
                if let Some(staged) = staged_commitment {
                    let commitment = coin_b.commitment(&Recipient::Contract(context.address));
                    ensure!(
                        commitment.0 == claim_hash_output(evaluate(staged, &env)?, "staged merge commitment")?,
                        "staged merge commitment mismatch"
                    );
                    let indices = &context.call_context.com_indices;
                    let staged_index = indices.get(&commitment)
                        .ok_or_else(|| anyhow!("staged merge coin is absent from context"))?;
                    let output_index = indices.get(&output_commitment)
                        .ok_or_else(|| anyhow!("staged merge output is absent from context"))?;
                    ensure!(staged_index != output_index, "staged merge and output bookings overlap");
                    program.extend(onchain_runtime::program_fragments::kernel_claim_zswap_coin_receive!(
                        (), (), commitment
                    ));
                }
                program.extend(nullifier_a_ops);
                program.extend(nullifier_b_ops);
                program.extend(output_ops[..5].iter().cloned());
                output_ops[5].clone()
            }
            Instruction::SendShieldedFromMap {
                nonce,
                color,
                input_amount,
                send_amount,
                recipient,
                recipient_is_contract,
                nullifier,
                output_commitment,
                change_commitment,
            } => {
                let (_, read_key, receive_index) = validate_shielded_send_layout(
                    plan,
                    index,
                    nonce,
                    color,
                    input_amount,
                    change_commitment,
                )?;
                let coin = ShieldedCoinInfo {
                    nonce: Nonce(claim_hash_output(
                        evaluate(nonce, &env)?,
                        "shielded send coin nonce",
                    )?),
                    type_: ShieldedTokenType(claim_hash_output(
                        evaluate(color, &env)?,
                        "shielded send coin color",
                    )?),
                    value: unshielded_amount(input_amount, &env)?,
                };
                let key = claim_hash_output(
                    evaluate(&read_key.expression, &env)?,
                    "shielded send Map key",
                )?;
                ensure!(
                    coin.nonce.0 == key,
                    "shielded send coin nonce differs from its Map key"
                );
                let send_amount = unshielded_amount(send_amount, &env)?;
                ensure!(
                    send_amount > 0 && send_amount < coin.value,
                    "shielded send amount must leave positive contract change"
                );

                let coin_nullifier = coin.nullifier(&SenderEvidence::Contract(context.address));
                let source_nullifier =
                    claim_hash_output(evaluate(nullifier, &env)?, "shielded send nullifier")?;
                ensure!(
                    coin_nullifier.0 == source_nullifier,
                    "shielded send nullifier mismatch"
                );

                let recipient =
                    claim_hash_output(evaluate(recipient, &env)?, "shielded send recipient")?;
                if *recipient_is_contract {
                    ensure!(
                        recipient != context.address.0,
                        "shielded send to this contract requires a self-send route"
                    );
                }
                let send_coin =
                    coin.evolve_from(b"midnight:kernel:nonce_evolve", send_amount, coin.type_);
                let sent_recipient = if *recipient_is_contract {
                    Recipient::Contract(ContractAddress(recipient))
                } else {
                    Recipient::User(PublicKey(recipient))
                };
                let send_commitment = send_coin.commitment(&sent_recipient);
                let source_commitment = claim_hash_output(
                    evaluate(output_commitment, &env)?,
                    "shielded send output commitment",
                )?;
                ensure!(
                    send_commitment.0 == source_commitment,
                    "shielded send output commitment mismatch"
                );

                let change_amount = coin.value - send_amount;
                let change_coin =
                    coin.evolve_from(b"midnight:kernel:nonce_evolve/2", change_amount, coin.type_);
                let source_change_commitment = claim_hash_output(
                    evaluate(change_commitment, &env)?,
                    "shielded change output commitment",
                )?;
                let change_commitment =
                    change_coin.commitment(&Recipient::Contract(context.address));
                ensure!(
                    change_commitment.0 == source_change_commitment,
                    "shielded change output commitment mismatch"
                );

                let receive = plan
                    .operations
                    .get(receive_index)
                    .ok_or_else(|| anyhow!("shielded send change receive is missing"))?;
                let (receive, receive_guard) = unguarded_operation(receive);
                ensure!(
                    receive_guard.is_none(),
                    "shielded change receive must be unguarded"
                );
                let Instruction::ReceiveShieldedToMap {
                    nonce,
                    color,
                    amount,
                    commitment,
                    ..
                } = receive
                else {
                    bail!("shielded send change receive is missing")
                };
                ensure!(
                    claim_hash_output(evaluate(nonce, &env)?, "shielded change nonce")?
                        == change_coin.nonce.0
                        && claim_hash_output(evaluate(color, &env)?, "shielded change color")?
                            == change_coin.type_.0
                        && unshielded_amount(amount, &env)? == change_amount
                        && claim_hash_output(
                            evaluate(commitment, &env)?,
                            "shielded change receive commitment",
                        )? == source_change_commitment,
                    "shielded change receive differs from the derived change coin"
                );

                let nullifier_ops = onchain_runtime::program_fragments::kernel_claim_zswap_nullifier!(
                    (),
                    (),
                    coin_nullifier
                );
                let send_ops = onchain_runtime::program_fragments::kernel_claim_zswap_coin_spend!(
                    (),
                    (),
                    send_commitment
                );
                let change_ops = onchain_runtime::program_fragments::kernel_claim_zswap_coin_spend!(
                    (),
                    (),
                    change_commitment
                );
                program.extend(nullifier_ops);
                program.extend(send_ops);
                program.extend(change_ops[..5].iter().cloned());
                change_ops[5].clone()
            }
            Instruction::RelayShieldedImmediate {
                nonce,
                color,
                amount,
                recipient,
                input_commitment,
                nullifier,
                output_commitment,
            } => {
                let coin = ShieldedCoinInfo {
                    nonce: Nonce(claim_hash_output(
                        evaluate(nonce, &env)?,
                        "immediate relay coin nonce",
                    )?),
                    type_: ShieldedTokenType(claim_hash_output(
                        evaluate(color, &env)?,
                        "immediate relay coin color",
                    )?),
                    value: unshielded_amount(amount, &env)?,
                };
                ensure!(
                    coin.value > 0,
                    "immediate shielded relay amount must be positive"
                );

                let source_commitment = claim_hash_output(
                    evaluate(input_commitment, &env)?,
                    "immediate relay input commitment",
                )?;
                let coin_commitment = coin.commitment(&Recipient::Contract(context.address));
                ensure!(
                    coin_commitment.0 == source_commitment,
                    "immediate relay input commitment mismatch"
                );
                let qualified_coin = context
                    .qualify(&coin)
                    .ok_or_else(|| anyhow!("immediate relay transient is absent from context"))?;
                ensure!(
                    context.call_context.com_indices.get(&coin_commitment)
                        == Some(&qualified_coin.mt_index),
                    "immediate relay transient index mismatch"
                );

                let coin_nullifier = coin.nullifier(&SenderEvidence::Contract(context.address));
                let source_nullifier =
                    claim_hash_output(evaluate(nullifier, &env)?, "immediate relay nullifier")?;
                ensure!(
                    coin_nullifier.0 == source_nullifier,
                    "immediate relay nullifier mismatch"
                );

                let target = ContractAddress(claim_hash_output(
                    evaluate(recipient, &env)?,
                    "immediate relay recipient contract",
                )?);
                let output_coin = coin.evolve_from(
                    b"midnight:kernel:nonce_evolve",
                    coin.value,
                    coin.type_,
                );
                let destination = output_coin.commitment(&Recipient::Contract(target));
                let source_output_commitment = claim_hash_output(
                    evaluate(output_commitment, &env)?,
                    "immediate relay output commitment",
                )?;
                ensure!(
                    destination.0 == source_output_commitment,
                    "immediate relay output commitment mismatch"
                );
                ensure!(
                    context.call_context.com_indices.contains_key(&destination),
                    "immediate relay output commitment is absent from context"
                );

                let receive_ops =
                    onchain_runtime::program_fragments::kernel_claim_zswap_coin_receive!(
                        (),
                        (),
                        coin_commitment
                    );
                let nullifier_ops =
                    onchain_runtime::program_fragments::kernel_claim_zswap_nullifier!(
                        (),
                        (),
                        coin_nullifier
                    );
                let spend_ops =
                    onchain_runtime::program_fragments::kernel_claim_zswap_coin_spend!(
                        (),
                        (),
                        destination
                    );
                program.extend(receive_ops);
                program.extend(nullifier_ops);
                program.extend(spend_ops[..5].iter().cloned());
                spend_ops[5].clone()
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
                ensure!(*n > 0 && *n < 16, "unsupported insertion depth");
                Op::Ins {
                    cached: false,
                    n: *n,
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
                | Instruction::MerkleTreeInsertHash { .. }
                | Instruction::MerkleTreeInsertHashIndex { .. }
                | Instruction::MerkleTreeReset { .. }
                | Instruction::MerkleTreeResetHistory { .. }
                | Instruction::ListPushFront { .. }
                | Instruction::ListPushFrontCoin { .. }
                | Instruction::ListPushFrontCoinTo { .. }
                | Instruction::ListPopFront { .. }
                | Instruction::ListReset { .. }
                | Instruction::MapRemove { .. }
                | Instruction::MapRemoveRecord { .. }
                | Instruction::ReceiveShieldedToMap { .. }
                | Instruction::InsertShieldedCoinMap { .. }
                | Instruction::WriteShieldedCoinCell { .. }
                | Instruction::WriteShieldedCoinCellTo { .. }
                | Instruction::InsertShieldedCoinSet { .. }
                | Instruction::InsertShieldedCoinSetTo { .. }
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

    pub fn finish(self) -> Result<Execution> {
        ensure!(!self.poisoned, "preparation cursor is poisoned");
        ensure!(self.completed, "preparation cursor is not complete");
        let PreparationCursor {
            plan,
            env,
            context,
            params,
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
        #[cfg(feature = "zkir-330")]
        opaque_paged::validate_declared_transition(&plan, &context.state, &queried.context.state)?;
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
        let partition = partition_transcripts(
            &[PreTranscript {
                context: context.clone(),
                program: program.clone(),
                comm_comm: Some(comm),
            }],
            &params,
        )
        .map_err(|_| anyhow!("native transcript partitioning failed"))?;
        let (guaranteed, fallible) = partition
            .into_iter()
            .next()
            .ok_or_else(|| anyhow!("missing transcript partition"))?;
        let mut after = context;
        if let Some(t) = &guaranteed {
            after = after
                .run_transcript(t, cost)
                .map_err(|_| anyhow!("guaranteed transcript failed"))?
                .context;
        }
        if let Some(t) = &fallible {
            after = after
                .run_transcript(t, cost)
                .map_err(|_| anyhow!("fallible transcript failed"))?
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
                Value::Bytes(bytes) if bytes.len() > scalars::MAX_LEGACY_BYTE_INPUT_LENGTH => {
                    aligned_bytes(&env[&input.name])?.value_only_field_repr(&mut private_transcript)
                }
                Value::Bytes(bytes) => {
                    private_transcript.extend(bytes.iter().map(|byte| Fr::from(*byte as u64)))
                }
                Value::OpaqueBytes(_) => aligned_opaque_bytes(&env[&input.name])?
                    .value_only_field_repr(&mut private_transcript),
                Value::OpaqueString(_) => aligned_opaque_string(&env[&input.name])?
                    .value_only_field_repr(&mut private_transcript),
                Value::JubjubScalar(value) => {
                    private_transcript.push(jubjub::scalar_native(*value)?)
                }
                Value::JubjubPoint(value) => {
                    private_transcript.extend(jubjub::coordinates(*value)?)
                }
                #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
        };
        Ok(Execution {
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
            #[cfg(feature = "zkir-330")]
            paged_publish: plan.publish_paged_opaque.is_some(),
            #[cfg(feature = "zkir-330")]
            native_relation: plan.native_relation.clone(),
        })
    }
}
#[cfg(feature = "zkir-330")]
fn ensure_330_ir_version(circuit: &IrSource) -> Result<()> {
    ensure!(
        circuit.version == IrMinorVersion::V3,
        "native relation requires the selected IR 3.3 target"
    );
    Ok(())
}

#[cfg(all(test, feature = "zkir-330"))]
mod ir_version_gate_tests {
    use super::{IrSource, ensure_330_ir_version};
    use serde_json::json;

    #[test]
    fn loaded_33_relation_passes_and_loaded_32_relation_fails() {
        let relation = |minor| {
            let source = json!({
                "version": {"major": 3, "minor": minor},
                "inputs": [],
                "outputs": [],
                "do_communications_commitment": true,
                "instructions": []
            });
            IrSource::load(serde_json::to_vec(&source).unwrap().as_slice()).unwrap()
        };
        assert!(ensure_330_ir_version(&relation(3)).is_ok());
        assert!(ensure_330_ir_version(&relation(2)).is_err());
    }
}

pub fn check(execution: &Execution, circuit: &IrSource) -> Result<Vec<Option<usize>>> {
    let (commitment, randomness) = execution
        .preimage
        .communications_commitment
        .ok_or_else(|| anyhow!("missing call output commitment"))?;
    let circuit_json = serde_json::to_value(circuit)?;
    #[cfg(feature = "zkir-330")]
    ensure_330_ir_version(circuit)?;
    #[cfg(feature = "zkir-330")]
    if let Some(expected) = execution.native_relation.as_ref() {
        ensure!(expected["version"] == serde_json::json!({"major": 3, "minor": 3}) &&
            ["instructions", "inputs", "outputs", "do_communications_commitment"]
                .iter().all(|key| expected[*key] == circuit_json[*key]),
            "native relation differs from bound paged OpaqueBytes plan");
    }
    #[cfg(feature = "zkir-330")]
    if execution.paged_publish {
        opaque_paged::validate_declared_relation(&circuit_json)?;
    }
    validate_call_input_header_json(&execution.call_input_header, &circuit_json)?;
    ensure!(
        onchain_runtime::communication_commitment(
            execution.call_input()?,
            execution.call_output()?,
            randomness
        ) == commitment,
        "call arguments or returns differ from the committed communication"
    );
    let active = execution
        .preimage
        .check(circuit)
        .map_err(|_| anyhow!("native circuit assertion or preimage check failed"))?;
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

/// Versioned C ABI over the bounded provider/session runtime.
pub mod ffi;

mod jubjub;
mod scalars;
pub use scalars::{MAX_UINT_BITS, ScalarType, canonical_unsigned, max_uint};

#[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
pub mod foreign;

/// Versioned portable artifact manifests.
pub mod artifacts;
pub use artifacts::ContractBundleSet;

/// Native private transaction artifact assembly.
pub mod assembly;
mod composition_wire;
/// Bounded replies for an explicit browser transaction host.
pub mod browser_transport;

/// Scoped host providers and private journal transport.
pub mod host;
/// Pure private-state lifecycle model.
pub mod lifecycle;
pub mod witness;
/// Owned source witness execution, native proof and client handoff.
pub mod witness_execution;

#[cfg(all(feature = "zkir-320", feature = "zkir-321"))]
compile_error!("select exactly one native profile: zkir-320, zkir-321, or zkir-330");
#[cfg(all(feature = "zkir-320", feature = "zkir-330"))]
compile_error!("select exactly one native profile: zkir-320, zkir-321, or zkir-330");
#[cfg(all(feature = "zkir-321", feature = "zkir-330"))]
compile_error!("select exactly one native profile: zkir-320, zkir-321, or zkir-330");
#[cfg(not(any(feature = "zkir-320", feature = "zkir-321", feature = "zkir-330")))]
compile_error!("select exactly one native profile: zkir-320, zkir-321, or zkir-330");
#[cfg(feature = "zkir-320")]
pub use zkir_320 as zkir;
#[cfg(all(feature = "zkir-321", not(feature = "zkir-320")))]
pub use zkir_321 as zkir;
#[cfg(all(feature = "zkir-330", not(any(feature = "zkir-320", feature = "zkir-321"))))]
pub use zkir_330 as zkir;
pub mod aggregates;
pub mod collection_ffi;
pub mod merkle;
pub mod native_ffi;
pub mod profile;
pub mod proof;
// Reply constructors live in explicitly selected native host adapters.
pub mod client;
mod unshielded_caller;
mod unshielded_mint;
pub mod control;
pub mod control_ffi;
#[cfg(all(feature = "localnet", any(feature = "zkir-321", feature = "zkir-330")))]
pub mod deployment_audit;
pub mod funding;
#[cfg(feature = "localnet")]
pub mod localnet;
#[cfg(feature = "localnet")]
pub mod localnet_ffi;
#[cfg_attr(not(feature = "localnet"), allow(dead_code))]
#[cfg(feature = "zkir-330")]
pub mod opaque_paged;
#[cfg(feature = "zkir-330")]
pub mod opaque_stream;

mod native_client;

pub mod constructor;
pub use constructor::construct_state;

#[cfg(test)]
mod opaque_bytes_codec_tests {
    use super::*;
    use ledger::structure::INITIAL_PARAMETERS;
    use serde_json::json;

    #[cfg(feature = "zkir-330")]
    fn native_relation() -> Json {
        json!({
            "version": {"major": 3, "minor": 3},
            "do_communications_commitment": true,
            "instructions": [],
            "inputs": [],
            "outputs": []
        })
    }

    fn plan() -> Plan {
        let plan = json!({
            "schemaVersion":1,
            "target":profile::NAME,
            "targetProfile":profile::target_json(),
            "opaqueBytesCodec":"suffix-01-v1",
            "entrypoint":"read",
            "circuit":{"inputs":[],"outputs":[]},
            "state":[{"name":"bytes","kind":{"cell":"OpaqueBytes"}}],
            "operations":[],"reads":[],
            "constructor":{"parameters":[],"initializers":[]}
        });
        #[cfg(feature = "zkir-330")]
        let plan = {
            let mut plan = plan;
            plan["nativeRelation"] = native_relation();
            plan
        };
        serde_json::from_value(plan).unwrap()
    }

    fn input() -> BTreeMap<String, Json> {
        BTreeMap::from([("bytes".into(), json!({"kind":"opaqueBytes","values":[0,255,0]}))])
    }

    #[cfg(feature = "zkir-330")]
    fn paged_v2_plan_json() -> Json {
        json!({
            "schemaVersion":1,
            "target":profile::NAME,
            "targetProfile":profile::target_json(),
            "opaqueBytesCodec":"suffix-01-v1",
            "pagedOpaqueV2":[{
                "root":"root",
                "pages":"pages",
                "marker":"published",
                "owner":"owner",
                "ownerIsContract":"ownerKind",
                "session":"session",
                "cursor":"cursor",
                "logicalLength":"logicalLength",
                "lane0":"lane0",
                "lane1":"lane1",
                "lane2":"lane2",
                "pendingRatePresent":"pendingRatePresent",
                "pendingRateField":"pendingRateField",
                "rawCarry":"rawCarry",
                "carryLength":"carryLength",
                "expectedRoot":"expectedRoot",
                "layout":"opaque-bytes-full-width-stream-v2"
            }],
            "entrypoint":"stream",
            "circuit":{"inputs":[],"outputs":[]},
            "state":[
                {"name":"root","kind":{"cell":"OpaqueBytes"}},
                {"name":"pages","kind":{"map":["Native","Bytes<1023>"]}},
                {"name":"published","kind":{"cell":"Bool"}},
                {"name":"owner","kind":{"cell":"Bytes<32>"}},
                {"name":"ownerKind","kind":{"cell":"Bool"}},
                {"name":"session","kind":{"cell":"Bytes<32>"}},
                {"name":"cursor","kind":{"cell":"UIntRange<18446744073709551616>"}},
                {"name":"logicalLength","kind":{"cell":"UIntRange<18446744073709551616>"}},
                {"name":"lane0","kind":{"cell":"Native"}},
                {"name":"lane1","kind":{"cell":"Native"}},
                {"name":"lane2","kind":{"cell":"Native"}},
                {"name":"pendingRatePresent","kind":{"cell":"Bool"}},
                {"name":"pendingRateField","kind":{"cell":"Native"}},
                {"name":"rawCarry","kind":{"cell":"Bytes<30>"}},
                {"name":"carryLength","kind":{"cell":"UIntRange<256>"}},
                {"name":"expectedRoot","kind":{"cell":"Native"}}
            ],
            "operations":[],"reads":[],
            "nativeRelation":native_relation()
        })
    }

    #[cfg(feature = "zkir-330")]
    fn paged_v2_plan() -> Plan {
        serde_json::from_value(paged_v2_plan_json()).unwrap()
    }

    #[cfg(feature = "zkir-330")]
    fn paged_v2_config() -> BTreeMap<String, Json> {
        let bytes = |length| json!({"kind":"bytes","values":vec![0u8; length]});
        BTreeMap::from([
            ("root".into(), json!({"kind":"opaqueBytes","values":[]})),
            ("pages".into(), json!([])),
            ("published".into(), json!(false)),
            ("owner".into(), bytes(32)),
            ("ownerKind".into(), json!(false)),
            ("session".into(), bytes(32)),
            ("cursor".into(), json!("0")),
            ("logicalLength".into(), json!("0")),
            ("lane0".into(), json!("0")),
            ("lane1".into(), json!("0")),
            ("lane2".into(), json!("0")),
            ("pendingRatePresent".into(), json!(false)),
            ("pendingRateField".into(), json!("0")),
            ("rawCarry".into(), bytes(30)),
            ("carryLength".into(), json!("0")),
            ("expectedRoot".into(), json!("0")),
        ])
    }

    fn state_with_marker(marker: bool) -> ChargedState<Db> {
        let cell = StateValue::Cell(Sp::new(
            aligned_opaque_bytes(&Value::OpaqueBytes(vec![0, 255, 0])).unwrap()));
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
        validate_opaque_bytes_state(plan.opaque_bytes_codec.as_deref(), true, 1, &constructed).unwrap();
        let mut old_plan = plan.clone();
        old_plan.opaque_bytes_codec = None;
        assert!(create_state(&old_plan, &input()).is_err());
        assert!(construct_state(&old_plan, &BTreeMap::new()).is_err());
        let mut wrong_plan = plan.clone();
        wrong_plan.opaque_bytes_codec = Some("suffix-00-v0".into());
        assert!(create_state(&wrong_plan, &input()).is_err());
        for old_state in [state_with_marker(false), state_with_marker(true)] {
            let before = old_state.clone();
            assert!(PreparationCursor::new(&plan, &BTreeMap::new(), &old_state,
                &INITIAL_PARAMETERS, ContractAddress::default()).is_err());
            assert_eq!(old_state, before);
        }
        PreparationCursor::new(&plan, &BTreeMap::new(), &state,
            &INITIAL_PARAMETERS, ContractAddress::default()).unwrap();
    }

    #[cfg(feature = "zkir-330")]
    #[test]
    fn unpaged_target330_relation_is_checked_at_state_and_environment_boundaries() {
        let plan = plan();
        assert!(plan.paged_opaque.is_empty());
        create_state(&plan, &input()).unwrap();
        environment(&plan, &BTreeMap::new()).unwrap();

        let mut missing = plan.clone();
        missing.native_relation = None;
        assert!(create_state(&missing, &input()).is_err());
        assert!(environment(&missing, &BTreeMap::new()).is_err());

        let mut malformed = plan.clone();
        malformed.native_relation = Some(json!({"instructions": []}));
        assert!(create_state(&malformed, &input()).is_err());
        assert!(environment(&malformed, &BTreeMap::new()).is_err());

        let mut wrong_profile = plan.clone();
        wrong_profile.target_profile = Some(json!({"name":"unknown-profile"}));
        assert!(create_state(&wrong_profile, &input()).is_err());
        assert!(environment(&wrong_profile, &BTreeMap::new()).is_err());

        let mut valid_paged = plan.clone();
        valid_paged.state = serde_json::from_value(json!([
            {"name":"bytes","kind":{"cell":"OpaqueBytes"}},
            {"name":"pages","kind":{"map":["Native","Bytes<31>"]}},
            {"name":"published","kind":{"cell":"Bool"}}
        ])).unwrap();
        valid_paged.paged_opaque = vec![PagedOpaqueBinding {
            root: "bytes".into(),
            pages: "pages".into(),
            marker: "published".into(),
            layout: "suffix-field-then-raw31-v1".into(),
        }];
        let paged_config = BTreeMap::from([
            ("bytes".into(), json!({"kind":"opaqueBytes","values":[0,255,0]})),
            ("pages".into(), json!([])),
            ("published".into(), json!(false)),
        ]);
        let valid_paged_state = create_state(&valid_paged, &paged_config).unwrap();
        let StateValue::Array(root) = valid_paged_state.get_ref() else {
            panic!("V1 state must be a root Array")
        };
        let unexpected_page = StateValue::Cell(Sp::new(
            aligned(&Value::Bytes(vec![9; 31]), "bytes:31").unwrap(),
        ));
        let malformed_pages = HashMap::<AlignedValue, StateValue<Db>, Db>::default()
            .insert(field_value(Fr::from(99u64)), unexpected_page);
        let malformed_root = root.insert(1, StateValue::Map(malformed_pages)).unwrap();
        let malformed_paged_state = ChargedState::new(StateValue::Array(malformed_root));
        assert!(validate_opaque_bytes_state(
            valid_paged.opaque_bytes_codec.as_deref(),
            true,
            valid_paged.state.len(),
            &malformed_paged_state,
        )
        .is_ok());
        assert!(validate_declared_opaque_bytes_state(&valid_paged, &malformed_paged_state).is_err());
        assert!(PreparationCursor::new(
            &valid_paged,
            &BTreeMap::new(),
            &malformed_paged_state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
        .is_err());

        let mut unsupported_layout = valid_paged;
        unsupported_layout.paged_opaque[0].layout = "legacy-layout".into();
        assert!(create_state(&unsupported_layout, &paged_config).is_err());
        assert!(environment(&unsupported_layout, &BTreeMap::new()).is_err());
    }

    #[cfg(feature = "zkir-330")]
    #[test]
    fn paged_opaque_v2_requires_exact_metadata_and_no_sidecar_state() {
        let plan = paged_v2_plan();
        let state = create_state(&plan, &paged_v2_config()).unwrap();
        let StateValue::Array(root) = state.get_ref() else {
            panic!("V2 state must be a root Array")
        };
        assert_eq!(root.len(), 16);
        validate_declared_opaque_bytes_state(&plan, &state).unwrap();
        assert!(validate_opaque_bytes_state(
            plan.opaque_bytes_codec.as_deref(),
            true,
            plan.state.len(),
            &state,
        )
        .is_err());
        assert_eq!(
            opaque_paged::read_declared(&plan, &state, 0).unwrap(),
            Some(Value::OpaqueBytes(Vec::new()))
        );

        let mut unsupported = plan.clone();
        unsupported.paged_opaque_v2[0].layout = "suffix-field-then-raw31-v1".into();
        assert!(create_state(&unsupported, &paged_v2_config()).is_err());

        let mut wrong_owner_kind = plan.clone();
        wrong_owner_kind.paged_opaque_v2[0].owner_is_contract = "owner".into();
        assert!(create_state(&wrong_owner_kind, &paged_v2_config()).is_err());

        let mut swapped_names = plan.clone();
        swapped_names.paged_opaque_v2[0].root = "pages".into();
        swapped_names.paged_opaque_v2[0].pages = "root".into();
        assert!(create_state(&swapped_names, &paged_v2_config()).is_err());

        let mut wrong_owner_kind_type = plan.clone();
        wrong_owner_kind_type.state[4].kind = json!({"cell":"Native"});
        assert!(create_state(&wrong_owner_kind_type, &paged_v2_config()).is_err());

        let mut duplicate_name = plan.clone();
        duplicate_name.paged_opaque_v2[0].lane1 = "lane0".into();
        assert!(create_state(&duplicate_name, &paged_v2_config()).is_err());

        let mut extra_state = plan.clone();
        extra_state.state.push(StateDecl {
            name: "extra".into(),
            kind: json!({"cell":"Native"}),
            sealed: false,
            cell_alignment: None,
        });
        assert!(validate_opaque_bytes_codec(&extra_state).is_err());

        let mut missing = paged_v2_plan_json();
        missing["pagedOpaqueV2"][0]
            .as_object_mut()
            .unwrap()
            .remove("expectedRoot");
        assert!(serde_json::from_value::<Plan>(missing).is_err());
    }

    #[cfg(feature = "zkir-330")]
    #[test]
    fn paged_opaque_v2_rejects_extra_map_keys_and_noncanonical_owner_kind() {
        let plan = paged_v2_plan();
        let state = create_state(&plan, &paged_v2_config()).unwrap();
        let StateValue::Array(root) = state.get_ref() else {
            panic!("V2 state must be a root Array")
        };
        let extra_page = StateValue::Cell(Sp::new(
            aligned(&Value::Bytes(vec![9; 1023]), "bytes:1023").unwrap(),
        ));
        let map = HashMap::<AlignedValue, StateValue<Db>, Db>::default()
            .insert(field_value(Fr::from(5u64)), extra_page);
        let extra_values = root.insert(1, StateValue::Map(map)).unwrap();
        let extra_key_state = ChargedState::new(StateValue::Array(extra_values));
        assert!(opaque_paged::validate_declared_state(&plan, &extra_key_state).is_err());

        let wrong_kind = StateValue::Cell(Sp::new(field_value(Fr::from(2u64))));
        let wrong_values = root.insert(4, wrong_kind).unwrap();
        let wrong_kind_state = ChargedState::new(StateValue::Array(wrong_values));
        assert!(opaque_paged::validate_declared_state(&plan, &wrong_kind_state).is_err());
    }

    #[cfg(not(feature = "zkir-330"))]
    #[test]
    fn old_profile_rejects_native_relation_metadata_at_state_and_environment_boundaries() {
        let mut plan = plan();
        plan.native_relation = Some(json!({"instructions": []}));
        assert!(create_state(&plan, &input()).is_err());
        assert!(environment(&plan, &BTreeMap::new()).is_err());
    }

    #[test]
    fn input_only_opaque_entrypoint_shares_ordinary_sibling_state() {
        let ordinary_json = json!({
            "schemaVersion":1,
            "target":profile::NAME,
            "targetProfile":profile::target_json(),
            "entrypoint":"ordinary",
            "circuit":{"inputs":[],"outputs":[]},
            "state":[{"name":"counter","kind":{"cell":"Native"}}],
            "operations":[],"reads":[]
        });
        #[cfg(feature = "zkir-330")]
        let ordinary_json = {
            let mut ordinary_json = ordinary_json;
            ordinary_json["nativeRelation"] = native_relation();
            ordinary_json
        };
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
        let StateValue::Array(root) = state.get_ref() else { panic!("root array") };
        assert_eq!(root.len(), 1);
        PreparationCursor::new(&ordinary, &BTreeMap::new(), &state,
            &INITIAL_PARAMETERS, ContractAddress::default()).unwrap();
        PreparationCursor::new(&typed, &BTreeMap::from([("bytes".into(),
            json!({"kind":"opaqueBytes","values":[0,255,0]}))]), &state,
            &INITIAL_PARAMETERS, ContractAddress::default()).unwrap();
    }
}

#[cfg(test)]
mod shared_binding_tests {
    use super::*;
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
        assert!(validate_environment_schema(&wrong_schema).is_err());
        wrong_schema.schema_version = 2;
        wrong_schema.circuit.shared_bindings.clear();
        assert!(validate_environment_schema(&wrong_schema).is_err());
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

        assert!(
            serde_json::from_value::<Circuit>(json!({
                "inputs": [], "outputs": [], "sharedBindings": [["_bad"]]
            }))
            .is_err()
        );

        let output_dependency = mk_plan(json!({
            "inputs": [],
            "sharedBindings": [["_noctium_shared_0", reference("base")]],
            "outputs": [
                {"name":"base", "visibility":"public", "type":"Native", "expression":{"tag":"constant", "value":"1"}},
                {"name":"derived", "visibility":"public", "type":"Native", "expression":reference("_noctium_shared_0")}
            ]
        }));
        assert!(environment(&output_dependency, &BTreeMap::new()).is_err());

        let collision = mk_plan(json!({
            "inputs": [{"name":"x", "type":"Native", "visibility":"public"}],
            "sharedBindings": [["x", {"tag":"constant", "value":"1"}]],
            "outputs": []
        }));
        assert!(environment(&collision, &BTreeMap::from([("x".into(), json!("2"))])).is_err());
    }
}

#[cfg(test)]
mod shielded_spend_tests {
    use super::*;
    use crate::proof::TrustedParameters;
    use coin_structure::coin::{Commitment, Nullifier};
    use futures::executor::block_on;
    use rand::rngs::OsRng;
    use serde_json::json;
    use transient_crypto::{
        curve::Fr,
        proofs::{ParamsVerifier, Zkir},
    };

    const NONCE: [u8; 32] = [2; 32];
    const COLOR: [u8; 32] = [1; 32];
    const RECIPIENT: [u8; 32] = [3; 32];
    const ADDRESS: [u8; 32] = [0; 32];
    const RELAY_TARGET: [u8; 32] = [4; 32];
    const ENTRY_POINT: [u8; 32] = [5; 32];

    fn hash_from_hex(value: &str) -> [u8; 32] {
        assert_eq!(value.len(), 64);
        let mut bytes = [0; 32];
        for (index, byte) in bytes.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&value[index * 2..index * 2 + 2], 16).unwrap();
        }
        bytes
    }

    fn bytes_json(value: &[u8; 32]) -> Json {
        json!({"kind":"bytes", "values":value.iter().copied().map(u64::from).collect::<Vec<_>>()})
    }

    fn reference(name: &str) -> Json {
        json!({"tag":"reference", "name":name})
    }

    fn coin_schema() -> Json {
        json!({
            "id":"ShieldedSpend.Coin",
            "fields":[
                {"name":"nonce", "type":"Bytes<32>"},
                {"name":"color", "type":"Bytes<32>"},
                {"name":"value", "type":"UIntRange<340282366920938463463374607431768211456>"},
                {"name":"mtIndex", "type":"UIntRange<18446744073709551616>"}
            ]
        })
    }

    fn spend_plan_json() -> Json {
        let schema = coin_schema();
        let address_projections = byte_projection_bindings("selfAddress", 32)
            .unwrap()
            .into_iter()
            .map(|(name, ty)| json!({"name":name, "type":ty}))
            .collect::<Vec<_>>();
        json!({
            "schemaVersion":1,
            "entrypoint":"spend",
            "circuit":{
                "inputs":[
                    {"name":"nonce", "type":"Bytes<32>", "visibility":"private"},
                    {"name":"recipient", "type":"Bytes<32>", "visibility":"private"},
                    {"name":"sourceNullifier", "type":"Bytes<32>", "visibility":"private"},
                    {"name":"sourceCommitment", "type":"Bytes<32>", "visibility":"private"}
                ],
                "outputs":[]
            },
            "state":[{
                "name":"pot",
                "kind":{"tree":{"map":["Bytes<32>", {"composite":schema}]}}
            }],
            "operations":[
                {"op":"dup"},
                {"op":"indexPath", "slot":0, "pushPath":false,
                    "keys":[{"alignment":"bytes32", "expression":reference("nonce")}]},
                {"op":"popeqFields", "schema":schema, "expressions":[
                    reference("coin_nonce"), reference("coin_color"),
                    reference("coin_value"), reference("coin_mtIndex")
                ]},
                {"op":"readContractAddress", "destination":"selfAddress"},
                {"op":"spendShieldedFromMap",
                    "nonce":reference("coin_nonce"),
                    "color":reference("coin_color"),
                    "amount":reference("coin_value"),
                    "recipient":reference("recipient"),
                    "nullifier":reference("sourceNullifier"),
                    "outputCommitment":reference("sourceCommitment")
                },
                {"op":"mapRemove", "slot":0,
                    "keys":[{"alignment":"bytes32", "expression":reference("nonce")}]}
            ],
            "reads":[
                {"name":"coin", "type":"Composite", "schema":schema,
                    "components":[
                        {"name":"coin_nonce", "type":"Bytes<32>"},
                        {"name":"coin_color", "type":"Bytes<32>"},
                        {"name":"coin_value", "type":"UIntRange<340282366920938463463374607431768211456>"},
                        {"name":"coin_mtIndex", "type":"UIntRange<18446744073709551616>"}
                    ]},
                {"name":"selfAddress", "type":"Bytes<32>", "projections":address_projections}
            ]
        })
    }

    fn spend_plan() -> Plan {
        let mut plan: Plan = serde_json::from_value(spend_plan_json()).unwrap();
        plan.target = Some(profile::NAME.into());
        plan.target_profile = Some(profile::target_json());
        plan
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
            "schemaVersion":1,
            "entrypoint":"rawClaim",
            "circuit":{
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

    fn map_insert_plan() -> Plan {
        let mut plan: Plan = serde_json::from_value(map_insert_plan_json()).unwrap();
        plan.target = Some(profile::NAME.into());
        plan.target_profile = Some(profile::target_json());
        plan
    }

    fn map_insert_plan_json() -> Json {
        let mut value = spend_plan_json();
        value["entrypoint"] = json!("store");
        value["circuit"]["inputs"] = json!([
            {"name":"key", "type":"Bytes<32>", "visibility":"private"},
            {"name":"nonce", "type":"Bytes<32>", "visibility":"private"},
            {"name":"color", "type":"Bytes<32>", "visibility":"private"},
            {"name":"amount", "type":"UIntRange<340282366920938463463374607431768211456>", "visibility":"private"},
            {"name":"isContract", "type":"Bool", "visibility":"private"},
            {"name":"recipient", "type":"Bytes<32>", "visibility":"private"},
            {"name":"commitment", "type":"Bytes<32>", "visibility":"private"}
        ]);
        value["operations"] = json!([{
            "op":"insertShieldedCoinMap",
            "slot":0,
            "key":reference("key"),
            "nonce":reference("nonce"),
            "color":reference("color"),
            "amount":reference("amount"),
            "isContract":reference("isContract"),
            "recipient":reference("recipient"),
            "commitment":reference("commitment")
        }]);
        value["reads"] = json!([]);
        value
    }

    fn nested_map_insert_plan() -> Plan {
        let mut value = map_insert_plan_json();
        value["circuit"]["inputs"]
            .as_array_mut()
            .unwrap()
            .insert(
                0,
                json!({"name":"owner", "type":"Bytes<32>", "visibility":"public"}),
            );
        value["state"][0]["kind"]["tree"]["map"][1] = json!({
            "map":["Bytes<32>", {"composite":coin_schema()}]
        });
        value["operations"][0]["keys"] = json!([
            {"alignment":"bytes32", "expression":reference("owner")}
        ]);
        let mut plan: Plan = serde_json::from_value(value).unwrap();
        plan.target = Some(profile::NAME.into());
        plan.target_profile = Some(profile::target_json());
        plan
    }

    fn nested_map_context(
        schema: &Json,
        owner: Option<[u8; 32]>,
    ) -> QueryContext<Db> {
        let mut owners: HashMap<AlignedValue, StateValue<Db>, Db> = HashMap::default();
        let existing = context_with_schema(schema, NONCE, NONCE, 5);
        let key = AlignedValue::from(Nonce(HashOutput(NONCE)));
        let record = read_state_value(&existing, 0, &[key.clone()]).unwrap();
        let sibling_owner = AlignedValue::from(Nonce(HashOutput([8; 32])));
        let mut sibling_coins: HashMap<AlignedValue, StateValue<Db>, Db> = HashMap::default();
        sibling_coins = sibling_coins.insert(key.clone(), record.clone());
        owners = owners.insert(sibling_owner, StateValue::Map(sibling_coins));
        if let Some(owner) = owner {
            let mut coins: HashMap<AlignedValue, StateValue<Db>, Db> = HashMap::default();
            coins = coins.insert(key, record);
            owners = owners.insert(
                AlignedValue::from(Nonce(HashOutput(owner))),
                StateValue::Map(coins),
            );
        }
        let state = ChargedState::new(StateValue::Array(vec![StateValue::Map(owners)].into()));
        QueryContext::new(state, ContractAddress(HashOutput(ADDRESS)))
    }

    fn two_parent_map_insert_plan() -> Plan {
        let mut value = map_insert_plan_json();
        let inputs = value["circuit"]["inputs"].as_array_mut().unwrap();
        inputs.insert(
            0,
            json!({"name":"owner", "type":"Bytes<32>", "visibility":"public"}),
        );
        inputs.insert(
            1,
            json!({"name":"collection", "type":"Bytes<32>", "visibility":"public"}),
        );
        value["state"][0]["kind"]["tree"] = json!({
            "map":["Bytes<32>", {
                "map":["Bytes<32>", {
                    "map":["Bytes<32>", {"composite":coin_schema()}]
                }]
            }]
        });
        value["operations"][0]["keys"] = json!([
            {"alignment":"bytes32", "expression":reference("owner")},
            {"alignment":"bytes32", "expression":reference("collection")}
        ]);
        let mut plan: Plan = serde_json::from_value(value).unwrap();
        plan.target = Some(profile::NAME.into());
        plan.target_profile = Some(profile::target_json());
        plan
    }

    fn two_parent_map_context(
        schema: &Json,
        owner: Option<[u8; 32]>,
        collection: Option<[u8; 32]>,
        include_target_coin: bool,
    ) -> QueryContext<Db> {
        let existing = context_with_schema(schema, NONCE, NONCE, 5);
        let key = AlignedValue::from(Nonce(HashOutput(NONCE)));
        let record = read_state_value(&existing, 0, &[key.clone()]).unwrap();
        let sibling_owner = AlignedValue::from(Nonce(HashOutput([8; 32])));
        let sibling_collection = AlignedValue::from(Nonce(HashOutput([7; 32])));
        let sibling_coin = AlignedValue::from(Nonce(HashOutput([4; 32])));

        let mut sibling_owner_coins: HashMap<AlignedValue, StateValue<Db>, Db> =
            HashMap::default();
        sibling_owner_coins = sibling_owner_coins.insert(key.clone(), record.clone());
        let mut sibling_owner_collections: HashMap<AlignedValue, StateValue<Db>, Db> =
            HashMap::default();
        sibling_owner_collections = sibling_owner_collections.insert(
            sibling_collection.clone(),
            StateValue::Map(sibling_owner_coins),
        );

        let mut owners: HashMap<AlignedValue, StateValue<Db>, Db> = HashMap::default();
        owners = owners.insert(
            sibling_owner,
            StateValue::Map(sibling_owner_collections),
        );
        if let Some(owner) = owner {
            let mut owner_collections: HashMap<AlignedValue, StateValue<Db>, Db> =
                HashMap::default();
            let mut sibling_collection_coins: HashMap<AlignedValue, StateValue<Db>, Db> =
                HashMap::default();
            sibling_collection_coins =
                sibling_collection_coins.insert(key.clone(), record.clone());
            owner_collections = owner_collections.insert(
                sibling_collection.clone(),
                StateValue::Map(sibling_collection_coins),
            );
            if let Some(collection) = collection {
                let mut target_coins: HashMap<AlignedValue, StateValue<Db>, Db> =
                    HashMap::default();
                target_coins = target_coins.insert(sibling_coin, record.clone());
                if include_target_coin {
                    target_coins = target_coins.insert(key, record);
                }
                owner_collections = owner_collections.insert(
                    AlignedValue::from(Nonce(HashOutput(collection))),
                    StateValue::Map(target_coins),
                );
            }
            owners = owners.insert(
                AlignedValue::from(Nonce(HashOutput(owner))),
                StateValue::Map(owner_collections),
            );
        }
        let state = ChargedState::new(StateValue::Array(vec![StateValue::Map(owners)].into()));
        QueryContext::new(state, ContractAddress(HashOutput(ADDRESS)))
    }

    fn six_parent_map_insert_plan() -> Plan {
        let mut value = map_insert_plan_json();
        let inputs = value["circuit"]["inputs"].as_array_mut().unwrap();
        inputs.insert(
            0,
            json!({"name":"owner", "type":"Bytes<32>", "visibility":"public"}),
        );
        inputs.insert(
            1,
            json!({"name":"group", "type":"Bytes<32>", "visibility":"public"}),
        );

        let mut schema = json!({"composite":coin_schema()});
        for _ in 0..7 {
            schema = json!({"map":["Bytes<32>", schema]});
        }
        value["state"][0]["kind"]["tree"] = schema;
        value["operations"][0]["keys"] = Json::Array(
            (0..6)
                .map(|index| {
                    json!({
                        "alignment":"bytes32",
                        "expression":reference(if index == 0 { "owner" } else { "group" })
                    })
                })
                .collect(),
        );

        let mut plan: Plan = serde_json::from_value(value).unwrap();
        plan.target = Some(profile::NAME.into());
        plan.target_profile = Some(profile::target_json());
        plan
    }

    fn six_parent_map_context(
        owner: [u8; 32],
        group: [u8; 32],
        include_target_coin: bool,
        missing_parent: Option<usize>,
    ) -> QueryContext<Db> {
        let base = context_with_schema(&coin_schema(), NONCE, NONCE, 5);
        let target_coin_key = AlignedValue::from(Nonce(HashOutput(NONCE)));
        let record = read_state_value(&base, 0, &[target_coin_key.clone()]).unwrap();
        let parent_keys: Vec<_> = std::iter::once(owner)
            .chain(std::iter::repeat_n(group, 5))
            .map(|bytes| AlignedValue::from(Nonce(HashOutput(bytes))))
            .collect();

        let sibling_coin_key = AlignedValue::from(Nonce(HashOutput([4; 32])));
        let mut coins: HashMap<AlignedValue, StateValue<Db>, Db> = HashMap::default();
        coins = coins.insert(sibling_coin_key, record.clone());
        if include_target_coin {
            coins = coins.insert(target_coin_key, record.clone());
        }
        let mut child = StateValue::Map(coins);

        for level in (0..parent_keys.len()).rev() {
            let sibling_key = AlignedValue::from(Nonce(HashOutput([20 + level as u8; 32])));
            let mut parents: HashMap<AlignedValue, StateValue<Db>, Db> = HashMap::default();
            parents = parents.insert(
                sibling_key,
                StateValue::Map(HashMap::default()),
            );
            if missing_parent != Some(level) {
                parents = parents.insert(parent_keys[level].clone(), child);
            }
            child = StateValue::Map(parents);
        }

        let state = ChargedState::new(StateValue::Array(vec![child].into()));
        QueryContext::new(state, ContractAddress(HashOutput(ADDRESS)))
    }

    fn deep_parent_map_insert_plan(parent_count: usize) -> Plan {
        let mut value = map_insert_plan_json();
        let inputs = value["circuit"]["inputs"].as_array_mut().unwrap();
        inputs.insert(
            0,
            json!({"name":"owner", "type":"Bytes<32>", "visibility":"public"}),
        );
        inputs.insert(
            1,
            json!({"name":"group", "type":"Bytes<32>", "visibility":"public"}),
        );

        let mut schema = json!({"composite":coin_schema()});
        for _ in 0..=parent_count {
            schema = json!({"map":["Bytes<32>", schema]});
        }
        value["state"][0]["kind"]["tree"] = schema;
        value["operations"][0]["keys"] = Json::Array(
            (0..parent_count)
                .map(|index| {
                    json!({
                        "alignment":"bytes32",
                        "expression":reference(if index == 0 { "owner" } else { "group" })
                    })
                })
                .collect(),
        );

        let mut plan: Plan = serde_json::from_value(value).unwrap();
        plan.target = Some(profile::NAME.into());
        plan.target_profile = Some(profile::target_json());
        plan
    }

    fn deep_parent_map_context(
        owner: [u8; 32],
        group: [u8; 32],
        parent_count: usize,
        include_target_coin: bool,
        missing_parent: Option<usize>,
    ) -> QueryContext<Db> {
        assert!(parent_count > 0);
        let base = context_with_schema(&coin_schema(), NONCE, NONCE, 5);
        let target_coin_key = AlignedValue::from(Nonce(HashOutput(NONCE)));
        let record = read_state_value(&base, 0, &[target_coin_key.clone()]).unwrap();
        let parent_keys: Vec<_> = std::iter::once(owner)
            .chain(std::iter::repeat_n(group, parent_count - 1))
            .map(|bytes| AlignedValue::from(Nonce(HashOutput(bytes))))
            .collect();

        let sibling_coin_key = AlignedValue::from(Nonce(HashOutput([4; 32])));
        let mut coins: HashMap<AlignedValue, StateValue<Db>, Db> = HashMap::default();
        coins = coins.insert(sibling_coin_key, record.clone());
        if include_target_coin {
            coins = coins.insert(target_coin_key, record.clone());
        }
        let mut child = StateValue::Map(coins);

        for level in (0..parent_keys.len()).rev() {
            let sibling_key = AlignedValue::from(Nonce(HashOutput([40 + level as u8; 32])));
            let mut parents: HashMap<AlignedValue, StateValue<Db>, Db> = HashMap::default();
            parents = parents.insert(sibling_key, StateValue::Map(HashMap::default()));
            if missing_parent != Some(level) {
                parents = parents.insert(parent_keys[level].clone(), child);
            }
            child = StateValue::Map(parents);
        }

        let state = ChargedState::new(StateValue::Array(vec![child].into()));
        QueryContext::new(state, ContractAddress(HashOutput(ADDRESS)))
    }

    fn map_insert_inputs(
        key: [u8; 32],
        coin: &ShieldedCoinInfo,
        is_contract: bool,
        recipient: [u8; 32],
        commitment: Commitment,
    ) -> BTreeMap<String, Json> {
        BTreeMap::from([
            ("key".into(), bytes_json(&key)),
            ("nonce".into(), bytes_json(&coin.nonce.0.0)),
            ("color".into(), bytes_json(&coin.type_.0.0)),
            ("amount".into(), json!(coin.value.to_string())),
            ("isContract".into(), json!(is_contract)),
            ("recipient".into(), bytes_json(&recipient)),
            ("commitment".into(), bytes_json(&commitment.0.0)),
        ])
    }

    fn send_plan() -> Plan {
        let mut value = spend_plan_json();
        value["entrypoint"] = json!("send");
        value["circuit"]["inputs"]
            .as_array_mut()
            .unwrap()
            .extend([
                json!({"name":"sendAmount", "type":"UIntRange<340282366920938463463374607431768211456>", "visibility":"private"}),
                json!({"name":"changeNonce", "type":"Bytes<32>", "visibility":"private"}),
                json!({"name":"changeAmount", "type":"UIntRange<340282366920938463463374607431768211456>", "visibility":"private"}),
                json!({"name":"changeCommitment", "type":"Bytes<32>", "visibility":"private"})
            ]);
        value["operations"][4] = json!({
            "op":"sendShieldedFromMap",
            "nonce":reference("coin_nonce"),
            "color":reference("coin_color"),
            "inputAmount":reference("coin_value"),
            "sendAmount":reference("sendAmount"),
            "recipient":reference("recipient"),
            "nullifier":reference("sourceNullifier"),
            "outputCommitment":reference("sourceCommitment"),
            "changeCommitment":reference("changeCommitment")
        });
        value["operations"].as_array_mut().unwrap().push(json!({
            "op":"receiveShieldedToMap",
            "slot":0,
            "nonce":reference("changeNonce"),
            "color":reference("coin_color"),
            "amount":reference("changeAmount"),
            "commitment":reference("changeCommitment")
        }));
        value["operations"]
            .as_array_mut()
            .unwrap()
            .insert(6, json!({"op":"checkpoint"}));
        let mut plan: Plan = serde_json::from_value(value).unwrap();
        plan.target = Some(profile::NAME.into());
        plan.target_profile = Some(profile::target_json());
        plan
    }

    fn relay_plan_json() -> Json {
        let mut value = spend_plan_json();
        value["entrypoint"] = json!("relayShieldedImmediate");
        value["circuit"]["inputs"] = json!([
            {"name":"nonce", "type":"Bytes<32>", "visibility":"private"},
            {"name":"color", "type":"Bytes<32>", "visibility":"private"},
            {"name":"amount", "type":"UIntRange<340282366920938463463374607431768211456>", "visibility":"private"},
            {"name":"recipient", "type":"Bytes<32>", "visibility":"private"},
            {"name":"inputCommitment", "type":"Bytes<32>", "visibility":"private"},
            {"name":"nullifier", "type":"Bytes<32>", "visibility":"private"},
            {"name":"outputCommitment", "type":"Bytes<32>", "visibility":"private"},
            {"name":"entryPoint", "type":"Bytes<32>", "visibility":"private"},
            {"name":"callCommitment", "type":"Native", "visibility":"private"}
        ]);
        value["operations"] = json!([
            {"op":"readContractAddress", "destination":"selfAddress"},
            {
                "op":"relayShieldedImmediate",
                "nonce":reference("nonce"),
                "color":reference("color"),
                "amount":reference("amount"),
                "recipient":reference("recipient"),
                "inputCommitment":reference("inputCommitment"),
                "nullifier":reference("nullifier"),
                "outputCommitment":reference("outputCommitment")
            },
            {
                "op":"claimcontractcall",
                "address":reference("recipient"),
                "entryPointHash":reference("entryPoint"),
                "commitment":reference("callCommitment")
            }
        ]);
        value["reads"] = json!([{
            "name":"selfAddress",
            "type":"Bytes<32>",
            "projections":byte_projection_bindings("selfAddress", 32)
                .unwrap()
                .into_iter()
                .map(|(name, ty)| json!({"name":name, "type":ty}))
                .collect::<Vec<_>>()
        }]);
        value
    }

    fn relay_plan() -> Plan {
        let mut plan: Plan = serde_json::from_value(relay_plan_json()).unwrap();
        plan.target = Some(profile::NAME.into());
        plan.target_profile = Some(profile::target_json());
        plan
    }

    fn relay_inputs(
        input_commitment: [u8; 32],
        nullifier: [u8; 32],
        output_commitment: [u8; 32],
    ) -> BTreeMap<String, Json> {
        BTreeMap::from([
            ("nonce".into(), bytes_json(&NONCE)),
            ("color".into(), bytes_json(&COLOR)),
            ("amount".into(), json!("5")),
            ("recipient".into(), bytes_json(&RELAY_TARGET)),
            ("inputCommitment".into(), bytes_json(&input_commitment)),
            ("nullifier".into(), bytes_json(&nullifier)),
            ("outputCommitment".into(), bytes_json(&output_commitment)),
            ("entryPoint".into(), bytes_json(&ENTRY_POINT)),
            ("callCommitment".into(), json!("17")),
        ])
    }

    fn spend_inputs(nullifier: [u8; 32], commitment: [u8; 32]) -> BTreeMap<String, Json> {
        BTreeMap::from([
            ("nonce".into(), bytes_json(&NONCE)),
            ("recipient".into(), bytes_json(&RECIPIENT)),
            ("sourceNullifier".into(), bytes_json(&nullifier)),
            ("sourceCommitment".into(), bytes_json(&commitment)),
        ])
    }

    fn send_inputs(
        nullifier: [u8; 32],
        send_commitment: [u8; 32],
        send_amount: u128,
        change_nonce: [u8; 32],
        change_amount: u128,
        change_commitment: [u8; 32],
    ) -> BTreeMap<String, Json> {
        let mut inputs = spend_inputs(nullifier, send_commitment);
        inputs.insert("sendAmount".into(), json!(send_amount.to_string()));
        inputs.insert("changeNonce".into(), bytes_json(&change_nonce));
        inputs.insert("changeAmount".into(), json!(change_amount.to_string()));
        inputs.insert("changeCommitment".into(), bytes_json(&change_commitment));
        inputs
    }

    #[derive(Clone, Copy)]
    enum BookedCollection {
        Cell,
        Set,
        List,
    }

    fn booked_collection_context(
        plan: &Plan,
        commitment: Option<Commitment>,
    ) -> QueryContext<Db> {
        let config = plan
            .state
            .iter()
            .map(|declaration| {
                let tree = &declaration.kind["tree"];
                let initial = if let Some(schema) = tree.get("composite") {
                    default_record_value(schema).unwrap()
                } else {
                    json!([])
                };
                (declaration.name.clone(), initial)
            })
            .collect();
        let state = create_state(plan, &config).unwrap();
        let mut context = QueryContext::new(state, ContractAddress(HashOutput(ADDRESS)));
        if let Some(commitment) = commitment {
            context.call_context.com_indices =
                context.call_context.com_indices.insert(commitment, 41);
        }
        context
    }

    fn booked_recipient_inputs(
        coin: &ShieldedCoinInfo,
        is_contract: bool,
        recipient: [u8; 32],
    ) -> BTreeMap<String, Json> {
        BTreeMap::from([
            ("nonce".into(), bytes_json(&coin.nonce.0.0)),
            ("color".into(), bytes_json(&coin.type_.0.0)),
            ("amount".into(), json!(coin.value.to_string())),
            ("isContract".into(), json!(is_contract)),
            ("recipient".into(), bytes_json(&recipient)),
        ])
    }

    fn assert_booked_collection_record(
        collection: BookedCollection,
        plan: &Plan,
        context: &QueryContext<Db>,
        coin: &ShieldedCoinInfo,
        index: u64,
    ) {
        let expected = AlignedValue::from(coin.qualify(index));
        match collection {
            BookedCollection::Cell => {
                assert_eq!(read_state_aligned(context, 0, &[]).unwrap(), expected);
            }
            BookedCollection::Set => {
                let set_state = read_state_value(context, 1, &[]).unwrap();
                let StateValue::Map(members) = &set_state else {
                    panic!("qualified coin Set is not a Map")
                };
                assert_eq!(members.size(), 1);
                assert!(members.contains_key(&expected));
            }
            BookedCollection::List => {
                let (length, head) = native_list_value(
                    context,
                    2,
                    &[],
                    list_element_schema_at_path(plan, 2, 0).unwrap(),
                )
                .unwrap();
                assert_eq!(length, 1);
                assert_eq!(head, Some(expected));
            }
        }
    }

    fn context(key_nonce: [u8; 32], record_nonce: [u8; 32]) -> QueryContext<Db> {
        context_with_amount(key_nonce, record_nonce, 5)
    }

    fn context_with_amount(
        key_nonce: [u8; 32],
        record_nonce: [u8; 32],
        amount: u128,
    ) -> QueryContext<Db> {
        context_with_schema(&coin_schema(), key_nonce, record_nonce, amount)
    }

    fn context_with_schema(
        schema: &Json,
        key_nonce: [u8; 32],
        record_nonce: [u8; 32],
        amount: u128,
    ) -> QueryContext<Db> {
        let coin_schema = checked_record_schema(schema).unwrap();
        let record = aligned_record_value(
            &coin_schema,
            &[
                Value::Bytes(record_nonce.to_vec()),
                Value::Bytes(COLOR.to_vec()),
                Value::UInt {
                    number: amount.into(),
                    maximum: u128::MAX.into(),
                },
                Value::UInt {
                    number: 7u8.into(),
                    maximum: u64::MAX.into(),
                },
            ],
        )
        .unwrap();
        let mut coins: HashMap<AlignedValue, StateValue<Db>, Db> = HashMap::default();
        coins = coins.insert(
            AlignedValue::from(Nonce(HashOutput(key_nonce))),
            StateValue::Cell(Sp::new(record)),
        );
        let state = ChargedState::new(StateValue::Array(
            vec![StateValue::Map(coins)].into(),
        ));
        QueryContext::new(state, ContractAddress(HashOutput(ADDRESS)))
    }

    fn context_with_send_outputs(
        key_nonce: [u8; 32],
        record_nonce: [u8; 32],
        amount: u128,
        send_commitment: Commitment,
        send_index: u64,
        change_commitment: Commitment,
        change_index: u64,
    ) -> QueryContext<Db> {
        context_with_schema_send_outputs(
            &coin_schema(),
            key_nonce,
            record_nonce,
            amount,
            send_commitment,
            send_index,
            change_commitment,
            change_index,
        )
    }

    fn context_with_relay_bookings(
        input_commitment: Commitment,
        input_index: u64,
        output_commitment: Commitment,
        output_index: u64,
    ) -> QueryContext<Db> {
        let mut context = context(NONCE, NONCE);
        context.call_context.com_indices = context
            .call_context
            .com_indices
            .insert(input_commitment, input_index)
            .insert(output_commitment, output_index);
        context
    }

    fn context_with_schema_send_outputs(
        schema: &Json,
        key_nonce: [u8; 32],
        record_nonce: [u8; 32],
        amount: u128,
        send_commitment: Commitment,
        send_index: u64,
        change_commitment: Commitment,
        change_index: u64,
    ) -> QueryContext<Db> {
        let mut context = context_with_schema(schema, key_nonce, record_nonce, amount);
        context.call_context.com_indices =
            context
                .call_context
                .com_indices
                .insert(send_commitment, send_index)
                .insert(change_commitment, change_index);
        context
    }

    fn expected_relay_effects() -> (Commitment, Nullifier, Commitment) {
        let coin = ShieldedCoinInfo {
            nonce: Nonce(HashOutput(NONCE)),
            type_: ShieldedTokenType(HashOutput(COLOR)),
            value: 5,
        };
        let input_commitment = coin.commitment(&Recipient::Contract(ContractAddress(HashOutput(
            ADDRESS,
        ))));
        let nullifier = coin.nullifier(&SenderEvidence::Contract(ContractAddress(HashOutput(
            ADDRESS,
        ))));
        let output_coin = coin.evolve_from(
            b"midnight:kernel:nonce_evolve",
            coin.value,
            coin.type_,
        );
        let output_commitment = output_coin
            .commitment(&Recipient::Contract(ContractAddress(HashOutput(RELAY_TARGET))));
        assert_eq!(
            input_commitment.0,
            HashOutput(hash_from_hex(
                "84a93c4d7971bb71252e9b01a8cc75f4daffdcac90c25c3d3ea484a1b6eae3a0"
            ))
        );
        assert_eq!(
            nullifier.0,
            HashOutput(hash_from_hex(
                "d119520f9cd70fb3b835e7421773629b1991e38d642ff9b6b69eb9ed1bf86c24"
            ))
        );
        assert_eq!(
            output_commitment.0,
            HashOutput(hash_from_hex(
                "142498ccc64b0b945dbabf4804b879f555b3e1eefe9251b9d6e4abaad1ca5a0b"
            ))
        );
        (input_commitment, nullifier, output_commitment)
    }

    #[test]
    fn raw_shielded_claims_use_the_matching_pinned_kernel_fragment() {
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

            let expected_fragment: Program = match kind {
                "nullifier" => onchain_runtime::program_fragments::kernel_claim_zswap_nullifier!(
                    (),
                    (),
                    Nullifier(HashOutput(digest))
                )
                .into_iter()
                .collect(),
                "receive" => onchain_runtime::program_fragments::kernel_claim_zswap_coin_receive!(
                    (),
                    (),
                    Commitment(HashOutput(digest))
                )
                .into_iter()
                .collect(),
                "spend" => onchain_runtime::program_fragments::kernel_claim_zswap_coin_spend!(
                    (),
                    (),
                    Commitment(HashOutput(digest))
                )
                .into_iter()
                .collect(),
                _ => unreachable!(),
            };
            assert!(execution
                .program
                .windows(expected_fragment.len())
                .any(|operations| operations == expected_fragment));

            match kind {
                "nullifier" => assert!(execution
                    .after
                    .effects
                    .claimed_nullifiers
                    .member(&Nullifier(HashOutput(digest)))),
                "receive" => assert!(execution
                    .after
                    .effects
                    .claimed_shielded_receives
                    .member(&Commitment(HashOutput(digest)))),
                "spend" => assert!(execution
                    .after
                    .effects
                    .claimed_shielded_spends
                    .member(&Commitment(HashOutput(digest)))),
                _ => unreachable!(),
            }
        }
    }

    #[test]
    fn raw_shielded_claims_honor_guards_and_deduplicate_repeated_digests() {
        for (kind, digest_byte) in [("nullifier", 6), ("receive", 7), ("spend", 8)] {
            let plan = raw_shielded_claim_plan(kind, true, true);
            for enabled in [false, true] {
                let state = create_state(&plan, &BTreeMap::new()).unwrap();
                let context = QueryContext::new(state, ContractAddress(HashOutput(ADDRESS)));
                let digest = [digest_byte; 32];
                let inputs = BTreeMap::from([
                    ("digest".into(), bytes_json(&digest)),
                    ("enabled".into(), json!(enabled)),
                ]);
                let execution = prepare_with_context(
                    &plan,
                    &inputs,
                    context,
                    &ledger::structure::INITIAL_PARAMETERS,
                )
                .unwrap();

                match kind {
                    "nullifier" => assert_eq!(
                        execution.after.effects.claimed_nullifiers.size(),
                        usize::from(enabled)
                    ),
                    "receive" => assert_eq!(
                        execution.after.effects.claimed_shielded_receives.size(),
                        usize::from(enabled)
                    ),
                    "spend" => assert_eq!(
                        execution.after.effects.claimed_shielded_spends.size(),
                        usize::from(enabled)
                    ),
                    _ => unreachable!(),
                }
            }
        }
    }

    #[test]
    #[ignore = "requires fresh ZKIR 3.2.1 artifacts from tests/QualifiedCoinRecipient.lean"]
    fn explicit_booked_recipient_collections_match_typed_ledger_bookings() {
        let coin = ShieldedCoinInfo {
            nonce: Nonce(HashOutput(NONCE)),
            type_: ShieldedTokenType(HashOutput(COLOR)),
            value: 5,
        };
        let parameters = &ledger::structure::INITIAL_PARAMETERS;
        let artifact_dir = std::path::PathBuf::from(
            std::env::var_os("NOCTIUM_EXPLICIT_RECIPIENT_DIR")
                .expect("set NOCTIUM_EXPLICIT_RECIPIENT_DIR to the emitted contract artifacts"),
        );
        for (collection, entrypoint) in [
            (BookedCollection::Cell, "writeCellTo"),
            (BookedCollection::Set, "insertSetTo"),
            (BookedCollection::List, "pushListTo"),
        ] {
            let stem = format!("QualifiedCoinRecipient.{entrypoint}");
            let plan: Plan = serde_json::from_slice(
                &std::fs::read(artifact_dir.join(format!("{stem}.impact.json"))).unwrap(),
            )
            .unwrap();
            let circuit_bytes = std::fs::read(artifact_dir.join(format!("{stem}.zkir"))).unwrap();
            let circuit = IrSource::load(circuit_bytes.as_slice()).unwrap();

            for (is_contract, recipient_bytes) in [(false, RECIPIENT), (true, RELAY_TARGET)] {
                let recipient = if is_contract {
                    Recipient::Contract(ContractAddress(HashOutput(recipient_bytes)))
                } else {
                    Recipient::User(PublicKey(HashOutput(recipient_bytes)))
                };
                let commitment = coin.commitment(&recipient);
                let inputs = booked_recipient_inputs(&coin, is_contract, recipient_bytes);
                let execution = prepare_with_context(
                    &plan,
                    &inputs,
                    booked_collection_context(&plan, Some(commitment)),
                    parameters,
                )
                .unwrap_or_else(|error| panic!("booked recipient was rejected: {error:#}"));
                assert_booked_collection_record(collection, &plan, &execution.after, &coin, 41);
                let checked_schedule = execution
                    .preimage
                    .check(&circuit)
                    .unwrap_or_else(|error| panic!("compiled preimage check failed: {error:#}"));
                assert_eq!(checked_schedule, execution.activity_schedule);
                super::check(&execution, &circuit)
                    .unwrap_or_else(|error| panic!("compiled relation check failed: {error:#}"));

                let wrong_address = [7; 32];
                assert!(prepare_with_context(
                    &plan,
                    &booked_recipient_inputs(&coin, is_contract, wrong_address),
                    booked_collection_context(&plan, Some(commitment)),
                    parameters,
                )
                .is_err());

                assert!(prepare_with_context(
                    &plan,
                    &booked_recipient_inputs(&coin, !is_contract, recipient_bytes),
                    booked_collection_context(&plan, Some(commitment)),
                    parameters,
                )
                .is_err());

                assert!(prepare_with_context(
                    &plan,
                    &inputs,
                    booked_collection_context(&plan, None),
                    parameters,
                )
                .is_err());
            }

            let wallet = Recipient::User(PublicKey(HashOutput(RECIPIENT)));
            let contract = Recipient::Contract(ContractAddress(HashOutput(RECIPIENT)));
            let wallet_commitment = coin.commitment(&wallet);
            let contract_commitment = coin.commitment(&contract);
            assert_ne!(wallet_commitment, contract_commitment);
            for contract_first in [false, true] {
                let (first, second) = if contract_first {
                    (contract_commitment, wallet_commitment)
                } else {
                    (wallet_commitment, contract_commitment)
                };
                let mut context = booked_collection_context(&plan, None);
                context.call_context.com_indices = context
                    .call_context
                    .com_indices
                    .insert(first, 0)
                    .insert(second, 1);
                for is_contract in [false, true] {
                    let inputs = booked_recipient_inputs(&coin, is_contract, RECIPIENT);
                    let execution =
                        prepare_with_context(&plan, &inputs, context.clone(), parameters)
                            .unwrap_or_else(|error| {
                                panic!("matching recipient tag was rejected: {error:#}")
                            });
                    let index = if is_contract == contract_first { 0 } else { 1 };
                    assert_booked_collection_record(
                        collection, &plan, &execution.after, &coin, index,
                    );
                    assert_eq!(
                        execution.preimage.check(&circuit).unwrap(),
                        execution.activity_schedule
                    );
                    assert_eq!(
                        super::check(&execution, &circuit).unwrap(),
                        execution.activity_schedule
                    );

                    let other_commitment = if is_contract {
                        wallet_commitment
                    } else {
                        contract_commitment
                    };
                    let mut missing = execution.after.clone();
                    missing.call_context.com_indices =
                        booked_collection_context(&plan, Some(other_commitment))
                            .call_context
                            .com_indices;
                    let (slot, coin_kind) = match collection {
                        BookedCollection::Cell => (0, "shielded coin Cell"),
                        BookedCollection::Set => (1, "shielded coin Set"),
                        BookedCollection::List => (2, "qualified coin List"),
                    };
                    let before = read_state_value(&missing, slot, &[]).unwrap();
                    let error = prepare_with_context(&plan, &inputs, missing.clone(), parameters)
                        .err()
                        .expect("booking for the other tag must not qualify the coin");
                    let expected =
                        format!("{coin_kind} commitment is absent from the current transaction");
                    assert!(
                        error.chain().any(|cause| cause.to_string() == expected),
                        "{error:#}"
                    );
                    assert_eq!(read_state_value(&missing, slot, &[]).unwrap(), before);
                }
            }
        }
    }

    #[test]
    fn shielded_coin_map_insert_uses_independent_key_and_current_booking() {
        let plan = map_insert_plan();
        let coin = ShieldedCoinInfo {
            nonce: Nonce(HashOutput([9; 32])),
            type_: ShieldedTokenType(HashOutput(COLOR)),
            value: 5,
        };
        let parameters = &ledger::structure::INITIAL_PARAMETERS;

        for (is_contract, recipient_bytes) in [(false, RECIPIENT), (true, RELAY_TARGET)] {
            let recipient = if is_contract {
                Recipient::Contract(ContractAddress(HashOutput(recipient_bytes)))
            } else {
                Recipient::User(PublicKey(HashOutput(recipient_bytes)))
            };
            let commitment = coin.commitment(&recipient);
            let mut context = context_with_schema(&coin_schema(), NONCE, NONCE, 5);
            context.call_context.com_indices =
                context.call_context.com_indices.insert(commitment, 41);
            let inputs = map_insert_inputs(NONCE, &coin, is_contract, recipient_bytes, commitment);
            let execution = prepare_with_context(&plan, &inputs, context.clone(), parameters)
                .unwrap_or_else(|error| panic!("booked coin Map insertion failed: {error:#}"));

            let key = AlignedValue::from(Nonce(HashOutput(NONCE)));
            assert_ne!(key, AlignedValue::from(coin.nonce));
            assert_eq!(
                read_state_aligned(&execution.after, 0, &[key.clone()]).unwrap(),
                AlignedValue::from(coin.qualify(41))
            );
            assert_eq!(execution.after.effects.claimed_nullifiers.size(), 0);
            assert_eq!(execution.after.effects.claimed_shielded_spends.size(), 0);
            assert_eq!(execution.after.effects.claimed_shielded_receives.size(), 0);

            let original_record = read_state_aligned(&context, 0, &[key.clone()]).unwrap();
            let mut no_booking = context.clone();
            no_booking.call_context.com_indices = Default::default();
            assert!(prepare_with_context(&plan, &inputs, no_booking, parameters).is_err());
            assert_eq!(
                read_state_aligned(&context, 0, &[key.clone()]).unwrap(),
                original_record
            );

            for (wrong_kind, wrong_bytes) in [(is_contract, [7; 32]), (!is_contract, recipient_bytes)] {
                let wrong_recipient = if wrong_kind {
                    Recipient::Contract(ContractAddress(HashOutput(wrong_bytes)))
                } else {
                    Recipient::User(PublicKey(HashOutput(wrong_bytes)))
                };
                let wrong_inputs = map_insert_inputs(
                    NONCE, &coin, wrong_kind, wrong_bytes, coin.commitment(&wrong_recipient),
                );
                let error =
                    prepare_with_context(&plan, &wrong_inputs, context.clone(), parameters)
                        .err()
                        .expect("a booking for a different recipient must not qualify the coin");
                assert!(error.to_string().contains("absent from the current transaction"));
            }
            assert_eq!(
                read_state_aligned(&context, 0, &[key]).unwrap(),
                original_record
            );
        }

        if let Some(artifact_dir) = std::env::var_os("NOCTIUM_BOOKED_COIN_MAP_DIR") {
            let artifact_dir = std::path::PathBuf::from(artifact_dir);
            let artifact_plan: Plan = serde_json::from_slice(
                &std::fs::read(artifact_dir.join("BookedCoinMap.store.impact.json")).unwrap(),
            )
            .unwrap();
            let circuit_bytes =
                std::fs::read(artifact_dir.join("BookedCoinMap.store.zkir")).unwrap();
            let circuit = IrSource::load(circuit_bytes.as_slice()).unwrap();
            let recipient = Recipient::User(PublicKey(HashOutput(RECIPIENT)));
            let commitment = coin.commitment(&recipient);
            let mut context = context_with_schema(
                &artifact_plan.state[0].kind["tree"]["map"][1]["composite"],
                NONCE,
                NONCE,
                5,
            );
            context.call_context.com_indices =
                context.call_context.com_indices.insert(commitment, 41);
            let artifact_inputs = BTreeMap::from([
                ("key".into(), bytes_json(&NONCE)),
                ("nonce".into(), bytes_json(&coin.nonce.0.0)),
                ("color".into(), bytes_json(&coin.type_.0.0)),
                ("amount".into(), json!(coin.value.to_string())),
                ("isContract".into(), json!(false)),
                ("recipient".into(), bytes_json(&RECIPIENT)),
            ]);
            let execution =
                prepare_with_context(&artifact_plan, &artifact_inputs, context, parameters)
                    .unwrap_or_else(|error| {
                        panic!("emitted BookedCoinMap artifact failed: {error:#}")
                    });
            assert_eq!(
                read_state_aligned(
                    &execution.after,
                    0,
                    &[AlignedValue::from(Nonce(HashOutput(NONCE)))],
                )
                .unwrap(),
                AlignedValue::from(coin.qualify(41))
            );
            assert_eq!(
                check(&execution, &circuit).unwrap(),
                execution.activity_schedule
            );
            assert_eq!(execution.after.effects.claimed_nullifiers.size(), 0);
            assert_eq!(execution.after.effects.claimed_shielded_spends.size(), 0);
            assert_eq!(execution.after.effects.claimed_shielded_receives.size(), 0);
        }
    }

    #[test]
    fn shielded_coin_map_insert_supports_one_existing_owner_map() {
        let plan = nested_map_insert_plan();
        let coin = ShieldedCoinInfo {
            nonce: Nonce(HashOutput([9; 32])),
            type_: ShieldedTokenType(HashOutput(COLOR)),
            value: 5,
        };
        let owner_bytes = [6; 32];
        let owner = AlignedValue::from(Nonce(HashOutput(owner_bytes)));
        let sibling_owner = AlignedValue::from(Nonce(HashOutput([8; 32])));
        let key = AlignedValue::from(Nonce(HashOutput(NONCE)));
        let parameters = &ledger::structure::INITIAL_PARAMETERS;

        for (is_contract, recipient_bytes) in [(false, RECIPIENT), (true, RELAY_TARGET)] {
            let recipient = if is_contract {
                Recipient::Contract(ContractAddress(HashOutput(recipient_bytes)))
            } else {
                Recipient::User(PublicKey(HashOutput(recipient_bytes)))
            };
            let commitment = coin.commitment(&recipient);
            let mut context = nested_map_context(&coin_schema(), Some(owner_bytes));
            context.call_context.com_indices =
                context.call_context.com_indices.insert(commitment, 41);
            let mut inputs = map_insert_inputs(NONCE, &coin, is_contract, recipient_bytes, commitment);
            inputs.insert("owner".into(), bytes_json(&owner_bytes));

            let execution = prepare_with_context(&plan, &inputs, context.clone(), parameters)
                .unwrap_or_else(|error| panic!("nested booked coin Map insertion failed: {error:#}"));
            assert_ne!(key, AlignedValue::from(coin.nonce));
            assert_eq!(
                read_state_aligned(&execution.after, 0, &[owner.clone(), key.clone()]).unwrap(),
                AlignedValue::from(coin.qualify(41))
            );
            assert_eq!(
                read_state_aligned(&execution.after, 0, &[sibling_owner.clone(), key.clone()]).unwrap(),
                read_state_aligned(&context, 0, &[sibling_owner.clone(), key.clone()]).unwrap(),
                "inserting under one owner must preserve the sibling owner's entry"
            );
            assert_eq!(execution.after.effects.claimed_nullifiers.size(), 0);
            assert_eq!(execution.after.effects.claimed_shielded_spends.size(), 0);
            assert_eq!(execution.after.effects.claimed_shielded_receives.size(), 0);

            let original_record = read_state_aligned(&context, 0, &[owner.clone(), key.clone()]).unwrap();
            let mut no_booking = context.clone();
            no_booking.call_context.com_indices = Default::default();
            assert!(prepare_with_context(&plan, &inputs, no_booking, parameters).is_err());
            assert_eq!(
                read_state_aligned(&context, 0, &[owner.clone(), key.clone()]).unwrap(),
                original_record
            );

            let mut missing_parent = nested_map_context(&coin_schema(), None);
            missing_parent.call_context.com_indices =
                missing_parent.call_context.com_indices.insert(commitment, 41);
            assert!(prepare_with_context(&plan, &inputs, missing_parent.clone(), parameters).is_err());
            assert!(read_state_value(&missing_parent, 0, &[owner.clone(), key.clone()]).is_err());

            for (wrong_kind, wrong_bytes) in [(is_contract, [7; 32]), (!is_contract, recipient_bytes)] {
                let wrong_recipient = if wrong_kind {
                    Recipient::Contract(ContractAddress(HashOutput(wrong_bytes)))
                } else {
                    Recipient::User(PublicKey(HashOutput(wrong_bytes)))
                };
                let mut wrong_inputs = inputs.clone();
                wrong_inputs.insert("isContract".into(), json!(wrong_kind));
                wrong_inputs.insert("recipient".into(), bytes_json(&wrong_bytes));
                wrong_inputs.insert(
                    "commitment".into(),
                    bytes_json(&coin.commitment(&wrong_recipient).0.0),
                );
                assert!(prepare_with_context(
                    &plan,
                    &wrong_inputs,
                    context.clone(),
                    parameters,
                )
                .is_err());
            }
            assert_eq!(
                read_state_aligned(&context, 0, &[owner.clone(), key.clone()]).unwrap(),
                original_record
            );
        }

        if let Some(artifact_dir) = std::env::var_os("NOCTIUM_NESTED_BOOKED_COIN_MAP_DIR") {
            let artifact_dir = std::path::PathBuf::from(artifact_dir);
            let artifact_plan: Plan = serde_json::from_slice(
                &std::fs::read(artifact_dir.join("NestedBookedCoinMap.store.impact.json")).unwrap(),
            )
            .unwrap();
            let circuit_bytes =
                std::fs::read(artifact_dir.join("NestedBookedCoinMap.store.zkir")).unwrap();
            let circuit = IrSource::load(circuit_bytes.as_slice()).unwrap();
            let recipient = Recipient::User(PublicKey(HashOutput(RECIPIENT)));
            let commitment = coin.commitment(&recipient);
            let mut context = nested_map_context(
                &artifact_plan.state[0].kind["tree"]["map"][1]["map"][1]["composite"],
                Some(owner_bytes),
            );
            context.call_context.com_indices =
                context.call_context.com_indices.insert(commitment, 41);
            let mut artifact_inputs = map_insert_inputs(NONCE, &coin, false, RECIPIENT, commitment);
            artifact_inputs.insert("owner".into(), bytes_json(&owner_bytes));
            artifact_inputs.remove("commitment");
            let execution = prepare_with_context(
                &artifact_plan,
                &artifact_inputs,
                context,
                parameters,
            )
            .unwrap_or_else(|error| {
                panic!("emitted NestedBookedCoinMap artifact failed: {error:#}")
            });
            assert_eq!(
                read_state_aligned(&execution.after, 0, &[owner, key]).unwrap(),
                AlignedValue::from(coin.qualify(41))
            );
            assert_eq!(check(&execution, &circuit).unwrap(), execution.activity_schedule);
            assert_eq!(execution.after.effects.claimed_nullifiers.size(), 0);
            assert_eq!(execution.after.effects.claimed_shielded_spends.size(), 0);
            assert_eq!(execution.after.effects.claimed_shielded_receives.size(), 0);
        }
    }

    #[test]
    fn shielded_coin_map_insert_supports_two_existing_parent_maps() {
        let plan = two_parent_map_insert_plan();
        let coin = ShieldedCoinInfo {
            nonce: Nonce(HashOutput([9; 32])),
            type_: ShieldedTokenType(HashOutput(COLOR)),
            value: 5,
        };
        let owner_bytes = [6; 32];
        let collection_bytes = [9; 32];
        let owner = AlignedValue::from(Nonce(HashOutput(owner_bytes)));
        let collection = AlignedValue::from(Nonce(HashOutput(collection_bytes)));
        let key = AlignedValue::from(Nonce(HashOutput(NONCE)));
        let sibling_owner = AlignedValue::from(Nonce(HashOutput([8; 32])));
        let sibling_collection = AlignedValue::from(Nonce(HashOutput([7; 32])));
        let sibling_coin = AlignedValue::from(Nonce(HashOutput([4; 32])));
        let parameters = &ledger::structure::INITIAL_PARAMETERS;

        for (is_contract, recipient_bytes) in [(false, RECIPIENT), (true, RELAY_TARGET)] {
            let recipient = if is_contract {
                Recipient::Contract(ContractAddress(HashOutput(recipient_bytes)))
            } else {
                Recipient::User(PublicKey(HashOutput(recipient_bytes)))
            };
            let commitment = coin.commitment(&recipient);
            let mut inputs = map_insert_inputs(NONCE, &coin, is_contract, recipient_bytes, commitment);
            inputs.insert("owner".into(), bytes_json(&owner_bytes));
            inputs.insert("collection".into(), bytes_json(&collection_bytes));

            for overwrite in [false, true] {
                let mut context = two_parent_map_context(
                    &coin_schema(),
                    Some(owner_bytes),
                    Some(collection_bytes),
                    overwrite,
                );
                context.call_context.com_indices =
                    context.call_context.com_indices.insert(commitment, 41);
                let target_path = [owner.clone(), collection.clone(), key.clone()];
                let original_record = read_state_aligned(&context, 0, &target_path).ok();
                assert_eq!(original_record.is_some(), overwrite);

                let execution = prepare_with_context(&plan, &inputs, context.clone(), parameters)
                    .unwrap_or_else(|error| {
                        panic!("two-parent booked coin Map insertion failed: {error:#}")
                    });
                assert_ne!(key, AlignedValue::from(coin.nonce));
                let stored = read_state_aligned(&execution.after, 0, &target_path).unwrap();
                assert_eq!(stored, AlignedValue::from(coin.qualify(41)));
                if let Some(original_record) = &original_record {
                    assert_ne!(
                        stored,
                        original_record.clone(),
                        "existing coin Map entry must be overwritten"
                    );
                }

                for sibling_path in [
                    [sibling_owner.clone(), sibling_collection.clone(), key.clone()],
                    [owner.clone(), sibling_collection.clone(), key.clone()],
                    [owner.clone(), collection.clone(), sibling_coin.clone()],
                ] {
                    assert_eq!(
                        read_state_value(&execution.after, 0, &sibling_path).unwrap(),
                        read_state_value(&context, 0, &sibling_path).unwrap(),
                        "inserting under one parent path must preserve sibling entries"
                    );
                }
                assert_eq!(execution.after.effects.claimed_nullifiers.size(), 0);
                assert_eq!(execution.after.effects.claimed_shielded_spends.size(), 0);
                assert_eq!(execution.after.effects.claimed_shielded_receives.size(), 0);

                let mut no_booking = context.clone();
                no_booking.call_context.com_indices = Default::default();
                let error = prepare_with_context(&plan, &inputs, no_booking, parameters)
                    .err()
                    .expect("a coin without a current booking must not be inserted");
                assert!(error.to_string().contains("absent from the current transaction"));

                for (wrong_kind, wrong_bytes) in
                    [(is_contract, [7; 32]), (!is_contract, recipient_bytes)]
                {
                    let wrong_recipient = if wrong_kind {
                        Recipient::Contract(ContractAddress(HashOutput(wrong_bytes)))
                    } else {
                        Recipient::User(PublicKey(HashOutput(wrong_bytes)))
                    };
                    let mut wrong_inputs = inputs.clone();
                    wrong_inputs.insert("isContract".into(), json!(wrong_kind));
                    wrong_inputs.insert("recipient".into(), bytes_json(&wrong_bytes));
                    wrong_inputs.insert(
                        "commitment".into(),
                        bytes_json(&coin.commitment(&wrong_recipient).0.0),
                    );
                    let error = prepare_with_context(
                        &plan,
                        &wrong_inputs,
                        context.clone(),
                        parameters,
                    )
                    .err()
                    .expect("a booking for a different recipient must not qualify the coin");
                    assert!(error.to_string().contains("absent from the current transaction"));
                }

                assert_eq!(
                    read_state_aligned(&context, 0, &target_path).ok(),
                    original_record,
                    "failed booking checks must leave the input context unchanged"
                );
            }

            for (missing_owner, missing_collection) in
                [(None, Some(collection_bytes)), (Some(owner_bytes), None)]
            {
                let mut missing_parent = two_parent_map_context(
                    &coin_schema(),
                    missing_owner,
                    missing_collection,
                    false,
                );
                missing_parent.call_context.com_indices =
                    missing_parent.call_context.com_indices.insert(commitment, 41);
                assert!(prepare_with_context(
                    &plan,
                    &inputs,
                    missing_parent.clone(),
                    parameters,
                )
                .is_err());
                assert!(
                    read_state_value(&missing_parent, 0, &[owner.clone(), collection.clone()])
                        .is_err(),
                    "insertion must reject a missing parent at either level"
                );
            }
        }

        if let Some(artifact_dir) = std::env::var_os("NOCTIUM_DEEP_BOOKED_COIN_MAP_DIR") {
            let artifact_dir = std::path::PathBuf::from(artifact_dir);
            let artifact_plan: Plan = serde_json::from_slice(
                &std::fs::read(artifact_dir.join("DeepBookedCoinMap.store.impact.json")).unwrap(),
            )
            .unwrap();
            let circuit_bytes =
                std::fs::read(artifact_dir.join("DeepBookedCoinMap.store.zkir")).unwrap();
            let circuit = IrSource::load(circuit_bytes.as_slice()).unwrap();
            let recipient = Recipient::User(PublicKey(HashOutput(RECIPIENT)));
            let commitment = coin.commitment(&recipient);
            let coin_schema = &artifact_plan.state[0].kind["tree"]["map"][1]["map"][1]["map"]
                [1]["composite"];
            let mut context = two_parent_map_context(
                coin_schema,
                Some(owner_bytes),
                Some(collection_bytes),
                false,
            );
            context.call_context.com_indices =
                context.call_context.com_indices.insert(commitment, 41);
            let mut artifact_inputs =
                map_insert_inputs(NONCE, &coin, false, RECIPIENT, commitment);
            artifact_inputs.insert("owner".into(), bytes_json(&owner_bytes));
            artifact_inputs.insert("group".into(), bytes_json(&collection_bytes));
            artifact_inputs.remove("commitment");
            let execution = prepare_with_context(
                &artifact_plan,
                &artifact_inputs,
                context,
                parameters,
            )
            .unwrap_or_else(|error| panic!("emitted DeepBookedCoinMap artifact failed: {error:#}"));
            assert_eq!(
                read_state_aligned(
                    &execution.after,
                    0,
                    &[owner.clone(), collection.clone(), key.clone()],
                )
                .unwrap(),
                AlignedValue::from(coin.qualify(41))
            );
            assert_eq!(check(&execution, &circuit).unwrap(), execution.activity_schedule);
            assert_eq!(execution.after.effects.claimed_nullifiers.size(), 0);
            assert_eq!(execution.after.effects.claimed_shielded_spends.size(), 0);
            assert_eq!(execution.after.effects.claimed_shielded_receives.size(), 0);
        }
    }

    #[test]
    fn shielded_coin_map_insert_supports_six_parent_maps() {
        let plan = six_parent_map_insert_plan();
        let coin = ShieldedCoinInfo {
            nonce: Nonce(HashOutput([9; 32])),
            type_: ShieldedTokenType(HashOutput(COLOR)),
            value: 5,
        };
        let owner_bytes = [6; 32];
        let group_bytes = [9; 32];
        let owner = AlignedValue::from(Nonce(HashOutput(owner_bytes)));
        let group = AlignedValue::from(Nonce(HashOutput(group_bytes)));
        let parent_keys: Vec<_> = std::iter::once(owner.clone())
            .chain(std::iter::repeat_n(group.clone(), 5))
            .collect();
        let leaf_key = AlignedValue::from(Nonce(HashOutput(NONCE)));
        let recipient = Recipient::User(PublicKey(HashOutput(RECIPIENT)));
        let commitment = coin.commitment(&recipient);
        let mut inputs = map_insert_inputs(NONCE, &coin, false, RECIPIENT, commitment);
        inputs.insert("owner".into(), bytes_json(&owner_bytes));
        inputs.insert("group".into(), bytes_json(&group_bytes));

        let mut context = six_parent_map_context(owner_bytes, group_bytes, false, None);
        context.call_context.com_indices =
            context.call_context.com_indices.insert(commitment, 41);
        let execution = prepare_with_context(
            &plan,
            &inputs,
            context.clone(),
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .unwrap_or_else(|error| panic!("six-parent booked coin Map insertion failed: {error:#}"));

        let mut target_path = parent_keys.clone();
        target_path.push(leaf_key.clone());
        assert_eq!(
            read_state_aligned(&execution.after, 0, &target_path).unwrap(),
            AlignedValue::from(coin.qualify(41))
        );
        for level in 0..parent_keys.len() {
            let mut sibling_path = parent_keys[..level].to_vec();
            sibling_path.push(AlignedValue::from(Nonce(HashOutput([20 + level as u8; 32]))));
            assert_eq!(
                read_state_value(&execution.after, 0, &sibling_path).unwrap(),
                read_state_value(&context, 0, &sibling_path).unwrap(),
                "inserting under a deep path must preserve sibling Maps"
            );
        }
        let mut sibling_coin_path = parent_keys.clone();
        sibling_coin_path.push(AlignedValue::from(Nonce(HashOutput([4; 32]))));
        assert_eq!(
            read_state_value(&execution.after, 0, &sibling_coin_path).unwrap(),
            read_state_value(&context, 0, &sibling_coin_path).unwrap(),
            "deep insertion must preserve sibling coins"
        );
        let counts = impact_field_counts(&plan.operations[0], &plan).unwrap();
        assert_eq!(counts.len(), 51);
        assert_eq!(execution.activity_schedule.len(), execution.program.len());
        assert_eq!(execution.activity_schedule.len(), counts.len());

        let mut missing_parent = six_parent_map_context(owner_bytes, group_bytes, false, Some(3));
        missing_parent.call_context.com_indices =
            missing_parent.call_context.com_indices.insert(commitment, 41);
        assert!(prepare_with_context(
            &plan,
            &inputs,
            missing_parent.clone(),
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .is_err());
        assert!(read_state_value(&missing_parent, 0, &parent_keys[..4]).is_err());

        if let Some(artifact_dir) = std::env::var_os("NOCTIUM_DEEP_BOOKED_COIN_MAP_SIX_DIR") {
            let artifact_dir = std::path::PathBuf::from(artifact_dir);
            let artifact_plan: Plan = serde_json::from_slice(
                &std::fs::read(artifact_dir.join("DeepBookedCoinMapSix.store.impact.json"))
                    .unwrap(),
            )
            .unwrap();
            let circuit_bytes =
                std::fs::read(artifact_dir.join("DeepBookedCoinMapSix.store.zkir")).unwrap();
            let circuit = IrSource::load(circuit_bytes.as_slice()).unwrap();
            let mut context = six_parent_map_context(owner_bytes, group_bytes, false, None);
            context.call_context.com_indices =
                context.call_context.com_indices.insert(commitment, 41);
            let mut artifact_inputs =
                map_insert_inputs(NONCE, &coin, false, RECIPIENT, commitment);
            artifact_inputs.insert("owner".into(), bytes_json(&owner_bytes));
            artifact_inputs.insert("group".into(), bytes_json(&group_bytes));
            artifact_inputs.remove("commitment");
            let execution = prepare_with_context(
                &artifact_plan,
                &artifact_inputs,
                context,
                &ledger::structure::INITIAL_PARAMETERS,
            )
            .unwrap_or_else(|error| {
                panic!("emitted DeepBookedCoinMapSix artifact failed: {error:#}")
            });
            assert_eq!(
                read_state_aligned(&execution.after, 0, &target_path).unwrap(),
                AlignedValue::from(coin.qualify(41))
            );
            assert_eq!(check(&execution, &circuit).unwrap(), execution.activity_schedule);
            assert_eq!(execution.after.effects.claimed_nullifiers.size(), 0);
            assert_eq!(execution.after.effects.claimed_shielded_spends.size(), 0);
            assert_eq!(execution.after.effects.claimed_shielded_receives.size(), 0);
        }
    }

    #[test]
    fn shielded_coin_map_insert_supports_fourteen_parent_maps() {
        let parent_count = 14;
        let plan = deep_parent_map_insert_plan(parent_count);
        let coin = ShieldedCoinInfo {
            nonce: Nonce(HashOutput([9; 32])),
            type_: ShieldedTokenType(HashOutput(COLOR)),
            value: 5,
        };
        let owner_bytes = [6; 32];
        let group_bytes = [9; 32];
        let owner = AlignedValue::from(Nonce(HashOutput(owner_bytes)));
        let group = AlignedValue::from(Nonce(HashOutput(group_bytes)));
        let parent_keys: Vec<_> = std::iter::once(owner.clone())
            .chain(std::iter::repeat_n(group.clone(), parent_count - 1))
            .collect();
        let leaf_key = AlignedValue::from(Nonce(HashOutput(NONCE)));
        let recipient = Recipient::User(PublicKey(HashOutput(RECIPIENT)));
        let commitment = coin.commitment(&recipient);
        let mut inputs = map_insert_inputs(NONCE, &coin, false, RECIPIENT, commitment);
        inputs.insert("owner".into(), bytes_json(&owner_bytes));
        inputs.insert("group".into(), bytes_json(&group_bytes));

        let mut context = deep_parent_map_context(
            owner_bytes,
            group_bytes,
            parent_count,
            false,
            None,
        );
        context.call_context.com_indices =
            context.call_context.com_indices.insert(commitment, 41);
        let execution = prepare_with_context(
            &plan,
            &inputs,
            context.clone(),
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .unwrap_or_else(|error| {
            panic!("fourteen-parent booked coin Map insertion failed: {error:#}")
        });

        let mut target_path = parent_keys.clone();
        target_path.push(leaf_key.clone());
        assert_eq!(
            read_state_aligned(&execution.after, 0, &target_path).unwrap(),
            AlignedValue::from(coin.qualify(41))
        );
        for level in 0..parent_keys.len() {
            let mut sibling_path = parent_keys[..level].to_vec();
            sibling_path.push(AlignedValue::from(Nonce(HashOutput([40 + level as u8; 32]))));
            assert_eq!(
                read_state_value(&execution.after, 0, &sibling_path).unwrap(),
                read_state_value(&context, 0, &sibling_path).unwrap(),
                "inserting under a deep path must preserve sibling Maps"
            );
        }
        let mut sibling_coin_path = parent_keys.clone();
        sibling_coin_path.push(AlignedValue::from(Nonce(HashOutput([4; 32]))));
        assert_eq!(
            read_state_value(&execution.after, 0, &sibling_coin_path).unwrap(),
            read_state_value(&context, 0, &sibling_coin_path).unwrap(),
            "deep insertion must preserve sibling coins"
        );
        let counts = impact_field_counts(&plan.operations[0], &plan).unwrap();
        assert_eq!(counts.len(), 99);
        assert_eq!(execution.activity_schedule.len(), execution.program.len());
        assert_eq!(execution.activity_schedule.len(), counts.len());
        assert_eq!(execution.after.effects.claimed_nullifiers.size(), 0);
        assert_eq!(execution.after.effects.claimed_shielded_spends.size(), 0);
        assert_eq!(execution.after.effects.claimed_shielded_receives.size(), 0);

        let mut missing_parent = deep_parent_map_context(
            owner_bytes,
            group_bytes,
            parent_count,
            false,
            Some(8),
        );
        missing_parent.call_context.com_indices =
            missing_parent.call_context.com_indices.insert(commitment, 41);
        assert!(prepare_with_context(
            &plan,
            &inputs,
            missing_parent.clone(),
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .is_err());
        assert!(read_state_value(&missing_parent, 0, &parent_keys[..9]).is_err());

        let mut no_booking = context.clone();
        no_booking.call_context.com_indices = Default::default();
        let error = prepare_with_context(
            &plan,
            &inputs,
            no_booking,
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .err()
        .expect("a coin without a current booking must not be inserted");
        assert!(error.to_string().contains("absent from the current transaction"));

        if let Some(artifact_dir) = std::env::var_os("NOCTIUM_DEEP_BOOKED_COIN_MAP_FOURTEEN_DIR") {
            let artifact_dir = std::path::PathBuf::from(artifact_dir);
            let artifact_plan: Plan = serde_json::from_slice(
                &std::fs::read(
                    artifact_dir.join("DeepBookedCoinMapBoundary.store.impact.json"),
                )
                .unwrap(),
            )
            .unwrap();
            let circuit_bytes =
                std::fs::read(artifact_dir.join("DeepBookedCoinMapBoundary.store.zkir"))
                    .unwrap();
            let circuit = IrSource::load(circuit_bytes.as_slice()).unwrap();
            let artifact_insert = artifact_plan.operations.last().unwrap();
            let Instruction::InsertShieldedCoinMap { keys, .. } = artifact_insert else {
                panic!("fourteen-parent artifact is not a booked coin Map insert");
            };
            assert_eq!(keys.len(), parent_count);
            let mut artifact_context = deep_parent_map_context(
                owner_bytes,
                group_bytes,
                parent_count,
                false,
                None,
            );
            artifact_context.call_context.com_indices = artifact_context
                .call_context
                .com_indices
                .insert(commitment, 41);
            let mut artifact_inputs = map_insert_inputs(NONCE, &coin, false, RECIPIENT, commitment);
            artifact_inputs.insert("owner".into(), bytes_json(&owner_bytes));
            artifact_inputs.insert("group".into(), bytes_json(&group_bytes));
            artifact_inputs.remove("commitment");
            let artifact_execution = prepare_with_context(
                &artifact_plan,
                &artifact_inputs,
                artifact_context,
                &ledger::structure::INITIAL_PARAMETERS,
            )
            .unwrap_or_else(|error| {
                panic!("emitted fourteen-parent booked coin artifact failed: {error:#}")
            });
            assert_eq!(
                read_state_aligned(&artifact_execution.after, 0, &target_path).unwrap(),
                AlignedValue::from(coin.qualify(41))
            );
            assert_eq!(
                impact_field_counts(artifact_insert, &artifact_plan)
                    .unwrap()
                    .len(),
                99
            );
            assert_eq!(
                check(&artifact_execution, &circuit).unwrap(),
                artifact_execution.activity_schedule
            );
            assert_eq!(artifact_execution.after.effects.claimed_nullifiers.size(), 0);
            assert_eq!(
                artifact_execution.after.effects.claimed_shielded_spends.size(),
                0
            );
            assert_eq!(
                artifact_execution.after.effects.claimed_shielded_receives.size(),
                0
            );
        }
    }

    #[test]
    fn shielded_coin_map_insert_mixed_key_widths_match_native_rebuild() {
        let mut plan = deep_parent_map_insert_plan(6);
        let Instruction::InsertShieldedCoinMap { keys, key, .. } = &mut plan.operations[0] else {
            unreachable!()
        };
        let mut schema = &mut plan.state[0].kind["tree"];
        let mut parents = Vec::new();
        for (index, part) in keys.iter_mut().enumerate() {
            if index % 2 == 0 {
                schema["map"][0] = json!("Bool");
                part.alignment = "field".into();
                parents.push(field_value(Fr::from(1u64)));
            } else {
                parents.push(AlignedValue::from([9u8; 32]));
            }
            schema = &mut schema["map"][1];
        }
        schema["map"][0] = json!("UIntRange<256>");
        let BookedCoinMapKey::Scalar(key) = key else {
            unreachable!()
        };
        *key = Expr::Constant {
            value: "256".into(),
        };
        let ty = ledger_key_type(&schema["map"][0]).unwrap();
        let env = Environment::new();
        assert!(aligned_ledger_key(key, &ty, &env).is_err());
        *key = Expr::Constant {
            value: "255".into(),
        };
        let leaf = aligned_ledger_key(key, &ty, &env).unwrap();
        let coin = ShieldedCoinInfo {
            nonce: Nonce(HashOutput(NONCE)),
            type_: ShieldedTokenType(HashOutput(COLOR)),
            value: 5,
        };
        let commitment = coin.commitment(&Recipient::User(PublicKey(HashOutput(RECIPIENT))));
        let ops = deep_booked_coin_map_insert_ops(0, &parents, &leaf, &coin, commitment).unwrap();
        let widths = ops
            .iter()
            .map(|op| {
                let mut fields = Vec::new();
                op.field_repr(&mut fields);
                fields.len()
            })
            .collect::<Vec<_>>();
        assert_eq!(
            impact_field_counts(&plan.operations[0], &plan).unwrap(),
            widths
        );
    }

    #[test]
    fn shielded_coin_map_insert_record_limit_and_opaque_parent_layout() {
        let record = json!({"id":"BookingKey","fields":[{"name":"group","type":"Native"}]});
        let mut schema = json!({"map":[{"composite":record}, {"composite":coin_schema()}]});
        for _ in 0..14 {
            schema = json!({"map":["OpaqueBytes", schema]});
        }
        let mut plan = deep_parent_map_insert_plan(14);
        plan.state[0].kind["tree"] = schema.clone();
        let Instruction::InsertShieldedCoinMap { keys, key, .. } = &mut plan.operations[0] else {
            unreachable!()
        };
        for part in keys {
            part.alignment = "compress".into();
            part.expression = Expr::Reference {
                name: "owner".into(),
            };
        }
        *key = BookedCoinMapKey::Record {
            alignment: "record".into(),
            schema: record,
            expressions: vec![Expr::Constant { value: "6".into() }],
        };
        validate_tree_schema(&schema, 0, true).unwrap();
        let counts = impact_field_counts(&plan.operations[0], &plan).unwrap();
        assert_eq!(counts[7], 4 + 14 * 3);
        assert_eq!(counts[8], 5);
        let Instruction::InsertShieldedCoinMap { keys, .. } = &plan.operations[0] else {
            unreachable!()
        };
        let owner = Value::OpaqueBytes(vec![0, 255]);
        let expected = aligned_opaque_bytes(&owner).unwrap();
        let env = Environment::from([("owner".into(), owner)]);
        let (_, parents) = native_index(&plan, 0, keys, false, &env).unwrap();
        assert_eq!(parents, vec![expected; 14]);
        let outside = json!({"map":["Native",schema]});
        assert!(validate_tree_schema(&outside, 0, true).is_err());
        let ordinary = json!({"map":["OpaqueBytes",{"scalar":"Native"}]});
        assert!(validate_tree_schema(&ordinary, 0, true).is_err());
    }

    #[test]
    fn shielded_coin_map_insert_rejects_fifteen_parent_maps_for_index_limit() {
        let plan = deep_parent_map_insert_plan(15);
        let error = impact_field_counts(&plan.operations[0], &plan).unwrap_err();
        assert_eq!(
            error.to_string(),
            "shielded coin Map parent path exceeds native indexed path limit"
        );
    }

    fn expected_coin_effects() -> (Nullifier, Commitment) {
        let coin = ShieldedCoinInfo {
            nonce: Nonce(HashOutput(NONCE)),
            type_: ShieldedTokenType(HashOutput(COLOR)),
            value: 5,
        };
        let nullifier = coin.nullifier(&SenderEvidence::Contract(ContractAddress(HashOutput(ADDRESS))));
        let evolved = coin.evolve_from(
            b"midnight:kernel:nonce_evolve",
            coin.value,
            coin.type_,
        );
        let output = evolved.commitment(&Recipient::User(PublicKey(HashOutput(RECIPIENT))));
        assert_eq!(
            nullifier.0,
            HashOutput(hash_from_hex(
                "d119520f9cd70fb3b835e7421773629b1991e38d642ff9b6b69eb9ed1bf86c24"
            ))
        );
        assert_eq!(
            output.0,
            HashOutput(hash_from_hex(
                "800f1c60e2b9e9da8e987cc2d31713904daa9920005e1490aeab9366f24eb149"
            ))
        );
        (nullifier, output)
    }

    fn expected_split_effects() -> (
        Nullifier,
        ShieldedCoinInfo,
        Commitment,
        ShieldedCoinInfo,
        Commitment,
    ) {
        let coin = ShieldedCoinInfo {
            nonce: Nonce(HashOutput(NONCE)),
            type_: ShieldedTokenType(HashOutput(COLOR)),
            value: 5,
        };
        let nullifier = coin.nullifier(&SenderEvidence::Contract(ContractAddress(HashOutput(
            ADDRESS,
        ))));
        let send_coin = coin.evolve_from(b"midnight:kernel:nonce_evolve", 2, coin.type_);
        let send_commitment =
            send_coin.commitment(&Recipient::User(PublicKey(HashOutput(RECIPIENT))));
        let change_coin = coin.evolve_from(b"midnight:kernel:nonce_evolve/2", 3, coin.type_);
        let change_commitment =
            change_coin.commitment(&Recipient::Contract(ContractAddress(HashOutput(ADDRESS))));
        assert_eq!(
            nullifier.0,
            HashOutput(hash_from_hex(
                "d119520f9cd70fb3b835e7421773629b1991e38d642ff9b6b69eb9ed1bf86c24"
            ))
        );
        assert_eq!(
            send_commitment.0,
            HashOutput(hash_from_hex(
                "ed1aadafa7d1883bc63e45853fc4b51f21fb99c6ae68c8de9a256cbc3ac299c7"
            ))
        );
        assert_eq!(
            change_commitment.0,
            HashOutput(hash_from_hex(
                "ac1f3bb1ec93068af7810556a541cd2fbd3eb3e8e1c4336a7e5a72ee403405c2"
            ))
        );
        assert_eq!(
            change_coin.nonce.0,
            HashOutput(hash_from_hex(
                "0283a70d7732a940d63ebf3957495f2549236d165e604aa67a59d7eb746f4b00"
            ))
        );

        let equal_send = coin.evolve_from(b"midnight:kernel:nonce_evolve", 2, coin.type_);
        let equal_change = coin.evolve_from(b"midnight:kernel:nonce_evolve/2", 2, coin.type_);
        assert_ne!(equal_send.nonce, equal_change.nonce);

        (
            nullifier,
            send_coin,
            send_commitment,
            change_coin,
            change_commitment,
        )
    }

    #[test]
    fn shielded_spend_claims_the_compact_coin_and_removes_its_exact_row() {
        let (nullifier, commitment) = expected_coin_effects();
        let plan = spend_plan();
        let inputs = spend_inputs(nullifier.0.0, commitment.0.0);
        let execution = prepare_with_context(
            &plan,
            &inputs,
            context(NONCE, NONCE),
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .unwrap();

        assert!(execution.after.effects.claimed_nullifiers.member(&nullifier));
        assert!(execution
            .after
            .effects
            .claimed_shielded_spends
            .member(&commitment));
        let key = aligned_bytes(&Value::Bytes(NONCE.to_vec())).unwrap();
        assert!(read_state_value(&execution.after, 0, &[key]).is_err());

        // A repeated spend sees no row after the first call's atomic removal.
        assert!(prepare_with_context(
            &plan,
            &inputs,
            execution.after.clone(),
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .is_err());

        if std::env::var_os("NOCTIUM_CHECK_SHIELDED_SPEND_ARTIFACT").is_some() {
            let artifact_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../build/experiments/210/lean-spend");
            let compiled_plan: Plan = serde_json::from_slice(
                &std::fs::read(artifact_dir.join("ShieldedSpend.spend.impact.json")).unwrap(),
            )
            .unwrap();
            let circuit_bytes =
                std::fs::read(artifact_dir.join("ShieldedSpend.spend.zkir")).unwrap();
            let circuit = IrSource::load(circuit_bytes.as_slice()).unwrap();
            let compiled_inputs = BTreeMap::from([
                ("nonce".into(), bytes_json(&NONCE)),
                ("recipient".into(), bytes_json(&RECIPIENT)),
            ]);
            let compiled_execution = prepare_with_context(
                &compiled_plan,
                &compiled_inputs,
                context(NONCE, NONCE),
                &ledger::structure::INITIAL_PARAMETERS,
            )
            .unwrap();
            let checked_schedule = compiled_execution
                .preimage
                .check(&circuit)
                .unwrap_or_else(|error| panic!("compiled preimage check failed: {error:#}"));
            assert_eq!(checked_schedule, compiled_execution.activity_schedule);
            super::check(&compiled_execution, &circuit).unwrap();
        }
    }

    #[test]
    fn shielded_spend_rejects_missing_mismatched_and_unclaimed_coins() {
        let (nullifier, commitment) = expected_coin_effects();
        let plan = spend_plan();
        let inputs = spend_inputs(nullifier.0.0, commitment.0.0);
        let parameters = &ledger::structure::INITIAL_PARAMETERS;

        assert!(prepare_with_context(
            &plan,
            &inputs,
            context([8; 32], [8; 32]),
            parameters,
        )
        .is_err());
        assert!(prepare_with_context(
            &plan,
            &inputs,
            context(NONCE, [9; 32]),
            parameters,
        )
        .is_err());

        let mut wrong_nullifier = inputs.clone();
        wrong_nullifier.insert("sourceNullifier".into(), bytes_json(&[0; 32]));
        assert!(prepare_with_context(
            &plan,
            &wrong_nullifier,
            context(NONCE, NONCE),
            parameters,
        )
        .is_err());

        let mut wrong_commitment = inputs;
        wrong_commitment.insert("sourceCommitment".into(), bytes_json(&[0; 32]));
        assert!(prepare_with_context(
            &plan,
            &wrong_commitment,
            context(NONCE, NONCE),
            parameters,
        )
        .is_err());
    }

    #[test]
    fn shielded_send_matches_compact_split_claims_and_replaces_the_exact_row_with_change() {
        let (nullifier, send_coin, send_commitment, change_coin, change_commitment) =
            expected_split_effects();
        let plan = send_plan();
        let inputs = send_inputs(
            nullifier.0.0,
            send_commitment.0.0,
            2,
            change_coin.nonce.0.0,
            3,
            change_commitment.0.0,
        );
        let execution = prepare_with_context(
            &plan,
            &inputs,
            context_with_send_outputs(
                NONCE,
                NONCE,
                5,
                send_commitment,
                7,
                change_commitment,
                8,
            ),
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .unwrap();

        let nullifier_ops =
            onchain_runtime::program_fragments::kernel_claim_zswap_nullifier!((), (), nullifier);
        let send_ops = onchain_runtime::program_fragments::kernel_claim_zswap_coin_spend!(
            (),
            (),
            send_commitment
        );
        let change_ops = onchain_runtime::program_fragments::kernel_claim_zswap_coin_spend!(
            (),
            (),
            change_commitment
        );
        let mut expected_program: Program = nullifier_ops.into();
        expected_program.extend(send_ops);
        expected_program.extend(change_ops);
        assert!(
            execution
                .program
                .windows(expected_program.len())
                .any(|operations| operations == expected_program)
        );
        assert_eq!(execution.after.effects.claimed_nullifiers.size(), 1);
        assert!(
            execution
                .after
                .effects
                .claimed_nullifiers
                .member(&nullifier)
        );
        assert_eq!(execution.after.effects.claimed_shielded_spends.size(), 2);
        assert!(
            execution
                .after
                .effects
                .claimed_shielded_spends
                .member(&send_commitment)
        );
        assert!(
            execution
                .after
                .effects
                .claimed_shielded_spends
                .member(&change_commitment)
        );
        assert!(
            execution
                .after
                .effects
                .claimed_shielded_receives
                .iter()
                .any(|entry| **entry == change_commitment)
        );

        let spent_key = aligned_bytes(&Value::Bytes(NONCE.to_vec())).unwrap();
        assert!(read_state_value(&execution.after, 0, &[spent_key]).is_err());
        let change_key = AlignedValue::from(change_coin.nonce);
        let StateValue::Array(slots) = execution.after.state.get_ref() else {
            panic!("expected native state array")
        };
        let StateValue::Map(coins) = slots.get(0).unwrap() else {
            panic!("expected shielded coin Map")
        };
        assert_eq!(
            coins.get(&change_key).as_deref(),
            Some(&StateValue::Cell(Sp::new(AlignedValue::from(
                change_coin.qualify(8)
            ))))
        );
        assert_eq!(send_coin.value, 2);
        assert_eq!(change_coin.value, 3);

        if std::env::var_os("NOCTIUM_CHECK_SHIELDED_SEND_ARTIFACT").is_some() {
            let artifact_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../build/experiments/214/lean-partial-spend-shared-address");
            let compiled_plan: Plan = serde_json::from_slice(
                &std::fs::read(artifact_dir.join("ShieldedMapPartialSpend.spend.impact.json"))
                    .unwrap(),
            )
            .unwrap();
            let circuit_bytes =
                std::fs::read(artifact_dir.join("ShieldedMapPartialSpend.spend.zkir")).unwrap();
            let circuit = IrSource::load(circuit_bytes.as_slice()).unwrap();
            let compiled_inputs = BTreeMap::from([
                ("nonce".into(), bytes_json(&NONCE)),
                ("sendAmount".into(), json!("2")),
                ("recipient".into(), bytes_json(&RECIPIENT)),
            ]);
            let mut schema = coin_schema();
            schema["id"] = json!("ShieldedMapPartialSpend.Coin");
            let compiled_execution = prepare_with_context(
                &compiled_plan,
                &compiled_inputs,
                context_with_schema_send_outputs(
                    &schema,
                    NONCE,
                    NONCE,
                    5,
                    send_commitment,
                    7,
                    change_commitment,
                    8,
                ),
                &ledger::structure::INITIAL_PARAMETERS,
            )
            .unwrap();
            let checked_schedule = compiled_execution
                .preimage
                .check(&circuit)
                .unwrap_or_else(|error| panic!("compiled send preimage check failed: {error:#}"));
            assert_eq!(checked_schedule, compiled_execution.activity_schedule);
            super::check(&compiled_execution, &circuit).unwrap();
        }

        assert!(
            prepare_with_context(
                &plan,
                &inputs,
                execution.after,
                &ledger::structure::INITIAL_PARAMETERS,
            )
            .is_err()
        );
    }

    #[test]
    fn shielded_send_to_foreign_contract_matches_pinned_claims() {
        let coin = ShieldedCoinInfo {
            nonce: Nonce(HashOutput(NONCE)),
            type_: ShieldedTokenType(HashOutput(COLOR)),
            value: 5,
        };
        let nullifier = coin.nullifier(&SenderEvidence::Contract(ContractAddress(HashOutput(ADDRESS))));
        let sent = coin.evolve_from(b"midnight:kernel:nonce_evolve", 2, coin.type_);
        let sent_commitment = sent.commitment(&Recipient::Contract(ContractAddress(HashOutput(RELAY_TARGET))));
        let change = coin.evolve_from(b"midnight:kernel:nonce_evolve/2", 3, coin.type_);
        let change_commitment = change.commitment(&Recipient::Contract(ContractAddress(HashOutput(ADDRESS))));
        let mut plan = send_plan();
        let Instruction::SendShieldedFromMap { recipient_is_contract, .. } = &mut plan.operations[4] else {
            unreachable!()
        };
        *recipient_is_contract = true;
        let mut inputs = send_inputs(nullifier.0.0, sent_commitment.0.0, 2,
            change.nonce.0.0, 3, change_commitment.0.0);
        inputs.insert("recipient".into(), bytes_json(&RELAY_TARGET));
        let context = || context_with_send_outputs(NONCE, NONCE, 5,
            sent_commitment, 7, change_commitment, 8);
        let parameters = &ledger::structure::INITIAL_PARAMETERS;
        let execution = prepare_with_context(&plan, &inputs, context(), parameters).unwrap();
        let effects = &execution.after.effects;
        assert!(effects.claimed_nullifiers.member(&nullifier));
        assert!(effects.claimed_shielded_spends.member(&sent_commitment));
        assert!(effects.claimed_shielded_spends.member(&change_commitment));
        assert_eq!(effects.claimed_shielded_receives.size(), 1);
        assert!(effects.claimed_shielded_receives.iter().any(|claim| **claim == change_commitment));
        assert!(!effects.claimed_shielded_receives.iter().any(|claim| **claim == sent_commitment));
        let spent_key = aligned_bytes(&Value::Bytes(NONCE.to_vec())).unwrap();
        assert!(read_state_value(&execution.after, 0, &[spent_key]).is_err());
        let change_key = AlignedValue::from(change.nonce);
        let StateValue::Array(slots) = execution.after.state.get_ref() else { panic!("expected state array") };
        let StateValue::Map(coins) = slots.get(0).unwrap() else { panic!("expected coin Map") };
        assert_eq!(coins.get(&change_key).as_deref(),
            Some(&StateValue::Cell(Sp::new(AlignedValue::from(change.qualify(8))))));
        let oracle: Json = serde_json::from_slice(&std::fs::read(
            std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../tests/fixtures/shielded-send-result/compact-0.36.1.json"),
        ).unwrap()).unwrap();
        let expected = oracle["cases"].as_array().unwrap().iter().find(|case|
            case["recipient"] == "other" && case["amount"] == "2").unwrap();
        let mut spends = vec![hex::encode(sent_commitment.0.0), hex::encode(change_commitment.0.0)];
        spends.sort();
        assert_eq!(expected["claimedNullifiers"], json!([hex::encode(nullifier.0.0)]));
        assert_eq!(expected["claimedShieldedSpends"], json!(spends));
        assert_eq!(expected["claimedShieldedReceives"], json!([hex::encode(change_commitment.0.0)]));
        for (name, value) in [
            ("sendAmount", json!("6")),
            ("recipient", bytes_json(&[5; 32])),
            ("recipient", bytes_json(&ADDRESS)),
            ("sourceCommitment", bytes_json(&[9; 32])),
        ] {
            let mut wrong = inputs.clone();
            wrong.insert(name.into(), value);
            assert!(prepare_with_context(&plan, &wrong, context(), parameters).is_err());
        }
    }

    #[test]
    #[ignore = "requires fresh ShieldedMapForeignSend artifacts and official k15 parameters"]
    fn foreign_send_source_relation_verifies_bound_recipient_and_output() {
        let directory = std::path::PathBuf::from(std::env::var("NOCTIUM_FOREIGN_SEND_ARTIFACT").unwrap());
        let stem = "ShieldedMapForeignSend.send";
        let plan: Plan = serde_json::from_slice(
            &std::fs::read(directory.join(format!("{stem}.impact.json"))).unwrap(),
        ).unwrap();
        let relation = IrSource::load(
            std::fs::read(directory.join(format!("{stem}.zkir"))).unwrap().as_slice(),
        ).unwrap();
        assert_eq!(plan.target.as_deref(), Some(profile::NAME));
        assert_eq!(plan.circuit.inputs.len(), 34);
        assert_eq!(plan.circuit.outputs.len(), 1);
        assert_eq!(plan.circuit.outputs[0].name, "foreignRecipient");
        assert!(plan.operations.iter().any(|operation| matches!(
            operation,
            Instruction::SendShieldedFromMap { recipient_is_contract: true, .. }
        )));
        let coin = ShieldedCoinInfo {
            nonce: Nonce(HashOutput(NONCE)),
            type_: ShieldedTokenType(HashOutput(COLOR)),
            value: 5,
        };
        let nullifier = coin.nullifier(&SenderEvidence::Contract(ContractAddress(HashOutput(ADDRESS))));
        let sent = coin.evolve_from(b"midnight:kernel:nonce_evolve", 2, coin.type_);
        let change = coin.evolve_from(b"midnight:kernel:nonce_evolve/2", 3, coin.type_);
        let output = |recipient: [u8; 32]| sent.commitment(
            &Recipient::Contract(ContractAddress(HashOutput(recipient))));
        let change_commitment = change.commitment(
            &Recipient::Contract(ContractAddress(HashOutput(ADDRESS))));
        let mut schema = coin_schema();
        schema["id"] = json!("ShieldedMapForeignSend.Coin");
        let inputs = |recipient: u8, amount: u128| {
            let mut values = BTreeMap::from([
                ("nonce".into(), bytes_json(&NONCE)),
                ("sendAmount".into(), json!(amount.to_string())),
            ]);
            for index in 0..32 {
                values.insert(format!("target.bytes.{index}"), json!(recipient.to_string()));
            }
            values
        };
        let context = |recipient: [u8; 32], output_index: u64| {
            context_with_schema_send_outputs(&schema, NONCE, NONCE, 5,
                output(recipient), output_index, change_commitment, 8)
        };
        let parameters = &ledger::structure::INITIAL_PARAMETERS;
        let execution = prepare_with_context(&plan, &inputs(4, 2), context(RELAY_TARGET, 7), parameters).unwrap();
        assert!(execution.after.effects.claimed_nullifiers.member(&nullifier));
        assert!(execution.after.effects.claimed_shielded_spends.member(&output(RELAY_TARGET)));
        assert!(execution.after.effects.claimed_shielded_spends.member(&change_commitment));
        assert_eq!(execution.after.effects.claimed_shielded_receives.size(), 1);
        assert!(execution.after.effects.claimed_shielded_receives.iter().any(|claim| **claim == change_commitment));
        assert!(!execution.after.effects.claimed_shielded_receives.iter().any(|claim| **claim == output(RELAY_TARGET)));
        let spent_key = aligned_bytes(&Value::Bytes(NONCE.to_vec())).unwrap();
        assert!(read_state_value(&execution.after, 0, &[spent_key]).is_err());
        let change_key = AlignedValue::from(change.nonce);
        let StateValue::Array(slots) = execution.after.state.get_ref() else { panic!("expected state array") };
        let StateValue::Map(coins) = slots.get(0).unwrap() else { panic!("expected coin Map") };
        assert_eq!(coins.get(&change_key).as_deref(),
            Some(&StateValue::Cell(Sp::new(AlignedValue::from(change.qualify(8))))));
        assert_eq!(super::check(&execution, &relation).unwrap(), execution.activity_schedule);
        let overspend = prepare_with_context(&plan, &inputs(4, 6), context(RELAY_TARGET, 7), parameters);
        assert!(overspend.err().unwrap().to_string().contains(
            "shielded send amount must leave positive contract change"));

        let srs = std::fs::read(std::env::var("NOCTIUM_FOREIGN_SEND_K15_SRS").unwrap()).unwrap();
        let trusted = TrustedParameters::from_bytes(&srs, 15,
            "724c7c3d779148bb113c7ee9c034b2f27db16e6bdf315fde90105a9bad00b1de").unwrap();
        assert!(relation.k() <= 15);
        let verifier_parameters = ParamsVerifier::read(srs.as_slice()).unwrap();
        let (prover_key, verifier_key) = block_on(relation.keygen(&trusted)).unwrap();
        let (proof, statement, activity) = block_on(relation.prove(
            OsRng, &trusted, prover_key, &execution.preimage,
        )).unwrap();
        assert_eq!(activity, execution.activity_schedule);
        verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied()).unwrap();
        let (binding, _) = execution.preimage.communications_commitment.as_ref().unwrap();
        assert_eq!(statement.get(1), Some(binding));

        let changed_recipient = prepare_with_context(&plan, &inputs(5, 2), context([5; 32], 7), parameters).unwrap();
        let (recipient_binding, _) = changed_recipient.preimage.communications_commitment.as_ref().unwrap();
        assert_ne!(binding, recipient_binding);
        let mut altered = statement.clone();
        altered[1] = *recipient_binding;
        assert!(verifier_key.verify(&verifier_parameters, &proof, altered.iter().copied()).is_err());

        let sent_three = coin.evolve_from(b"midnight:kernel:nonce_evolve", 3, coin.type_);
        let change_two = coin.evolve_from(b"midnight:kernel:nonce_evolve/2", 2, coin.type_);
        let changed_output_context = context_with_schema_send_outputs(&schema, NONCE, NONCE, 5,
            sent_three.commitment(&Recipient::Contract(ContractAddress(HashOutput(RELAY_TARGET)))), 7,
            change_two.commitment(&Recipient::Contract(ContractAddress(HashOutput(ADDRESS)))), 8);
        let changed_output = prepare_with_context(&plan, &inputs(4, 3), changed_output_context, parameters).unwrap();
        let (output_binding, _) = changed_output.preimage.communications_commitment.as_ref().unwrap();
        assert_ne!(binding, output_binding);
        altered[1] = *output_binding;
        assert!(verifier_key.verify(&verifier_parameters, &proof, altered.iter().copied()).is_err());
    }

    #[test]
    fn shielded_send_rejects_changed_claims_amounts_and_receive_booking() {
        let (nullifier, _, send_commitment, change_coin, change_commitment) =
            expected_split_effects();
        let plan = send_plan();
        let inputs = send_inputs(
            nullifier.0.0,
            send_commitment.0.0,
            2,
            change_coin.nonce.0.0,
            3,
            change_commitment.0.0,
        );
        let parameters = &ledger::structure::INITIAL_PARAMETERS;

        for name in ["sourceNullifier", "sourceCommitment", "changeCommitment"] {
            let mut wrong = inputs.clone();
            wrong.insert(name.into(), bytes_json(&[0; 32]));
            assert!(
                prepare_with_context(
                    &plan,
                    &wrong,
                    context_with_send_outputs(
                        NONCE,
                        NONCE,
                        5,
                        send_commitment,
                        7,
                        change_commitment,
                        8,
                    ),
                    parameters,
                )
                .is_err()
            );
        }

        for amount in [0, 5, 6] {
            let mut wrong = inputs.clone();
            wrong.insert("sendAmount".into(), json!(amount.to_string()));
            assert!(
                prepare_with_context(
                    &plan,
                    &wrong,
                    context_with_send_outputs(
                        NONCE,
                        NONCE,
                        5,
                        send_commitment,
                        7,
                        change_commitment,
                        8,
                    ),
                    parameters,
                )
                .is_err()
            );
        }

        let mut wrong_nonce = inputs.clone();
        wrong_nonce.insert("changeNonce".into(), bytes_json(&[9; 32]));
        assert!(
            prepare_with_context(
                &plan,
                &wrong_nonce,
                context_with_send_outputs(
                    NONCE,
                    NONCE,
                    5,
                    send_commitment,
                    7,
                    change_commitment,
                    8,
                ),
                parameters,
            )
            .is_err()
        );
        assert!(prepare_with_context(&plan, &inputs, context(NONCE, NONCE), parameters,).is_err());
    }

    #[test]
    fn shielded_immediate_relay_matches_compact_claims_and_requires_booked_coins() {
        let (input_commitment, nullifier, output_commitment) = expected_relay_effects();
        let plan = relay_plan();
        let inputs = relay_inputs(
            input_commitment.0.0,
            nullifier.0.0,
            output_commitment.0.0,
        );
        let execution = prepare_with_context(
            &plan,
            &inputs,
            context_with_relay_bookings(input_commitment, 7, output_commitment, 9),
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .unwrap();

        let receive_ops = onchain_runtime::program_fragments::kernel_claim_zswap_coin_receive!(
            (),
            (),
            input_commitment
        );
        let nullifier_ops = onchain_runtime::program_fragments::kernel_claim_zswap_nullifier!(
            (),
            (),
            nullifier
        );
        let spend_ops = onchain_runtime::program_fragments::kernel_claim_zswap_coin_spend!(
            (),
            (),
            output_commitment
        );
        let mut expected_program: Program = receive_ops.into();
        expected_program.extend(nullifier_ops);
        expected_program.extend(spend_ops);
        assert!(execution
            .program
            .windows(expected_program.len())
            .any(|operations| operations == expected_program));
        assert_eq!(execution.after.effects.claimed_nullifiers.size(), 1);
        assert!(execution
            .after
            .effects
            .claimed_nullifiers
            .member(&nullifier));
        assert_eq!(execution.after.effects.claimed_shielded_receives.size(), 1);
        assert!(execution
            .after
            .effects
            .claimed_shielded_receives
            .iter()
            .any(|entry| **entry == input_commitment));
        assert_eq!(execution.after.effects.claimed_shielded_spends.size(), 1);
        assert!(execution
            .after
            .effects
            .claimed_shielded_spends
            .member(&output_commitment));

        let parameters = &ledger::structure::INITIAL_PARAMETERS;
        for (name, wrong) in [
            ("inputCommitment", [0; 32]),
            ("nullifier", [0; 32]),
            ("outputCommitment", [0; 32]),
        ] {
            let mut changed = inputs.clone();
            changed.insert(name.into(), bytes_json(&wrong));
            assert!(prepare_with_context(
                &plan,
                &changed,
                context_with_relay_bookings(input_commitment, 7, output_commitment, 9),
                parameters,
            )
            .is_err());
        }

        assert!(prepare_with_context(
            &plan,
            &inputs,
            context_with_relay_bookings(input_commitment, 7, Commitment(HashOutput([8; 32])), 9),
            parameters,
        )
        .is_err());
        assert!(prepare_with_context(
            &plan,
            &inputs,
            context_with_relay_bookings(Commitment(HashOutput([8; 32])), 7, output_commitment, 9),
            parameters,
        )
        .is_err());

        let mut wrong_call_target = plan.clone();
        let Instruction::ClaimContractCall { address, .. } = &mut wrong_call_target.operations[2]
        else {
            unreachable!("relay plan ends with its child call")
        };
        *address = serde_json::from_value(reference("entryPoint")).unwrap();
        assert!(prepare_with_context(
            &wrong_call_target,
            &inputs,
            context_with_relay_bookings(input_commitment, 7, output_commitment, 9),
            parameters,
        )
        .is_err());
    }

    #[test]
    #[ignore = "requires emitted immediate change and relay artifacts and the pinned k15 SRS"]
    fn immediate_send_native_statements_bind_change_and_public_recipient() {
        let change_directory = std::path::PathBuf::from(
            std::env::var("NOCTIUM_IMMEDIATE_CHANGE_ARTIFACT").unwrap(),
        );
        let change_plan: Plan = serde_json::from_slice(
            &std::fs::read(change_directory.join(
                "ShieldedImmediateChange.splitImmediateShielded.impact.json",
            ))
            .unwrap(),
        )
        .unwrap();
        assert!(change_plan.circuit.outputs.is_empty());
        let change_circuit = IrSource::load(
            &std::fs::read(change_directory.join(
                "ShieldedImmediateChange.splitImmediateShielded.zkir",
            ))
            .unwrap()[..],
        )
        .unwrap();
        let coin = ShieldedCoinInfo {
            nonce: Nonce(HashOutput(NONCE)),
            type_: ShieldedTokenType(HashOutput(COLOR)),
            value: 5,
        };
        let input_commitment = coin.commitment(&Recipient::Contract(
            ContractAddress(HashOutput(ADDRESS)),
        ));
        let (nullifier, sent, sent_commitment, change, change_commitment) =
            expected_split_effects();
        assert_eq!(
            hex::encode(sent.nonce.0.0),
            "92411b27a7fe195f0f94f46bab957487031cb2702b4e6015adebe924fe246500"
        );
        assert_eq!(
            hex::encode(change.nonce.0.0),
            "0283a70d7732a940d63ebf3957495f2549236d165e604aa67a59d7eb746f4b00"
        );
        let change_inputs = BTreeMap::from([
            ("domain".into(), bytes_json(&[0x40; 32])),
            ("nonce".into(), bytes_json(&NONCE)),
            ("color".into(), bytes_json(&COLOR)),
            ("sendAmount".into(), json!("2")),
            ("recipient".into(), bytes_json(&RECIPIENT)),
        ]);
        let mut change_context = QueryContext::new(
            ChargedState::new(StateValue::Array(
                vec![StateValue::Map(HashMap::default())].into(),
            )),
            ContractAddress(HashOutput(ADDRESS)),
        );
        change_context.call_context.com_indices = change_context
            .call_context
            .com_indices
            .insert(input_commitment.clone(), 0)
            .insert(sent_commitment.clone(), 1)
            .insert(change_commitment.clone(), 2);
        let parameters = &ledger::structure::INITIAL_PARAMETERS;
        let change_execution = prepare_with_context(
            &change_plan,
            &change_inputs,
            change_context.clone(),
            parameters,
        )
        .unwrap();
        let change_effects = &change_execution.after.effects;
        assert!(change_effects.claimed_nullifiers.member(&nullifier));
        assert!(change_effects.claimed_shielded_spends.member(&sent_commitment));
        assert!(change_effects.claimed_shielded_spends.member(&change_commitment));
        assert!(change_effects.claimed_shielded_receives.iter().any(|claim| **claim == input_commitment));
        assert!(change_effects.claimed_shielded_receives.iter().any(|claim| **claim == change_commitment));
        assert_eq!(sent.value, 2);
        assert_eq!(change.value, 3);
        super::check(&change_execution, &change_circuit).unwrap();

        let mut wrong_change_context = change_context;
        wrong_change_context.call_context.com_indices = Default::default();
        wrong_change_context.call_context.com_indices = wrong_change_context
            .call_context
            .com_indices
            .insert(input_commitment.clone(), 0)
            .insert(sent_commitment.clone(), 1)
            .insert(Commitment(HashOutput([0x55; 32])), 2);
        assert!(prepare_with_context(
            &change_plan,
            &change_inputs,
            wrong_change_context,
            parameters,
        )
        .is_err());

        let relay_directory = std::path::PathBuf::from(
            std::env::var("NOCTIUM_IMMEDIATE_RELAY_ARTIFACT").unwrap(),
        );
        let relay_plan: Plan = serde_json::from_slice(
            &std::fs::read(relay_directory.join("ShieldedImmediateRelay.forward.impact.json"))
                .unwrap(),
        )
        .unwrap();
        assert!(relay_plan.circuit.outputs.is_empty());
        let relay_circuit = IrSource::load(
            &std::fs::read(relay_directory.join("ShieldedImmediateRelay.forward.zkir"))
                .unwrap()[..],
        )
        .unwrap();
        let (relay_input, relay_nullifier, relay_output) = expected_relay_effects();
        let relay_inputs = BTreeMap::from([
            ("domain".into(), bytes_json(&[0x40; 32])),
            ("recipient".into(), bytes_json(&RELAY_TARGET)),
            ("nonce".into(), bytes_json(&NONCE)),
            ("color".into(), bytes_json(&COLOR)),
            ("opening".into(), json!("17")),
        ]);
        let mut relay_context = QueryContext::new(
            ChargedState::new(StateValue::Array(Vec::new().into())),
            ContractAddress(HashOutput(ADDRESS)),
        );
        relay_context.call_context.com_indices = relay_context
            .call_context
            .com_indices
            .insert(relay_input.clone(), 0)
            .insert(relay_output.clone(), 1);
        let relay_execution = prepare_with_context(
            &relay_plan,
            &relay_inputs,
            relay_context.clone(),
            parameters,
        )
        .unwrap();
        assert!(relay_execution.after.effects.claimed_nullifiers.member(&relay_nullifier));
        assert!(relay_execution.after.effects.claimed_shielded_spends.member(&relay_output));
        assert!(relay_execution.after.effects.claimed_shielded_receives.iter().any(|claim| **claim == relay_input));
        super::check(&relay_execution, &relay_circuit).unwrap();
        let mut wrong_recipient = relay_inputs.clone();
        wrong_recipient.insert("recipient".into(), bytes_json(&[0x05; 32]));
        assert!(prepare_with_context(&relay_plan, &wrong_recipient, relay_context, parameters).is_err());

        let srs = std::fs::read(std::env::var("NOCTIUM_IMMEDIATE_SEND_K15_SRS").unwrap()).unwrap();
        let trusted = TrustedParameters::from_bytes(
            &srs,
            15,
            "724c7c3d779148bb113c7ee9c034b2f27db16e6bdf315fde90105a9bad00b1de",
        )
        .unwrap();
        assert!(change_circuit.k() <= 15);
        let verifier_parameters = ParamsVerifier::read(srs.as_slice()).unwrap();
        let (prover_key, verifier_key) = block_on(change_circuit.keygen(&trusted)).unwrap();
        let (proof, statement, activity) = block_on(change_circuit.prove(
            OsRng,
            &trusted,
            prover_key,
            &change_execution.preimage,
        ))
        .unwrap();
        assert_eq!(activity, change_execution.activity_schedule);
        verifier_key
            .verify(&verifier_parameters, &proof, statement.iter().copied())
            .unwrap();
        let (binding, _) = change_execution.preimage.communications_commitment.as_ref().unwrap();
        assert_eq!(statement.get(1), Some(binding));
        let mut altered = statement;
        altered[1] = *binding + Fr::from(1u64);
        assert!(verifier_key
            .verify(&verifier_parameters, &proof, altered.into_iter())
            .is_err());

        assert!(relay_circuit.k() <= 15);
        let (relay_prover_key, relay_verifier_key) = block_on(relay_circuit.keygen(&trusted)).unwrap();
        let (relay_proof, relay_statement, relay_activity) = block_on(relay_circuit.prove(
            OsRng,
            &trusted,
            relay_prover_key,
            &relay_execution.preimage,
        ))
        .unwrap();
        assert_eq!(relay_activity, relay_execution.activity_schedule);
        relay_verifier_key
            .verify(&verifier_parameters, &relay_proof, relay_statement.iter().copied())
            .unwrap();
        let (relay_binding, _) = relay_execution.preimage.communications_commitment.as_ref().unwrap();
        assert_eq!(relay_statement.get(1), Some(relay_binding));
        let mut altered_relay = relay_statement;
        altered_relay[1] = *relay_binding + Fr::from(1u64);
        assert!(relay_verifier_key
            .verify(&verifier_parameters, &relay_proof, altered_relay.into_iter())
            .is_err());
    }

    #[test]
    fn shielded_send_layout_allows_the_compiled_change_membership_reads() {
        let mut plan = send_plan();
        let read_only = [
            json!({"op":"indexPath", "slot":0, "pushPath":false, "keys":[]}),
            json!({
                "op":"push", "storage":false, "alignment":"bytes32",
                "expression":reference("changeNonce")
            }),
            json!({"op":"member"}),
            json!({
                "op":"popeq", "alignment":"bit", "expression":reference("changeMember")
            }),
        ]
        .into_iter()
        .map(serde_json::from_value::<Instruction>)
        .collect::<std::result::Result<Vec<Instruction>, _>>()
        .unwrap();
        plan.operations.splice(6..7, read_only);
        let Instruction::SendShieldedFromMap {
            nonce,
            color,
            input_amount,
            change_commitment,
            ..
        } = &plan.operations[4]
        else {
            unreachable!("send plan has a shielded send operation")
        };

        let (_, _, receive_index) = validate_shielded_send_layout(
            &plan,
            4,
            nonce,
            color,
            input_amount,
            change_commitment,
        )
        .unwrap();
        assert_eq!(receive_index, 10);
    }
}

#[cfg(test)]
mod shielded_merge_tests {
    use super::*;
    use crate::proof::TrustedParameters;
    use coin_structure::coin::{Commitment, Nullifier};
    use futures::executor::block_on;
    use rand::rngs::OsRng;
    use serde_json::json;
    use transient_crypto::{
        curve::Fr,
        proofs::{ParamsVerifier, Zkir},
    };
    use crate::zkir::IrSource;

    const NONCE_A: [u8; 32] = [2; 32];
    const NONCE_B: [u8; 32] = [7; 32];
    const COLOR: [u8; 32] = [1; 32];
    const OTHER_COLOR: [u8; 32] = [9; 32];
    const ADDRESS: [u8; 32] = [0; 32];

    fn bytes_json(value: &[u8; 32]) -> Json {
        json!({"kind":"bytes", "values":value.iter().copied().map(u64::from).collect::<Vec<_>>()})
    }

    fn reference(name: &str) -> Json {
        json!({"tag":"reference", "name":name})
    }

    fn coin_schema() -> Json {
        json!({
            "id":"ShieldedCoinMerge.Coin",
            "fields":[
                {"name":"nonce", "type":"Bytes<32>"},
                {"name":"color", "type":"Bytes<32>"},
                {"name":"value", "type":"UIntRange<340282366920938463463374607431768211456>"},
                {"name":"mtIndex", "type":"UIntRange<18446744073709551616>"}
            ]
        })
    }

    fn merge_plan_json() -> Json {
        let schema = coin_schema();
        let components = |prefix: &str| json!([
            {"name":format!("{prefix}_nonce"), "type":"Bytes<32>"},
            {"name":format!("{prefix}_color"), "type":"Bytes<32>"},
            {"name":format!("{prefix}_value"), "type":"UIntRange<340282366920938463463374607431768211456>"},
            {"name":format!("{prefix}_mtIndex"), "type":"UIntRange<18446744073709551616>"}
        ]);
        json!({
            "schemaVersion":1,
            "entrypoint":"merge",
            "circuit":{"inputs":[
                {"name":"nonceA", "type":"Bytes<32>", "visibility":"private"},
                {"name":"nonceB", "type":"Bytes<32>", "visibility":"private"},
                {"name":"outputNonce", "type":"Bytes<32>", "visibility":"private"},
                {"name":"outputColor", "type":"Bytes<32>", "visibility":"private"},
                {"name":"outputAmount", "type":"UIntRange<340282366920938463463374607431768211456>", "visibility":"private"},
                {"name":"nullifierA", "type":"Bytes<32>", "visibility":"private"},
                {"name":"nullifierB", "type":"Bytes<32>", "visibility":"private"},
                {"name":"outputCommitment", "type":"Bytes<32>", "visibility":"private"}
            ], "outputs":[]},
            "state":[{"name":"pot", "kind":{"tree":{"map":["Bytes<32>", {"composite":schema}]}}}],
            "operations":[
                {"op":"dup"},
                {"op":"indexPath", "slot":0, "pushPath":false, "keys":[{"alignment":"bytes32", "expression":reference("nonceA")}]},
                {"op":"popeqFields", "schema":schema, "expressions":[reference("coinA_nonce"), reference("coinA_color"), reference("coinA_value"), reference("coinA_mtIndex")]},
                {"op":"dup"},
                {"op":"indexPath", "slot":0, "pushPath":false, "keys":[{"alignment":"bytes32", "expression":reference("nonceB")}]},
                {"op":"popeqFields", "schema":schema, "expressions":[reference("coinB_nonce"), reference("coinB_color"), reference("coinB_value"), reference("coinB_mtIndex")]},
                {"op":"readContractAddress", "destination":"selfAddress"},
                {"op":"mergeShieldedFromMap",
                    "nonceA":reference("coinA_nonce"), "colorA":reference("coinA_color"), "amountA":reference("coinA_value"),
                    "nonceB":reference("coinB_nonce"), "colorB":reference("coinB_color"), "amountB":reference("coinB_value"),
                    "outputNonce":reference("outputNonce"), "outputColor":reference("outputColor"), "outputAmount":reference("outputAmount"),
                    "nullifierA":reference("nullifierA"), "nullifierB":reference("nullifierB"), "outputCommitment":reference("outputCommitment")},
                {"op":"mapRemove", "slot":0, "keys":[{"alignment":"bytes32", "expression":reference("nonceA")}]},
                {"op":"mapRemove", "slot":0, "keys":[{"alignment":"bytes32", "expression":reference("nonceB")}]},
                {"op":"receiveShieldedToMap", "slot":0, "nonce":reference("outputNonce"), "color":reference("outputColor"), "amount":reference("outputAmount"), "commitment":reference("outputCommitment")}
            ],
            "reads":[
                {"name":"coinA", "type":"Composite", "schema":schema, "components":components("coinA")},
                {"name":"coinB", "type":"Composite", "schema":schema, "components":components("coinB")},
                {"name":"selfAddress", "type":"Bytes<32>", "projections":byte_projection_bindings("selfAddress", 32).unwrap().into_iter().map(|(name, ty)| json!({"name":name, "type":ty})).collect::<Vec<_>>()}
            ]
        })
    }

    fn merge_plan() -> Plan {
        let mut plan: Plan = serde_json::from_value(merge_plan_json()).unwrap();
        plan.target = Some(profile::NAME.into());
        plan.target_profile = Some(profile::target_json());
        plan
    }

    fn merge_coins(
        nonce_a: [u8; 32],
        color_a: [u8; 32],
        amount_a: u128,
        nonce_b: [u8; 32],
        color_b: [u8; 32],
        amount_b: u128,
    ) -> (ShieldedCoinInfo, ShieldedCoinInfo, ShieldedCoinInfo, Nullifier, Nullifier, Commitment) {
        let coin_a = ShieldedCoinInfo {
            nonce: Nonce(HashOutput(nonce_a)),
            type_: ShieldedTokenType(HashOutput(color_a)),
            value: amount_a,
        };
        let coin_b = ShieldedCoinInfo {
            nonce: Nonce(HashOutput(nonce_b)),
            type_: ShieldedTokenType(HashOutput(color_b)),
            value: amount_b,
        };
        let amount = amount_a.checked_add(amount_b).unwrap();
        let output = coin_a.evolve_from(b"midnight:kernel:nonce_evolve", amount, coin_a.type_);
        let address = ContractAddress(HashOutput(ADDRESS));
        let nullifier_a = coin_a.nullifier(&SenderEvidence::Contract(address));
        let nullifier_b = coin_b.nullifier(&SenderEvidence::Contract(address));
        let commitment = output.commitment(&Recipient::Contract(address));
        (coin_a, coin_b, output, nullifier_a, nullifier_b, commitment)
    }

    fn merge_inputs(
        output: &ShieldedCoinInfo,
        nullifier_a: Nullifier,
        nullifier_b: Nullifier,
        commitment: Commitment,
    ) -> BTreeMap<String, Json> {
        BTreeMap::from([
            ("nonceA".into(), bytes_json(&NONCE_A)),
            ("nonceB".into(), bytes_json(&NONCE_B)),
            ("outputNonce".into(), bytes_json(&output.nonce.0.0)),
            ("outputColor".into(), bytes_json(&output.type_.0.0)),
            ("outputAmount".into(), json!(output.value.to_string())),
            ("nullifierA".into(), bytes_json(&nullifier_a.0.0)),
            ("nullifierB".into(), bytes_json(&nullifier_b.0.0)),
            ("outputCommitment".into(), bytes_json(&commitment.0.0)),
        ])
    }

    fn merge_context(
        schema: &Json,
        coin_a: &ShieldedCoinInfo,
        coin_b: Option<&ShieldedCoinInfo>,
        commitment: Commitment,
        output_index: u64,
    ) -> QueryContext<Db> {
        let checked = checked_record_schema(schema).unwrap();
        let record = |coin: &ShieldedCoinInfo, index: u64| {
            aligned_record_value(
                &checked,
                &[
                    Value::Bytes(coin.nonce.0.0.to_vec()),
                    Value::Bytes(coin.type_.0.0.to_vec()),
                    Value::UInt {
                        number: coin.value.into(),
                        maximum: u128::MAX.into(),
                    },
                    Value::UInt {
                        number: index.into(),
                        maximum: u64::MAX.into(),
                    },
                ],
            )
            .unwrap()
        };
        let mut coins = HashMap::default().insert(
            AlignedValue::from(coin_a.nonce),
            StateValue::Cell(Sp::new(record(coin_a, 7))),
        );
        if let Some(coin_b) = coin_b {
            coins = coins.insert(
                AlignedValue::from(coin_b.nonce),
                StateValue::Cell(Sp::new(record(coin_b, 8))),
            );
        }
        let state = ChargedState::new(StateValue::Array(vec![StateValue::Map(coins)].into()));
        let mut context = QueryContext::new(state, ContractAddress(HashOutput(ADDRESS)));
        context.call_context.com_indices = context
            .call_context
            .com_indices
            .insert(commitment, output_index);
        context
    }

    #[test]
    fn shielded_map_merge_consumes_two_same_color_inputs_and_books_one_sum_output() {
        let plan = merge_plan();
        let (coin_a, coin_b, output, nullifier_a, nullifier_b, commitment) = merge_coins(
            NONCE_A, COLOR, 5, NONCE_B, COLOR, 7,
        );
        let inputs = merge_inputs(
            &output,
            nullifier_a.clone(),
            nullifier_b.clone(),
            commitment.clone(),
        );
        let execution = prepare_with_context(
            &plan,
            &inputs,
            merge_context(&coin_schema(), &coin_a, Some(&coin_b), commitment.clone(), 11),
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .unwrap();

        assert_merge_claim_order(&execution, nullifier_a, nullifier_b, commitment);
        assert_eq!(execution.after.effects.claimed_nullifiers.size(), 2);
        assert!(execution.after.effects.claimed_nullifiers.member(&nullifier_a));
        assert!(execution.after.effects.claimed_nullifiers.member(&nullifier_b));
        assert_eq!(execution.after.effects.claimed_shielded_spends.size(), 1);
        assert!(execution.after.effects.claimed_shielded_spends.member(&commitment));
        assert_eq!(execution.after.effects.claimed_shielded_receives.size(), 1);
        assert!(execution.after.effects.claimed_shielded_receives.iter().any(|claim| **claim == commitment));

        let StateValue::Array(slots) = execution.after.state.get_ref() else {
            panic!("expected shielded merge state array")
        };
        let StateValue::Map(coins) = slots.get(0).unwrap() else {
            panic!("expected shielded coin Map")
        };
        assert_eq!(
            coins.size(),
            1
        );
        assert_eq!(
            coins
                .get(&AlignedValue::from(output.nonce))
                .as_deref(),
            Some(&StateValue::Cell(Sp::new(AlignedValue::from(output.qualify(11)))))
        );

        for (name, wrong) in [
            ("nullifierA", [0; 32]),
            ("nullifierB", [0; 32]),
            ("outputCommitment", [0; 32]),
        ] {
            let mut changed = inputs.clone();
            changed.insert(name.into(), bytes_json(&wrong));
            assert!(prepare_with_context(
                &plan,
                &changed,
                merge_context(&coin_schema(), &coin_a, Some(&coin_b), commitment.clone(), 11),
                &ledger::structure::INITIAL_PARAMETERS,
            )
            .is_err());
        }

        let mut duplicate_input = inputs.clone();
        duplicate_input.insert("nonceB".into(), bytes_json(&NONCE_A));
        assert!(prepare_with_context(
            &plan,
            &duplicate_input,
            merge_context(&coin_schema(), &coin_a, Some(&coin_b), commitment.clone(), 11),
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .is_err());

        let (_, wrong_color_coin_b, _, _, _, _) = merge_coins(
            NONCE_A, COLOR, 5, NONCE_B, OTHER_COLOR, 7,
        );
        assert!(prepare_with_context(
            &plan,
            &inputs,
            merge_context(&coin_schema(), &coin_a, Some(&wrong_color_coin_b), commitment.clone(), 11),
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .is_err());

        let overflow_a = ShieldedCoinInfo { value: u128::MAX, ..coin_a.clone() };
        let overflow_b = ShieldedCoinInfo { value: 1, ..coin_b.clone() };
        assert!(prepare_with_context(
            &plan,
            &inputs,
            merge_context(&coin_schema(), &overflow_a, Some(&overflow_b), commitment.clone(), 11),
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .is_err());

        if let Ok(directory) = std::env::var("NOCTIUM_CHECK_SHIELDED_MERGE_ARTIFACT") {
            let directory = std::path::Path::new(&directory);
            let compiled_plan: Plan = serde_json::from_slice(
                &std::fs::read(directory.join("ShieldedCoinMerge.merge.impact.json")).unwrap(),
            )
            .unwrap();
            let circuit_bytes =
                std::fs::read(directory.join("ShieldedCoinMerge.merge.zkir")).unwrap();
            let circuit = IrSource::load(circuit_bytes.as_slice()).unwrap();
            let compiled_inputs = BTreeMap::from([
                ("nonceA".into(), bytes_json(&NONCE_A)),
                ("nonceB".into(), bytes_json(&NONCE_B)),
            ]);
            let schema = &compiled_plan.state[0].kind["tree"]["map"][1]["composite"];
            let compiled_execution = prepare_with_context(
                &compiled_plan,
                &compiled_inputs,
                merge_context(schema, &coin_a, Some(&coin_b), commitment, 11),
                &ledger::structure::INITIAL_PARAMETERS,
            )
            .unwrap();
            let checked_schedule = compiled_execution
                .preimage
                .check(&circuit)
                .unwrap_or_else(|error| panic!("compiled merge preimage check failed: {error:#}"));
            assert_eq!(checked_schedule, compiled_execution.activity_schedule);
            super::check(&compiled_execution, &circuit).unwrap();
        }
    }

    fn assert_merge_claim_order(
        execution: &Execution, nullifier_a: Nullifier, nullifier_b: Nullifier, commitment: Commitment,
    ) {
        let nullifier_a_ops = onchain_runtime::program_fragments::kernel_claim_zswap_nullifier!(
            (), (), nullifier_a
        );
        let nullifier_b_ops = onchain_runtime::program_fragments::kernel_claim_zswap_nullifier!(
            (), (), nullifier_b
        );
        let output_ops = onchain_runtime::program_fragments::kernel_claim_zswap_coin_spend!(
            (), (), commitment
        );
        let mut expected_claims: Program = nullifier_a_ops.into();
        expected_claims.extend(nullifier_b_ops);
        expected_claims.extend(output_ops);
        assert!(execution.program.windows(expected_claims.len()).any(|ops| ops == expected_claims));
    }

    // Reuse the finalized values and booking indices. The current test uses
    // fresh operations and fixed nonces, not the historical deployment keys.
    fn retained_merge_receipt(immediate: bool) -> Json {
        let file = if immediate {
            "shielded-map-immediate-merge-localnet-receipt.json"
        } else {
            "shielded-map-merge-localnet-receipt.json"
        };
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../docs/development")
            .join(file);
        let receipt: Json = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        assert_eq!(receipt["target"], "midnight-ledger-9-zkir-3.2.1");
        assert_eq!(receipt["inputValues"], json!([5, 7]));
        assert_eq!(receipt["outputValue"], 12);
        assert_eq!(receipt["inputNullifiersSpent"], true);
        assert_eq!(receipt["mapReplacedTwoInputsWithOneOutput"], true);
        if immediate {
            assert_eq!(receipt["sameOperation"], true);
            assert_eq!(receipt["transientOwnerAndCommitmentChecked"], true);
        }
        receipt
    }

    fn assert_merged_coin(execution: &Execution, coin: &ShieldedCoinInfo) {
        let expected = json!({
            "kind":"struct", "id":"Noctium.Midnight.ShieldedCoinInfo",
            "fields":[
                {"name":"nonce", "value":bytes_json(&coin.nonce.0.0)},
                {"name":"color", "value":bytes_json(&coin.type_.0.0)},
                {"name":"value", "value":{"kind":"uint", "maximum":u128::MAX.to_string(), "value":coin.value.to_string()}}
            ]
        });
        assert_eq!(execution.returns_json(), BTreeMap::from([("result".into(), expected)]));
    }

    #[test]
    #[ignore = "requires compiler-emitted merge artifacts and the pinned k15 SRS"]
    fn finalized_merge_order_and_bounds_match_compact() {
        let directory = std::env::var("NOCTIUM_CHECK_SHIELDED_MERGE_ARTIFACT").unwrap();
        let directory = std::path::Path::new(&directory);
        let plan: Plan = serde_json::from_slice(
            &std::fs::read(directory.join("ShieldedCoinMerge.merge.impact.json")).unwrap(),
        )
        .unwrap();
        let circuit = IrSource::load(
            &std::fs::read(directory.join("ShieldedCoinMerge.merge.zkir")).unwrap()[..],
        )
        .unwrap();
        let schema = &plan.state[0].kind["tree"]["map"][1]["composite"];
        let parameters = &ledger::structure::INITIAL_PARAMETERS;
        let receipt = retained_merge_receipt(false);
        let booking = receipt["outputIndex"].as_u64().unwrap();
        let mut first_execution = None;
        for (
            nonce_a,
            amount_a,
            nonce_b,
            amount_b,
            expected_nonce,
            expected_output,
            expected_nullifier_a,
            expected_nullifier_b,
        ) in [
            (NONCE_A, 5, NONCE_B, 7,
                "92411b27a7fe195f0f94f46bab957487031cb2702b4e6015adebe924fe246500",
                "54e30984c10454b1dd9077e45a0fadf79074373d4de8d5e58cca795864b6c9e5",
                "d119520f9cd70fb3b835e7421773629b1991e38d642ff9b6b69eb9ed1bf86c24",
                "c37e0e4fcb94a95c0ecb7e49b0c797f80e52c12cb0cd39c1ed2924749b1e3f08"),
            (NONCE_B, 7, NONCE_A, 5,
                "550d1bdb94818433b2e1e14bca4dbe3bd42c688e2c512f4e1427ccb0dc0f1400",
                "cf80d4f2c81a38b97287b13d788a54d3b66893be95d3336192073a2045e0728b",
                "c37e0e4fcb94a95c0ecb7e49b0c797f80e52c12cb0cd39c1ed2924749b1e3f08",
                "d119520f9cd70fb3b835e7421773629b1991e38d642ff9b6b69eb9ed1bf86c24"),
            (NONCE_A, 5, NONCE_B, u128::from(u64::MAX) - 5,
                "92411b27a7fe195f0f94f46bab957487031cb2702b4e6015adebe924fe246500",
                "c1331959f8b41e4acad7ecb3b7ef1dd2563699a37fcd1a2c19ca84f2379e49c0",
                "d119520f9cd70fb3b835e7421773629b1991e38d642ff9b6b69eb9ed1bf86c24",
                "2b2a34da4209560e7a9cb0aa4ac4c4893785b52fe270a04f0dab571a2cd51697"),
        ] {
            let (a, b, result, nullifier_a, nullifier_b, output) =
                merge_coins(nonce_a, COLOR, amount_a, nonce_b, COLOR, amount_b);
            assert_eq!(hex::encode(result.nonce.0.0), expected_nonce);
            assert_eq!(hex::encode(output.0.0), expected_output);
            assert_eq!(hex::encode(nullifier_a.0.0), expected_nullifier_a);
            assert_eq!(hex::encode(nullifier_b.0.0), expected_nullifier_b);
            assert_eq!(result.type_.0.0, COLOR);
            assert_eq!(result.value, amount_a + amount_b);
            let inputs = BTreeMap::from([
                ("nonceA".into(), bytes_json(&nonce_a)),
                ("nonceB".into(), bytes_json(&nonce_b)),
            ]);
            let execution = prepare_with_context(
                &plan,
                &inputs,
                merge_context(schema, &a, Some(&b), output.clone(), booking),
                parameters,
            )
            .unwrap();
            assert_merged_coin(&execution, &result);
            assert_merge_claim_order(&execution, nullifier_a, nullifier_b, output);
            let effects = &execution.after.effects;
            assert_eq!(effects.claimed_nullifiers.size(), 2);
            assert!(effects.claimed_nullifiers.member(&nullifier_a));
            assert!(effects.claimed_nullifiers.member(&nullifier_b));
            assert_eq!(effects.claimed_shielded_spends.size(), 1);
            assert!(effects.claimed_shielded_spends.member(&output));
            assert_eq!(effects.claimed_shielded_receives.size(), 1);
            assert!(effects.claimed_shielded_receives.iter().any(|claim| **claim == output));
            let StateValue::Array(slots) = execution.after.state.get_ref() else {
                panic!("expected finalized merge state array")
            };
            let StateValue::Map(coins) = slots.get(0).unwrap() else {
                panic!("expected finalized coin Map")
            };
            assert_eq!(coins.size(), 1);
            assert_eq!(
                coins.get(&AlignedValue::from(result.nonce)).as_deref(),
                Some(&StateValue::Cell(Sp::new(AlignedValue::from(result.qualify(booking)))))
            );
            super::check(&execution, &circuit).unwrap();
            if first_execution.is_none() {
                assert_eq!(receipt["inputValues"], json!([a.value, b.value]));
                assert_eq!(receipt["outputValue"], json!(result.value));
                first_execution = Some(execution);
            }
        }

        let (a, b, max_result, _, _, max_output) =
            merge_coins(NONCE_A, COLOR, 5, NONCE_B, COLOR, u128::MAX - 5);
        assert_eq!(max_result.value, u128::MAX);
        let inputs = BTreeMap::from([
            ("nonceA".into(), bytes_json(&NONCE_A)),
            ("nonceB".into(), bytes_json(&NONCE_B)),
        ]);
        let max_error = prepare_with_context(
            &plan,
            &inputs,
            merge_context(schema, &a, Some(&b), max_output.clone(), 11),
            parameters,
        )
        .err()
        .expect("UInt128 boundary sum exceeds native ledger coin amount");
        assert!(
            format!("{max_error:#}").contains("shielded merge exceeds UInt64 booking limit"),
            "{max_error:#}"
        );
        let overflow_b = ShieldedCoinInfo { value: u128::MAX - 4, ..b };
        let overflow_error = prepare_with_context(
            &plan,
            &inputs,
            merge_context(schema, &a, Some(&overflow_b), max_output.clone(), 11),
            parameters,
        )
        .err()
        .expect("first UInt128 overflow must fail");
        assert!(format!("{overflow_error:#}").contains("shielded merge amount overflows UInt128"));

        let (_, wrong_color_b, _, _, _, _) =
            merge_coins(NONCE_A, COLOR, 5, NONCE_B, OTHER_COLOR, 7);
        let wrong_color_error = prepare_with_context(
            &plan,
            &inputs,
            merge_context(schema, &a, Some(&wrong_color_b), max_output, 11),
            parameters,
        )
        .err()
        .expect("unequal colors must fail");
        assert!(format!("{wrong_color_error:#}").contains("shielded merge inputs must have the same color"));

        let (_, ordinary_b, _, _, _, _) =
            merge_coins(NONCE_A, COLOR, 5, NONCE_B, COLOR, 7);
        let wrong_commitment = Commitment(HashOutput([0x55; 32]));
        let wrong_output_error = prepare_with_context(
            &plan,
            &inputs,
            merge_context(schema, &a, Some(&ordinary_b), wrong_commitment, 11),
            parameters,
        )
        .err()
        .expect("mismatched return commitment must fail");
        assert!(
            format!("{wrong_output_error:#}").contains("shielded receive commitment is absent from context"),
            "{wrong_output_error:#}"
        );

        let (first, second, result, _, _, output) =
            merge_coins(NONCE_A, COLOR, 5, NONCE_B, COLOR, 7);
        let context = merge_context(schema, &first, Some(&second), output.clone(), 11);
        let initial = context.state.clone();
        let mut bad = inputs.clone();
        bad.insert("nonceB".into(), bytes_json(&NONCE_A));
        assert!(prepare_with_context(&plan, &bad, context.clone(), parameters).is_err());
        assert_eq!(context.state, initial);
        assert_eq!(context.effects.claimed_nullifiers.size(), 0);
        assert_eq!(context.call_context.com_indices.get(&output), Some(&11));
        let retried = prepare_with_context(&plan, &inputs, context.clone(), parameters).unwrap();
        assert_merged_coin(&retried, &result);
        super::check(&retried, &circuit).unwrap();

        let accepted = first_execution.unwrap();
        let srs = std::fs::read(std::env::var("NOCTIUM_MERGE_K15_SRS").unwrap()).unwrap();
        let trusted = TrustedParameters::from_bytes(
            &srs,
            15,
            "724c7c3d779148bb113c7ee9c034b2f27db16e6bdf315fde90105a9bad00b1de",
        )
        .unwrap();
        assert!(circuit.k() <= 15);
        let verifier_parameters = ParamsVerifier::read(srs.as_slice()).unwrap();
        let (prover_key, verifier_key) = block_on(circuit.keygen(&trusted)).unwrap();
        let (proof, statement, activity) =
            block_on(circuit.prove(OsRng, &trusted, prover_key, &accepted.preimage)).unwrap();
        assert_eq!(activity, accepted.activity_schedule);
        verifier_key
            .verify(&verifier_parameters, &proof, statement.iter().copied())
            .unwrap();
        let (original_binding, _) = accepted.preimage.communications_commitment.as_ref().unwrap();
        assert_eq!(statement.get(1), Some(original_binding));
        let mut wrong_statement = statement;
        wrong_statement[1] = *original_binding + Fr::from(1u64);
        assert!(verifier_key
            .verify(&verifier_parameters, &proof, wrong_statement.into_iter())
            .is_err());
    }

    #[test]
    #[ignore = "requires compiler-emitted immediate merge artifacts"]
    fn staged_shielded_merge_matches_compact_claims() {
        let directory = std::env::var("NOCTIUM_CHECK_IMMEDIATE_MERGE_ARTIFACT").unwrap();
        let directory = std::path::Path::new(&directory);
        let plan: Plan = serde_json::from_slice(
            &std::fs::read(directory.join("ShieldedCoinImmediateMerge.merge.impact.json")).unwrap(),
        )
        .unwrap();
        let circuit = IrSource::load(
            &std::fs::read(directory.join("ShieldedCoinImmediateMerge.merge.zkir")).unwrap()[..],
        )
        .unwrap();

        let (a, b, result, nullifier_a, nullifier_b, output) =
            merge_coins([0x42; 32], [0x41; 32], 5, [0x43; 32], [0x41; 32], 7);
        let staged = b.commitment(&Recipient::Contract(ContractAddress(HashOutput(ADDRESS))));
        assert_eq!(
            hex::encode(result.nonce.0.0),
            "008886c2deacb2bc58c16043752c6107ac13841d68ab515cf6d7ca9283255500"
        );
        assert_eq!(
            hex::encode(output.0.0),
            "22c1d942576b35bea2e506169770fcc5932e05173d69470c57a70d4d4e125ef5"
        );
        assert_eq!(
            hex::encode(staged.0.0),
            "dfb10c0f02bdda38262b6290bb6f612705f798c12143f36a73d17febdf2d1df2"
        );
        assert_eq!(
            hex::encode(nullifier_a.0.0),
            "ca83e7a3bd8c3a1d70258463efb2c83a44849adee2114324ccecdddc154d38ae"
        );
        assert_eq!(
            hex::encode(nullifier_b.0.0),
            "246570a69371f21f83a2da9aaf9f214198a29703c0721fb85de05888cc70b241"
        );
        let inputs = BTreeMap::from([
            ("domain".into(), bytes_json(&[0x40; 32])),
            ("nonceA".into(), bytes_json(&a.nonce.0.0)),
            ("nonceB".into(), bytes_json(&b.nonce.0.0)),
            ("colorB".into(), bytes_json(&b.type_.0.0)),
        ]);
        let schema = &plan.state[0].kind["tree"]["map"][1]["composite"];
        let receipt = retained_merge_receipt(true);
        assert_eq!(receipt["inputValues"], json!([a.value, b.value]));
        assert_eq!(receipt["outputValue"], json!(result.value));
        let booking = receipt["outputIndex"].as_u64().unwrap();
        let transient = receipt["transientIndex"].as_u64().unwrap();
        let mut context = merge_context(schema, &a, None, output, booking);
        let parameters = &ledger::structure::INITIAL_PARAMETERS;
        assert!(prepare_with_context(&plan, &inputs, context.clone(), parameters).is_err());
        let wrong_owner = b.commitment(&Recipient::Contract(ContractAddress(HashOutput([1; 32]))));
        let mut wrong = context.clone();
        wrong.call_context.com_indices = wrong.call_context.com_indices.insert(wrong_owner, transient);
        assert!(prepare_with_context(&plan, &inputs, wrong, parameters).is_err());
        context.call_context.com_indices = context.call_context.com_indices.insert(staged.clone(), transient);

        let execution = prepare_with_context(&plan, &inputs, context, parameters).unwrap();
        assert_merged_coin(&execution, &result);
        assert_merge_claim_order(&execution, nullifier_a, nullifier_b, output);
        let effects = &execution.after.effects;
        assert_eq!(effects.claimed_nullifiers.size(), 2);
        assert!(effects.claimed_nullifiers.member(&nullifier_a));
        assert!(effects.claimed_nullifiers.member(&nullifier_b));
        assert_eq!(effects.claimed_shielded_spends.size(), 1);
        assert!(effects.claimed_shielded_spends.member(&output));
        assert_eq!(effects.claimed_shielded_receives.size(), 2);
        assert!(effects.claimed_shielded_receives.iter().any(|claim| **claim == staged));
        assert!(effects.claimed_shielded_receives.iter().any(|claim| **claim == output));
        let StateValue::Array(slots) = execution.after.state.get_ref() else {
            panic!("expected shielded merge state array")
        };
        let StateValue::Map(coins) = slots.get(0).unwrap() else {
            panic!("expected shielded coin Map")
        };
        assert_eq!(coins.size(), 1);
        assert_eq!(
            coins.get(&AlignedValue::from(result.nonce)).as_deref(),
            Some(&StateValue::Cell(Sp::new(AlignedValue::from(result.qualify(booking)))))
        );
        super::check(&execution, &circuit).unwrap();
        let changed_a = ShieldedCoinInfo { value: 6, ..a.clone() };
        let mut changed_context = merge_context(schema, &changed_a, None, output, 10);
        changed_context.call_context.com_indices = changed_context
            .call_context
            .com_indices
            .insert(staged, 11);
        let changed_error = prepare_with_context(&plan, &inputs, changed_context, parameters)
            .err()
            .expect("changed descriptor must fail native preparation");
        assert!(
            format!("{changed_error:#}").contains("staged merge output is absent from context"),
            "{changed_error:#}"
        );

        let boundary_amount = u128::from(u64::MAX);
        let (
            boundary_a,
            boundary_b,
            boundary_result,
            boundary_nullifier_a,
            boundary_nullifier_b,
            boundary_output,
        ) = merge_coins(
            [0x42; 32],
            [0x41; 32],
            boundary_amount - 7,
            [0x43; 32],
            [0x41; 32],
            7,
        );
        let boundary_staged =
            boundary_b.commitment(&Recipient::Contract(ContractAddress(HashOutput(ADDRESS))));
        let boundary_inputs = BTreeMap::from([
            ("domain".into(), bytes_json(&[0x40; 32])),
            ("nonceA".into(), bytes_json(&boundary_a.nonce.0.0)),
            ("nonceB".into(), bytes_json(&boundary_b.nonce.0.0)),
            ("colorB".into(), bytes_json(&boundary_b.type_.0.0)),
        ]);
        let boundary_context = merge_context(schema, &boundary_a, None, boundary_output.clone(), 10);
        let missing_staging = prepare_with_context(
            &plan,
            &boundary_inputs,
            boundary_context.clone(),
            parameters,
        )
        .err()
        .expect("unstaged boundary input must fail");
        assert!(
            format!("{missing_staging:#}").contains("staged merge coin is absent from context"),
            "{missing_staging:#}"
        );
        let mut wrong_color = boundary_inputs.clone();
        wrong_color.insert("colorB".into(), bytes_json(&[0x44; 32]));
        let wrong_color_error =
            prepare_with_context(&plan, &wrong_color, boundary_context.clone(), parameters)
                .err()
                .expect("wrong boundary color must fail");
        assert!(
            format!("{wrong_color_error:#}").contains("shielded merge inputs must have the same color"),
            "{wrong_color_error:#}"
        );
        let mut boundary_context = boundary_context;
        boundary_context.call_context.com_indices = boundary_context
            .call_context
            .com_indices
            .insert(boundary_staged.clone(), 11);
        let boundary_execution =
            prepare_with_context(&plan, &boundary_inputs, boundary_context, parameters).unwrap();
        assert_eq!(boundary_result.value, boundary_amount);
        assert_eq!(boundary_result.type_.0.0, [0x41; 32]);
        assert_eq!(
            hex::encode(boundary_result.nonce.0.0),
            "008886c2deacb2bc58c16043752c6107ac13841d68ab515cf6d7ca9283255500"
        );
        assert_eq!(
            hex::encode(boundary_nullifier_a.0.0),
            "74bf1ad47fc2ed2e48d4ea53877d0940ed036ee2443ba9f0d741351bd7621222"
        );
        assert_eq!(
            hex::encode(boundary_nullifier_b.0.0),
            "246570a69371f21f83a2da9aaf9f214198a29703c0721fb85de05888cc70b241"
        );
        assert_eq!(
            hex::encode(boundary_output.0.0),
            "62ea8b15ce52188ac08ede9e9b084d8c1a10f1caf73bf50e96b1c443a8148d8b"
        );
        assert!(boundary_execution.after.effects.claimed_nullifiers.member(&boundary_nullifier_a));
        assert!(boundary_execution.after.effects.claimed_nullifiers.member(&boundary_nullifier_b));
        assert!(boundary_execution.after.effects.claimed_shielded_spends.member(&boundary_output));
        let boundary_receives = &boundary_execution.after.effects.claimed_shielded_receives;
        assert_eq!(boundary_receives.size(), 2);
        assert!(boundary_receives.iter().any(|claim| **claim == boundary_staged));
        assert!(boundary_receives.iter().any(|claim| **claim == boundary_output));
        let StateValue::Array(boundary_slots) = boundary_execution.after.state.get_ref() else {
            panic!("expected boundary merge state array")
        };
        let StateValue::Map(boundary_coins) = boundary_slots.get(0).unwrap() else {
            panic!("expected boundary shielded coin Map")
        };
        assert_eq!(boundary_coins.size(), 1);
        assert_eq!(
            boundary_coins.get(&AlignedValue::from(boundary_result.nonce)).as_deref(),
            Some(&StateValue::Cell(Sp::new(AlignedValue::from(
                boundary_result.qualify(10)
            ))))
        );
        assert_merged_coin(&boundary_execution, &boundary_result);
        super::check(&boundary_execution, &circuit).unwrap();

        let unbookable_a = ShieldedCoinInfo {
            value: boundary_amount - 6,
            ..boundary_a.clone()
        };
        let (retry_a, _, retry_result, _, _, retry_output) = merge_coins(
            [0x44; 32],
            [0x41; 32],
            boundary_amount - 7,
            [0x43; 32],
            [0x41; 32],
            7,
        );
        let mut rejected_context = merge_context(
            schema,
            &unbookable_a,
            Some(&retry_a),
            boundary_staged.clone(),
            11,
        );
        // A missing booking would mask rejection at the first unbookable amount.
        let unbookable = unbookable_a.evolve_from(
            b"midnight:kernel:nonce_evolve", boundary_amount + 1, unbookable_a.type_,
        );
        let unbookable_output = unbookable.commitment(&Recipient::Contract(rejected_context.address));
        rejected_context.call_context.com_indices =
            rejected_context.call_context.com_indices.insert(unbookable_output, 10);
        let rejected_error = prepare_with_context(
            &plan,
            &boundary_inputs,
            rejected_context.clone(),
            parameters,
        )
        .err()
        .expect("the first unbookable merged output must reject");
        assert!(
            format!("{rejected_error:#}").contains("shielded merge exceeds UInt64 booking limit"),
            "{rejected_error:#}"
        );
        let StateValue::Array(initial_slots) = rejected_context.state.get_ref() else {
            panic!("expected unchanged initial state array")
        };
        let StateValue::Map(initial_coins) = initial_slots.get(0).unwrap() else {
            panic!("expected unchanged initial coin Map")
        };
        assert_eq!(initial_coins.size(), 2);
        assert_eq!(
            initial_coins.get(&AlignedValue::from(unbookable_a.nonce)).as_deref(),
            Some(&StateValue::Cell(Sp::new(AlignedValue::from(unbookable_a.qualify(7)))))
        );
        assert_eq!(rejected_context.effects.claimed_nullifiers.size(), 0);
        assert_eq!(rejected_context.effects.claimed_shielded_receives.size(), 0);
        assert_eq!(rejected_context.effects.claimed_shielded_spends.size(), 0);

        let mut retry_inputs = boundary_inputs.clone();
        retry_inputs.insert("nonceA".into(), bytes_json(&retry_a.nonce.0.0));
        let mut retry_context = rejected_context;
        retry_context.call_context.com_indices = retry_context
            .call_context
            .com_indices
            .insert(retry_output.clone(), 12);
        let retry_execution =
            prepare_with_context(&plan, &retry_inputs, retry_context, parameters).unwrap();
        let StateValue::Array(retry_slots) = retry_execution.after.state.get_ref() else {
            panic!("expected accepted retry state array")
        };
        let StateValue::Map(retry_coins) = retry_slots.get(0).unwrap() else {
            panic!("expected accepted retry coin Map")
        };
        assert_eq!(retry_coins.size(), 2);
        assert_eq!(
            retry_coins.get(&AlignedValue::from(unbookable_a.nonce)).as_deref(),
            Some(&StateValue::Cell(Sp::new(AlignedValue::from(unbookable_a.qualify(7)))))
        );
        assert_eq!(
            retry_coins.get(&AlignedValue::from(retry_result.nonce)).as_deref(),
            Some(&StateValue::Cell(Sp::new(AlignedValue::from(retry_result.qualify(12)))))
        );
        assert!(retry_execution.after.effects.claimed_shielded_spends.member(&retry_output));
        assert_merged_coin(&retry_execution, &retry_result);
        super::check(&retry_execution, &circuit).unwrap();

        let srs_path = std::env::var("NOCTIUM_IMMEDIATE_MERGE_K15_SRS").unwrap();
        let srs = std::fs::read(srs_path).unwrap();
        let trusted = TrustedParameters::from_bytes(
            &srs,
            15,
            "724c7c3d779148bb113c7ee9c034b2f27db16e6bdf315fde90105a9bad00b1de",
        )
        .unwrap();
        assert_eq!(circuit.k(), 15);
        let verifier_parameters = ParamsVerifier::read(srs.as_slice()).unwrap();
        let (prover_key, verifier_key) = block_on(circuit.keygen(&trusted)).unwrap();
        let (proof, statement, activity) =
            block_on(circuit.prove(OsRng, &trusted, prover_key, &execution.preimage)).unwrap();
        assert_eq!(activity, execution.activity_schedule);
        verifier_key
            .verify(&verifier_parameters, &proof, statement.iter().copied())
            .unwrap();
        let (original_binding, _) = execution.preimage.communications_commitment.as_ref().unwrap();
        assert_eq!(statement.get(1), Some(original_binding));
        let mut changed_statement = statement;
        changed_statement[1] = *original_binding + Fr::from(1u64);
        assert!(verifier_key
            .verify(&verifier_parameters, &proof, changed_statement.into_iter())
            .is_err());
    }
}
