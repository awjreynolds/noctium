pub(crate) mod evaluate;
pub(crate) mod infer;

use crate::preparation_refusal::{has_harmless_value, is_range_failure, refuses_like_an_assertion};
use crate::value::Value;
use anyhow::Result;
use serde::Deserialize;
use serde_json::Value as Json;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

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

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Evaluation {
    #[default]
    Strict,
    Refused,
    RefusedByLedger,
}

#[derive(Clone, Debug, Default)]
pub struct Environment {
    values: BTreeMap<String, Value>,
    evaluation: Evaluation,
    replaced: BTreeSet<String>,
    replacements: Arc<Replacements>,
}

#[derive(Debug, Default)]
struct Replacements {
    current: AtomicBool,
    like_an_assertion: AtomicBool,
}

impl Environment {
    /// Returns an empty environment in which every operation keeps its own check.
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns the same values for a call that the source already refused.
    pub(crate) fn of_refused_call(mut self) -> Self {
        self.evaluation = Evaluation::Refused;
        self.replacements = Arc::default();
        self
    }

    /// Lets the next step go on after a refused state read, but not after a failed cast.
    pub(crate) fn at_ledger_refusal(&mut self) {
        self.evaluation = Evaluation::RefusedByLedger;
    }

    fn goes_on_after(&self, error: &anyhow::Error) -> bool {
        match self.evaluation {
            Evaluation::Strict => false,
            Evaluation::Refused => has_harmless_value(error),
            Evaluation::RefusedByLedger => has_harmless_value(error) && !is_range_failure(error),
        }
    }

    /// Replaces a failed subtraction, narrowing cast or state read, only for a refused call.
    pub(crate) fn or_harmless<T>(
        &self,
        result: Result<T>,
        harmless: impl FnOnce() -> Result<T>,
    ) -> Result<T> {
        match result {
            Err(error) if self.goes_on_after(&error) => {
                if is_range_failure(&error) {
                    self.replacements.current.store(true, Relaxed);
                }
                if refuses_like_an_assertion(&error) {
                    self.replacements.like_an_assertion.store(true, Relaxed);
                }
                harmless()
            }
            result => result,
        }
    }

    /// Returns the result, and whether it rests on a replaced subtraction or cast.
    pub(crate) fn traced<T>(&self, work: impl FnOnce() -> T) -> (T, bool) {
        let before = self.replacements.current.swap(false, Relaxed);
        let result = work();
        (result, self.replacements.current.swap(before, Relaxed))
    }

    /// Returns the value and its trace, which the current step keeps after an error.
    pub(crate) fn traced_value<T>(&self, work: impl FnOnce() -> Result<T>) -> Result<(T, bool)> {
        let (result, replaced) = self.traced(work);
        match result {
            Ok(value) => Ok((value, replaced)),
            Err(error) => {
                if replaced {
                    self.replacements.current.store(true, Relaxed);
                }
                Err(error)
            }
        }
    }

    /// Returns whether a cast was replaced that the circuit refuses like a false assertion.
    pub(crate) fn replaced_like_an_assertion(&self) -> bool {
        self.replacements.like_an_assertion.load(Relaxed)
    }

    /// Sets a value and notes whether it rests on a replaced subtraction or cast.
    pub(crate) fn bind(&mut self, name: String, value: Value, replaced: bool) -> Option<Value> {
        if replaced {
            self.replaced.insert(name.clone());
        } else {
            self.replaced.remove(&name);
        }
        self.values.insert(name, value)
    }

    /// Sets a value, which rests on whatever the current step replaced.
    pub fn insert(&mut self, name: String, value: Value) -> Option<Value> {
        let replaced = self.replacements.current.load(Relaxed);
        self.bind(name, value, replaced)
    }

    /// Returns a value and notes that the current step rests on what it rests on.
    pub(crate) fn read(&self, name: &str) -> Option<&Value> {
        if self.replaced.contains(name) {
            self.replacements.current.store(true, Relaxed);
        }
        self.values.get(name)
    }
}

impl std::ops::Deref for Environment {
    type Target = BTreeMap<String, Value>;

    fn deref(&self) -> &Self::Target {
        &self.values
    }
}

impl std::ops::DerefMut for Environment {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.values
    }
}

impl FromIterator<(String, Value)> for Environment {
    fn from_iter<I: IntoIterator<Item = (String, Value)>>(values: I) -> Self {
        Self {
            values: values.into_iter().collect(),
            ..Self::default()
        }
    }
}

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
