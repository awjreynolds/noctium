pub(crate) mod constructor;
pub(crate) mod continuation;
pub(crate) mod diagnostics;

use crate::expression::Expr;
use serde::Deserialize;
use serde_json::Value as Json;

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Plan {
    #[serde(default)]
    pub(crate) continuations: Vec<continuation::Site>,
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
    pub(crate) call_input_views: Vec<InputView>,
    #[serde(default)]
    pub returns: Vec<Output>,
    #[serde(default)]
    pub return_views: Vec<ReturnView>,
    #[serde(default)]
    pub constructor: Option<constructor::Constructor>,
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
    pub(crate) diagnostics: Vec<(Expr, diagnostics::AssertionDiagnostic)>,
    #[serde(skip)]
    pub(crate) unnamed_conditions: Vec<Json>,
    pub inputs: Vec<Input>,
    #[serde(rename = "sharedBindings")]
    pub shared_bindings: Vec<(String, Expr)>,
    pub outputs: Vec<Output>,
}
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct InputView {
    pub(crate) name: String,
    pub(crate) fields: Vec<InputViewField>,
}
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct InputViewField {
    pub(crate) name: String,
    #[serde(rename = "type")]
    pub(crate) ty: String,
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
    pub(crate) fn limit(&self) -> &Expr {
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
pub(crate) fn unguarded_operation(operation: &Instruction) -> (&Instruction, Option<&Expr>) {
    match operation {
        Instruction::Guarded { guard, operation } => (operation, Some(guard)),
        operation => (operation, None),
    }
}
