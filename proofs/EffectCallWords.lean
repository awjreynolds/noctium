import proofs.EffectCallPlan
import proofs.EffectCallTime

/-! Typed effects and expressions in the words of the contract source. -/
namespace Noctium.EffectCall.Reason

open Verification NativeRelation

/-- Returns a type as a contract writes it. -/
def typeName : Ty → String
  | .native => "Native"
  | .bool => "Bool"
  | .uint maximum =>
    if maximum + 1 = 2 ^ Nat.log2 (maximum + 1) then s!"UInt {Nat.log2 (maximum + 1)}"
    else s!"UIntRange {maximum + 1}"
  | .bytes length => s!"Bytes {length}"
  | .opaqueBytes => "OpaqueBytes"
  | .opaqueString => "OpaqueString"
  | .jubjubScalar => "JubjubScalar"
  | .jubjubPoint => "JubjubPoint"
  | .foreign kind =>
    let last (text : String) := ((text.splitOn ".").getLast?.getD "").replace ")" ""
    match kind with
    | .base curve => s!"{last (reprStr curve)} base field"
    | .scalar curve => s!"{last (reprStr curve)} scalar"
    | .point curve => s!"{last (reprStr curve)} point"

/-- Returns the last name of a printed constructor. -/
def constructorName (text : String) : String :=
  let word := (text.dropWhile (· == '(')).takeWhile fun c => !c.isWhitespace && c != ')'
  ((word.toString.splitOn ".").getLast?).getD ""

/-- Returns the direct parts of an expression. -/
def children {ty : Ty} : Expr ty → List (Sigma Expr)
  | .native _ | .bool _ | .uint .. | .opaqueBytesEmpty | .opaqueStringEmpty | .bytesLiteral ..
  | .bytes32Literal _ | .foreignBase .. | .foreignScalar .. | .foreignPoint .. | .ref _ => []
  | .boolAnd a b | .boolOr a b | .boolXor a b | .add a b | .mul a b | .sub a b
  | .jubjubAdd a b | .eq a b | .poseidon2 _ a b | .jubjubFromCoordinates a b =>
    [⟨_, a⟩, ⟨_, b⟩]
  | .concatBytes a b => [⟨_, a⟩, ⟨_, b⟩]
  | .jubjubMul a b => [⟨_, a⟩, ⟨_, b⟩]
  | .foreignBinary _ a b => [⟨_, a⟩, ⟨_, b⟩]
  | .uadd a b | .umul a b => [⟨_, a⟩, ⟨_, b⟩]
  | .usub a b => [⟨_, a⟩, ⟨_, b⟩]
  | .ult a b => [⟨_, a⟩, ⟨_, b⟩]
  | .bytesField e _ | .bytesAt e _ | .sliceBytes e .. => [⟨_, e⟩]
  | .opaqueBytesProjection e => [⟨_, e⟩]
  | .opaqueStringProjection e => [⟨_, e⟩]
  | .reverseBytes e | .sha256 e | .sha512 e | .keccak256 e | .persistentHash32 e
  | .reverseBytes32 e | .fromBytes32 e | .fromBytes e => [⟨_, e⟩]
  | .foreignFromBytes _ e => [⟨_, e⟩]
  | .keccak256Secp256k1Point e => [⟨_, e⟩]
  | .persistentHashNative e | .jubjubScalarFromNative e => [⟨_, e⟩]
  | .toBytes32 e | .cast _ e => [⟨_, e⟩]
  | .jubjubScalarToNative e | .jubjubMulGenerator e => [⟨_, e⟩]
  | .jubjubNeg e | .jubjubCoordinate e _ => [⟨_, e⟩]
  | .foreignEncodedField e _ | .foreignToBytes e => [⟨_, e⟩]
  | .foreignUnary _ e => [⟨_, e⟩]
  | .copyValue e | .inv e | .disclose _ e => [⟨_, e⟩]
  | .persistentHashVector32 es => es.map (⟨_, ·⟩)
  | .persistentHashNativeVector es | .hashToCurve es | .transientHash es => es.map (⟨_, ·⟩)
  | .hashToCurveFab _ _ es | .transientHashFab _ _ es | .persistentHashFab _ _ es
  | .sha512Fab _ _ es | .keccak256Fab _ _ es => es
  | .persistentCommitFab _ _ opening es => ⟨_, opening⟩ :: es
  | .transientCommitFab _ _ opening es => ⟨_, opening⟩ :: es
  | .letE _ value body => [⟨_, value⟩, ⟨_, body⟩]
  | .assertE condition body => [⟨_, condition⟩, ⟨_, body⟩]
  | .select condition yes no => [⟨_, condition⟩, ⟨_, yes⟩, ⟨_, no⟩]

/-- Returns the name that the contract source uses for an expression form. -/
def formName (form : String) : String :=
  match form with
  | "bytesLiteral" => "bytes"
  | "bytes32Literal" => "bytes32"
  | "bytesAt" => "byteAt"
  | "transientHash" => "transientHashNativeVector"
  | "jubjubScalarFromNative" => "reduceToJubjubScalar"
  | "jubjubCoordinate" => "jubjub coordinate"
  | other => other

/-- The most levels of an expression that a reason follows. -/
def deepest : Nat := 4096

/-- Returns whether the source writes an expression with an operator between its operands. -/
private def operated : Nat → Sigma Expr → _root_.Bool
  | 0, _ => Bool.false
  | levels + 1, ⟨_, .cast _ e⟩ => operated levels ⟨_, e⟩
  | levels + 1, ⟨_, .disclose _ e⟩ | levels + 1, ⟨_, .copyValue e⟩ => operated levels ⟨_, e⟩
  | levels + 1, ⟨_, .bytesField e _⟩ => operated levels ⟨_, e⟩
  | levels + 1, ⟨_, .letE _ _ e⟩ | levels + 1, ⟨_, .assertE _ e⟩ => operated levels ⟨_, e⟩
  | _ + 1, ⟨_, .usub ..⟩ | _ + 1, ⟨_, .sub ..⟩ | _ + 1, ⟨_, .ult ..⟩ => Bool.true
  | _ + 1, ⟨_, .eq (ty := .bool) (.ult ..) (.bool Bool.false)⟩ => Bool.true
  | _ + 1, ⟨_, .eq (ty := .bool) _ (.bool Bool.false)⟩ => Bool.false
  | _ + 1, ⟨_, .eq ..⟩ => Bool.true
  | levels + 1, ⟨_, .select (.ref name) e _⟩ => name = idleName && operated levels ⟨_, e⟩
  | _, _ => Bool.false

/-- Returns an expression without the copies and conversions that the compiler adds. -/
def say (e : Sigma Expr) (levels : Nat := deepest) : String :=
  match levels, e with
  | 0, _ => "…"
  | _ + 1, ⟨_, .ref name⟩ => name
  | _ + 1, ⟨_, .native n⟩ | _ + 1, ⟨_, .uint _ n⟩ => toString n
  | _ + 1, ⟨_, .bool b⟩ => toString b
  | levels + 1, ⟨_, .cast _ e⟩ => say ⟨_, e⟩ levels
  | levels + 1, ⟨_, .disclose _ e⟩ | levels + 1, ⟨_, .copyValue e⟩ => say ⟨_, e⟩ levels
  | levels + 1, ⟨_, .bytesField e _⟩ => say ⟨_, e⟩ levels
  | levels + 1, ⟨_, .letE _ _ e⟩ | levels + 1, ⟨_, .assertE _ e⟩ => say ⟨_, e⟩ levels
  | levels + 1, ⟨_, .usub a b⟩ => s!"{say ⟨_, a⟩ levels} - {inner ⟨_, b⟩ levels}"
  | levels + 1, ⟨_, .sub a b⟩ => s!"{say ⟨_, a⟩ levels} - {inner ⟨_, b⟩ levels}"
  | levels + 1, ⟨_, .uadd a b⟩ => s!"add({say ⟨_, a⟩ levels}, {say ⟨_, b⟩ levels})"
  | levels + 1, ⟨_, .umul a b⟩ => s!"mul({say ⟨_, a⟩ levels}, {say ⟨_, b⟩ levels})"
  | levels + 1, ⟨_, .ult a b⟩ => s!"{inner ⟨_, a⟩ levels} < {inner ⟨_, b⟩ levels}"
  | levels + 1, ⟨_, .eq (ty := .bool) (.ult a b) (.bool Bool.false)⟩ =>
    s!"{inner ⟨_, b⟩ levels} <= {inner ⟨_, a⟩ levels}"
  | levels + 1, ⟨_, .eq (ty := .bool) a (.bool Bool.false)⟩ => s!"boolNot({say ⟨_, a⟩ levels})"
  | levels + 1, ⟨_, .eq a b⟩ => s!"{inner ⟨_, a⟩ levels} == {inner ⟨_, b⟩ levels}"
  | levels + 1, ⟨ty, .select c a b⟩ => match c with
    | .ref name => if name = idleName then say ⟨ty, a⟩ levels
      else choice ⟨_, c⟩ ⟨_, a⟩ ⟨_, b⟩ levels
    | _ => choice ⟨_, c⟩ ⟨_, a⟩ ⟨_, b⟩ levels
  | levels + 1, ⟨_, e⟩ =>
    let operands := ", ".intercalate ((children e).map (say · levels))
    s!"{formName (constructorName (reprStr e))}({operands})"
where
  choice (c a b : Sigma Expr) (levels : Nat) :=
    s!"select({say c levels}, {say a levels}, {say b levels})"
  /-- Returns an operand in brackets when the operand has an operator of its own. -/
  inner (e : Sigma Expr) (levels : Nat) : String :=
    if operated levels e then s!"({say e levels})" else say e levels

/-- Returns the direct operands of an effect. -/
def parts (effect : Effect) : List (Sigma Expr) :=
  match Disclosure.describeEffect effect with
  | .proofConstraint _ predicate => [⟨_, predicate⟩]
  | .publicEffect _ _ _ _ operands _ => operands.flatMap fun
    | .selector _ _ value | .payload _ _ value => [⟨_, value⟩]
    | .path _ keys => keys.map fun | .mk ty value => ⟨ty, value⟩

/-- Returns the two time tests of the source that give the same ledger comparison. -/
def timeTests (before : _root_.Bool) : String × String :=
  if before then ("blockTimeBefore", "blockTimeAtOrAfter")
  else ("blockTimeAfter", "blockTimeAtOrBefore")

/-- Returns the internal name of an effect. -/
def effectName (effect : Effect) : String :=
  match Disclosure.describeEffect effect with
  | .proofConstraint name _ | .publicEffect name .. => name

private def path (state : String) (keys : List PathKey) (fields : List LedgerFieldExpr := []) :
    String :=
  let record := fields.map fun | .mk ty e => say ⟨ty, e⟩
  state ++ String.join (keys.map fun | .mk ty e => s!"[{say ⟨ty, e⟩}]") ++
    if record.isEmpty then "" else s!"[{", ".intercalate record}]"

/-- Returns the statement of an effect without the value that it stores. -/
def statement (effect : Effect) : String :=
  match effect with
  | .readCell s .. => s!"read {s}"
  | .readMap s _ _ _ key => s!"read {s}[{say ⟨_, key⟩}]"
  | .readPath s _ keys _ | .readCompositePath s _ keys .. => s!"read {path s keys}"
  | .readRecordMap s _ _ values keys | .readRecordMapComposite s _ _ values _ keys =>
    s!"read {path s keys values}"
  | .readMember s _ _ _ key => s!"member {s}[{say ⟨_, key⟩}]"
  | .memberPath s _ keys => s!"member {path s keys}"
  | .memberRecordSet s _ keys values | .memberRecordMap s _ values keys =>
    s!"member {path s keys values}"
  | .require condition => s!"assert {say ⟨_, condition⟩}"
  | .requireAbsent s _ key => s!"assert missing({s}[{say ⟨_, key⟩}])"
  | .writeCell s .. => s!"write {s}"
  | .writeCompositePath s [] .. => s!"write {s}"
  | .writeMap s _ _ key _ => s!"insert {s}[{say ⟨_, key⟩}]"
  | .insertPath s keys .. | .writePath s keys .. | .writeCompositePath s keys ..
  | .setInsert s keys => s!"insert {path s keys}"
  | .writeRecordMap s values _ _ keys | .writeRecordMapComposite s _ values _ keys
  | .setInsertRecord s keys values => s!"insert {path s keys values}"
  | .emptyMapPath s keys => s!"insertDefault {path s keys}"
  | .removePath s keys => s!"remove {path s keys}"
  | .removeRecordMap s values keys | .removeRecordSet s keys values =>
    s!"remove {path s keys values}"
  | .counterAdjust s keys subtract amount =>
    s!"{if subtract then "decrement" else "increment"} {path s keys} by {say ⟨_, amount⟩}"
  | .counterReset s keys | .listReset s keys => s!"reset {path s keys}"
  | .readContractAddress _ => "readSelf"
  | .blockTimeCompare _ before deadline =>
    let limit := say ⟨_, deadline⟩
    let (test, opposite) := timeTests before
    s!"{test}({limit}) or {opposite}({limit})"
  | .emitEvent kind _ => s!"emitEvent({constructorName (reprStr kind)})"
  | .counterRead s _ keys => s!"read {path s keys}"
  | .counterLessThan s _ keys limit => s!"lessThan {path s keys} to {say ⟨_, limit⟩}"
  | .counterBound s keys bound threshold =>
    let verb := match bound with | .raiseTo => "raise" | .lowerTo => "lower"
    s!"{verb} {path s keys} to {say ⟨_, threshold⟩}"
  | .mapSize s _ keys => s!"size {path s keys}"
  | .mapIsEmpty s _ keys => s!"isEmpty {path s keys}"
  | .listLength s _ keys => s!"length {path s keys}"
  | .listHead s _ keys .. => s!"headOrDefault {path s keys}"
  | .listPushFront s keys .. => s!"pushFront {path s keys}"
  | .listPopFront s keys => s!"popFront {path s keys}"
  | other => match other.writeTarget with
    | some s => s!"{effectName other} {s}"
    | none => effectName other

end Noctium.EffectCall.Reason
