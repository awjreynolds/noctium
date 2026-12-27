import Noctium.NativeExpression
import Noctium.Frontend
import Noctium.Backend.Migration
import Noctium.Backend.LedgerReadOptimization
import Noctium.Backend.KeyGeneration
import Noctium.EntryPointHash
import Noctium.Target
import Noctium.ArtifactRole
import Noctium.StateLayout
import Noctium.PlanFields
import Noctium.RustBinding
import Noctium.TypeScriptBinding
import Noctium.Types.ValueSchema
import Std.Data.TreeMap.Raw.Lemmas

namespace Noctium.Compiler
open Lean Elab Command

private def sourceCapabilities : Capabilities := Capabilities.source

private abbrev typeName : Ty → String := _root_.Noctium.NativeExpression.typeName
private abbrev foreignConstantJson := _root_.Noctium.NativeExpression.foreignConstantJson

private def expressionJson : Expr ty → Json
  | .native n => Json.mkObj [("native", toJson (toString n))]
  | .bool b => Json.mkObj [("bool", toJson b)]
  | .uint maximum value => Json.mkObj [("uint", Json.mkObj [
      ("maximum", toJson (toString maximum)), ("value", toJson (toString value))])]
  | .bytesField value index => Json.mkObj [("bytesField", Json.mkObj [
      ("value", expressionJson value), ("index", toJson index)])]
  | .opaqueBytesProjection value => expressionJson value
  | .opaqueStringProjection value => expressionJson value
  | .opaqueBytesEmpty => Json.mkObj [
      ("tag", toJson ("opaqueEmpty" : String)), ("type", toJson ("OpaqueBytes" : String))]
  | .opaqueStringEmpty => Json.mkObj [
      ("tag", toJson ("opaqueEmpty" : String)), ("type", toJson ("OpaqueString" : String))]
  | .bytesAt value index => Json.mkObj [("byteAt", Json.mkObj [
      ("value", expressionJson value), ("index", toJson index)])]
  | .bytesLiteral length values => Json.mkObj [("tag", toJson ("bytesLiteral" : String)),
      ("length", toJson length), ("values", toJson values)]
  | .reverseBytes (length := length) value => Json.mkObj [
      ("tag", toJson ("reverseBytes" : String)), ("length", toJson length),
      ("value", expressionJson value)]
  | .sliceBytes (length := length) value start stop => Json.mkObj [
      ("tag", toJson ("sliceBytes" : String)), ("length", toJson length),
      ("value", expressionJson value), ("start", toJson start), ("end", toJson stop)]
  | .concatBytes (leftLength := leftLength) (rightLength := rightLength) left right =>
      Json.mkObj [("tag", toJson ("concatBytes" : String)),
        ("leftLength", toJson leftLength), ("rightLength", toJson rightLength),
        ("left", expressionJson left), ("right", expressionJson right)]
  | .sha256 (length := length) value => Json.mkObj [
      ("tag", toJson ("sha256" : String)), ("length", toJson length),
      ("value", expressionJson value)]
  | .sha512 (length := length) value => Json.mkObj [
      ("tag", toJson ("sha512" : String)), ("length", toJson length),
      ("value", expressionJson value)]
  | .keccak256 (length := length) value => Json.mkObj [
      ("tag", toJson ("keccak256" : String)), ("length", toJson length),
      ("value", expressionJson value)]
  | .keccak256Secp256k1Point value => Json.mkObj [
      ("tag", toJson ("keccak256Secp256k1Point" : String)),
      ("value", expressionJson value)]
  | .reverseBytes32 value => Json.mkObj [("tag", toJson ("reverseBytes32" : String)),
      ("value", expressionJson value)]
  | .persistentHash32 value => Json.mkObj [("tag", toJson ("persistentHash32" : String)),
      ("value", expressionJson value)]
  | .bytes32Literal values => Json.mkObj [("tag", toJson ("bytes32Literal" : String)),
      ("values", toJson values)]
  | .persistentHashVector32 values => Json.mkObj [("tag", toJson ("persistentHashVector32" : String)),
      ("values", toJson (values.map expressionJson))]
  | .persistentHashNative value => Json.mkObj [("tag", toJson ("persistentHashNative" : String)),
      ("value", expressionJson value)]
  | .persistentHashNativeVector values => Json.mkObj [("tag", toJson ("persistentHashNativeVector" : String)),
      ("values", toJson (values.map expressionJson))]
  | .persistentHashFab environment type values =>
      _root_.Noctium.NativeExpression.toJson (.persistentHashFab environment type values)
  | .hashToCurveFab environment type values =>
      _root_.Noctium.NativeExpression.toJson (.hashToCurveFab environment type values)
  | .sha512Fab environment type values =>
      _root_.Noctium.NativeExpression.toJson (.sha512Fab environment type values)
  | .keccak256Fab environment type values =>
      _root_.Noctium.NativeExpression.toJson (.keccak256Fab environment type values)
  | .persistentCommitFab environment type opening values =>
      _root_.Noctium.NativeExpression.toJson
        (.persistentCommitFab environment type opening values)
  | .transientCommitFab environment type opening values =>
      _root_.Noctium.NativeExpression.toJson
        (.transientCommitFab environment type opening values)
  | .transientHashFab environment type values =>
      _root_.Noctium.NativeExpression.toJson (.transientHashFab environment type values)
  | .transientHash values => Json.mkObj [("tag", toJson ("transientHash" : String)),
      ("values", toJson (values.map expressionJson))]
  | .toBytes32 value => Json.mkObj [("tag", toJson ("toBytes32" : String)),
      ("value", expressionJson value)]
  | .fromBytes32 (target := target) value => Json.mkObj [("tag", toJson ("fromBytes32" : String)),
      ("type", toJson (typeName target)), ("value", expressionJson value)]
  | .fromBytes (target := target) (length := length) value => Json.mkObj [
      ("tag", toJson ("fromBytes" : String)), ("type", toJson (typeName target)),
      ("length", toJson length), ("value", expressionJson value)]
  | .jubjubScalarFromNative value => Json.mkObj [("tag", toJson ("jubjubScalarFromNative" : String)),
      ("value", expressionJson value)]
  | .jubjubScalarToNative value => Json.mkObj [("tag", toJson ("jubjubScalarToNative" : String)),
      ("value", expressionJson value)]
  | .jubjubMulGenerator scalar => Json.mkObj [("tag", toJson ("jubjubMulGenerator" : String)),
      ("scalar", expressionJson scalar)]
  | .jubjubMul point scalar => Json.mkObj [("tag", toJson ("jubjubMul" : String)),
      ("point", expressionJson point), ("scalar", expressionJson scalar)]
  | .jubjubAdd left right => Json.mkObj [("tag", toJson ("jubjubAdd" : String)),
      ("left", expressionJson left), ("right", expressionJson right)]
  | .jubjubNeg point => Json.mkObj [("tag", toJson ("jubjubNeg" : String)),
      ("point", expressionJson point)]
  | .jubjubCoordinate point index => Json.mkObj [("tag", toJson ("jubjubCoordinate" : String)),
      ("point", expressionJson point), ("index", toJson index)]
  | .jubjubFromCoordinates x y => Json.mkObj [("tag", toJson ("jubjubFromCoordinates" : String)),
      ("x", expressionJson x), ("y", expressionJson y)]
  | .hashToCurve values => Json.mkObj [("tag", toJson ("hashToCurve" : String)),
      ("values", toJson (values.map expressionJson))]
  | .foreignBase curve value => foreignConstantJson (.base curve) value
  | .foreignScalar curve value => foreignConstantJson (.scalar curve) value
  | .foreignPoint curve value => foreignConstantJson (.point curve) value
  | .foreignEncodedField (kind := kind) value index => Json.mkObj [
      ("tag", toJson ("foreignEncodedField" : String)),
      ("value", expressionJson value), ("index", toJson index)]
  | .foreignUnary operation value => Json.mkObj [
      ("tag", toJson ("foreignUnary" : String)),
      ("operation", toJson operation.name), ("value", expressionJson value)]
  | .foreignBinary operation left right => Json.mkObj [
      ("tag", toJson ("foreignBinary" : String)),
      ("operation", toJson operation.name),
      ("left", expressionJson left), ("right", expressionJson right)]
  | .foreignToBytes value => Json.mkObj [
      ("tag", toJson ("foreignToBytes" : String)), ("value", expressionJson value)]
  | .foreignFromBytes (kind := kind) (length := length) value => Json.mkObj [
      ("tag", toJson ("foreignFromBytes" : String)),
      ("type", toJson kind.sourceName), ("length", toJson length),
      ("value", expressionJson value)]
  | .boolAnd left right => Json.mkObj [("tag", toJson ("boolAnd" : String)),
      ("left", expressionJson left), ("right", expressionJson right)]
  | .boolOr left right => Json.mkObj [("tag", toJson ("boolOr" : String)),
      ("left", expressionJson left), ("right", expressionJson right)]
  | .boolXor left right => Json.mkObj [("tag", toJson ("boolXor" : String)),
      ("left", expressionJson left), ("right", expressionJson right)]
  | .ref name => Json.mkObj [("ref", toJson name)]
  | .add a b => Json.mkObj [("add", toJson [expressionJson a, expressionJson b])]
  | .mul a b => Json.mkObj [("mul", toJson [expressionJson a, expressionJson b])]
  | .sub a b => Json.mkObj [("sub", toJson [expressionJson a, expressionJson b])]
  | .uadd a b => Json.mkObj [("uadd", toJson [expressionJson a, expressionJson b])]
  | .usub a b => Json.mkObj [("usub", toJson [expressionJson a, expressionJson b])]
  | .umul a b => Json.mkObj [("umul", toJson [expressionJson a, expressionJson b])]
  | .inv value => Json.mkObj [("tag", toJson ("inv" : String)), ("value", expressionJson value)]
  | .cast target value => Json.mkObj [("cast", Json.mkObj [
      ("type", toJson (typeName target)), ("value", expressionJson value)])]
  | .letE name value body => Json.mkObj [("let", Json.mkObj [
      ("name", toJson name), ("value", expressionJson value), ("body", expressionJson body)])]
  | .assertE condition body => Json.mkObj [("assertThen", toJson [expressionJson condition, expressionJson body])]
  | .copyValue value | .disclose _ value => expressionJson value
  | .ult a b => Json.mkObj [("ult", toJson [expressionJson a, expressionJson b])]
  | .eq a b => Json.mkObj [("eq", toJson [expressionJson a, expressionJson b])]
  | .select c a b => Json.mkObj [("select", toJson [expressionJson c, expressionJson a, expressionJson b])]
  | .poseidon2 domain a b => Json.mkObj [("poseidon2", Json.mkObj [
      ("domain", toJson (toString domain)), ("args", toJson [expressionJson a, expressionJson b])])]

private abbrev nativeExpressionJson {ty : Ty} : Expr ty → Json :=
  _root_.Noctium.NativeExpression.toJson

private def nativeImmediateAmountJson
    (amount : Expr (.uint (2 ^ 32 - 1))) : Json :=
  match amount with
  | .uint _ value => toJson value
  | _ => nativeExpressionJson amount

private def sourceImmediateAmountJson
    (amount : Expr (.uint (2 ^ 32 - 1))) : Json :=
  match amount with
  | .uint _ value => toJson value
  | _ => expressionJson amount

private def alignedJson (value : Backend.Impact.Aligned) : List (String × Json) :=
  match value with
  | .field expression => [("alignment", toJson ("field" : String)), ("expression", nativeExpressionJson expression)]
  | .foreignKey _ expression => [("alignment", toJson ("foreign" : String)),
      ("expression", nativeExpressionJson expression)]
  | .bit b => [("alignment", toJson ("bit" : String)), ("expression", nativeExpressionJson (.bool b))]
  | .bitExpr expression => [("alignment", toJson ("bit" : String)), ("expression", nativeExpressionJson expression)]
  | .bytes32 expression => [("alignment", toJson ("bytes32" : String)), ("expression", nativeExpressionJson expression)]
  | .bytes length expression => [("alignment", toJson (s!"bytes:{length}")), ("expression", nativeExpressionJson expression)]
  | .compress expression => [("alignment", toJson ("compress" : String)),
      ("expression", nativeExpressionJson expression)]
  | .compressString expression => [("alignment", toJson ("compress" : String)),
      ("expression", nativeExpressionJson expression)]
  | .nativeFields expressions => [("alignment", toJson ("nativeFields" : String)),
      ("expressions", toJson (expressions.map nativeExpressionJson))]
  | .counter expression => [("alignment", toJson ("u64" : String)),
      ("expression", nativeExpressionJson expression)]
  | .sized width expression => [("alignment", toJson s!"bytes:{width}"),
      ("expression", nativeExpressionJson expression)]

private def alignedExpressionJson (value : Backend.Impact.Aligned) : Json :=
  match value with
  | .field expression => nativeExpressionJson expression
  | .foreignKey _ expression => nativeExpressionJson expression
  | .bit value => nativeExpressionJson (.bool value)
  | .bitExpr expression => nativeExpressionJson expression
  | .bytes32 expression => nativeExpressionJson expression
  | .bytes _ expression => nativeExpressionJson expression
  | .compress expression => nativeExpressionJson expression
  | .compressString expression => nativeExpressionJson expression
  | .nativeFields expressions => toJson (expressions.map nativeExpressionJson)
  | .counter expression => nativeExpressionJson expression
  | .sized _ expression => nativeExpressionJson expression

private def ledgerFieldExprJson (value : LedgerFieldExpr) : Json :=
  match value with
  | .mk _ expression => nativeExpressionJson expression

/-- The operands of a field operation. A scalar foreign value lists its encoded
fields, and a record lists its leaves. -/
private def fieldOperandsJson (schema : Json) (values : List LedgerFieldExpr) : Json :=
  match schema, values with
  | .str _, [.mk (.foreign _) value] =>
    toJson (value.nativeCallFields.map nativeExpressionJson)
  | _, _ => toJson (values.map ledgerFieldExprJson)

private def sourceLedgerFieldExprJson (value : LedgerFieldExpr) : Json :=
  match value with
  | .mk _ expression => expressionJson expression

private def shieldedActionJson (encode : {ty : Ty} → Expr ty → Json)
    (action : ShieldedAction) (nonce color : Expr (.bytes 32))
    (amount : Expr (.uint (2 ^ 128 - 1))) (address : Expr (.bytes 32)) (native : _root_.Bool) : Json :=
  let coin := [("op", toJson action.name), ("nonce", encode nonce),
    ("color", encode color), ("amount", encode amount)]
  let extra := match action with
    | .receive | .input => []
    | .output tag => [("recipient", encode address), ("isContract", encode tag)]
  let claim := if native then
      let field := if action.kind == .nullifier then "nullifier" else "commitment"
      [(field, encode (Wire.shieldedActionDigest action nonce color amount address))]
    else match action with
      | .output .. => []
      | _ => [("selfAddress", encode address)]
  Json.mkObj (coin ++ extra ++ claim)

/-- Encode one unguarded operation with its operands in the plan format. -/
private def operationJsonBare : Backend.Impact.Op → Json
  | .dup => Json.mkObj [("op", toJson ("dup" : String))]
  | .index slot pushPath => Json.mkObj [("op", toJson ("index" : String)),
      ("slot", toJson slot), ("pushPath", toJson pushPath)]
  | .mapIndex slot key => Json.mkObj [("op", toJson ("index" : String)),
      ("slot", toJson slot), ("pushPath", toJson Bool.false),
      ("key", Json.mkObj (alignedJson key))]
  | .indexRecordPath slot schema expressions keys => Json.mkObj (
      [("op", toJson ("indexRecordPath" : String)), ("slot", toJson slot),
       ("schema", schema), ("expressions", toJson (expressions.map ledgerFieldExprJson))] ++
      (if keys.isEmpty then [] else [("keys", toJson (keys.map fun key =>
        Json.mkObj (alignedJson key)))]))
  | .indexPath slot pushPath keys => Json.mkObj [
      ("op", toJson ("indexPath" : String)), ("slot", toJson slot),
      ("pushPath", toJson pushPath),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key)))]
  | .push value storage => Json.mkObj ([("op", toJson ("push" : String)), ("storage", toJson storage)] ++ alignedJson value)
  | .newMap => Json.mkObj [("op", toJson ("new" : String))]
  | .popeq value => Json.mkObj ([("op", toJson ("popeq" : String))] ++ alignedJson value)
  | .pushFields schema expressions storage => Json.mkObj [
      ("op", toJson ("pushFields" : String)), ("storage", toJson storage),
      ("expressions", fieldOperandsJson schema expressions), ("schema", schema)]
  | .popeqFields schema expressions => Json.mkObj [
      ("op", toJson ("popeqFields" : String)),
      ("expressions", fieldOperandsJson schema expressions), ("schema", schema)]
  | .member => Json.mkObj [("op", toJson ("member" : String))]
  | .insert n => Json.mkObj [("op", toJson ("insert" : String)), ("n", toJson n)]
  | .addImmediate amount => Json.mkObj [("op", toJson ("addImmediate" : String)),
      ("amount", nativeImmediateAmountJson amount)]
  | .subImmediate amount => Json.mkObj [("op", toJson ("subImmediate" : String)),
      ("amount", nativeImmediateAmountJson amount)]
  | .listLength slot keys expression => Json.mkObj [
      ("op", toJson ("listLength" : String)), ("slot", toJson slot),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key))),
      ("expression", nativeExpressionJson expression)]
  | .mapSize slot keys expression => Json.mkObj [
      ("op", toJson ("mapSize" : String)), ("slot", toJson slot),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key))),
      ("expression", nativeExpressionJson expression)]
  | .mapIsEmpty slot keys destination => Json.mkObj [
      ("op", toJson ("mapIsEmpty" : String)), ("slot", toJson slot),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key))),
      ("destination", toJson destination)]
  | .numberedInsert slot _ key advance => Json.mkObj [
      ("op", toJson ("numberedInsert" : String)), ("slot", toJson slot),
      ("key", Json.mkObj (alignedJson key)), ("advance", toJson advance)]
  | .counterBound slot keys bound threshold => Json.mkObj [
      ("op", toJson bound.name), ("slot", toJson slot),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key))),
      ("threshold", nativeExpressionJson threshold)]
  | .counterLessThan slot keys threshold destination => Json.mkObj [
      ("op", toJson ("counterLessThan" : String)), ("slot", toJson slot),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key))),
      ("threshold", nativeExpressionJson threshold), ("destination", toJson destination)]
  | .listHead slot keys schema expressions => Json.mkObj [
      ("op", toJson ("listHead" : String)), ("slot", toJson slot),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key))),
      ("schema", schema), ("expressions", toJson (expressions.map ledgerFieldExprJson))]
  | .listPushFront slot keys schema expressions => Json.mkObj [
      ("op", toJson ("listPushFront" : String)), ("slot", toJson slot),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key))),
      ("schema", schema), ("expressions", toJson (expressions.map ledgerFieldExprJson))]
  | .listPopFront slot keys => Json.mkObj [
      ("op", toJson ("listPopFront" : String)), ("slot", toJson slot),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key)))]
  | .listReset slot keys => Json.mkObj [
      ("op", toJson ("listReset" : String)), ("slot", toJson slot),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key)))]
  | .merkleTreeIsFull slot depth destination => Json.mkObj [
      ("op", toJson ("merkleTreeIsFull" : String)), ("slot", toJson slot),
      ("depth", toJson depth), ("destination", toJson destination)]
  | .merkleTreeIsFullAt slot depth keys destination => Json.mkObj [
      ("op", toJson ("merkleTreeIsFull" : String)), ("slot", toJson slot),
      ("depth", toJson depth), ("destination", toJson destination),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key)))]
  | .merkleTreeCheckRoot slot depth expected destination
  | .historicMerkleTreeCheckRoot slot depth expected destination => Json.mkObj [
      ("op", toJson ("merkleTreeCheckRoot" : String)), ("slot", toJson slot),
      ("depth", toJson depth), ("expected", nativeExpressionJson expected),
      ("destination", toJson destination)]
  | .merkleTreeCheckRootAt slot depth _ keys expected destination => Json.mkObj [
      ("op", toJson ("merkleTreeCheckRoot" : String)), ("slot", toJson slot),
      ("depth", toJson depth), ("expected", nativeExpressionJson expected),
      ("destination", toJson destination),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key)))]
  | .merkleTreeInsertHash slot depth hash
  | .historicMerkleTreeInsertHash slot depth hash => Json.mkObj [
      ("op", toJson ("merkleTreeInsertHash" : String)), ("slot", toJson slot),
      ("depth", toJson depth), ("hash", nativeExpressionJson hash)]
  | .merkleTreeInsertHashAt slot depth _ keys hash => Json.mkObj [
      ("op", toJson ("merkleTreeInsertHash" : String)), ("slot", toJson slot),
      ("depth", toJson depth), ("hash", nativeExpressionJson hash),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key)))]
  | .merkleTreeInsertHashIndex slot depth hash idx
  | .historicMerkleTreeInsertHashIndex slot depth hash idx => Json.mkObj [
      ("op", toJson ("merkleTreeInsertHashIndex" : String)), ("slot", toJson slot),
      ("depth", toJson depth), ("hash", nativeExpressionJson hash),
      ("index", nativeExpressionJson idx)]
  | .merkleTreeInsertHashIndexAt slot depth _ keys hash index => Json.mkObj [
      ("op", toJson ("merkleTreeInsertHashIndex" : String)), ("slot", toJson slot),
      ("depth", toJson depth), ("hash", nativeExpressionJson hash),
      ("index", nativeExpressionJson index),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key)))]
  | .merkleTreeReset slot depth
  | .historicMerkleTreeReset slot depth => Json.mkObj [
      ("op", toJson ("merkleTreeReset" : String)), ("slot", toJson slot),
      ("depth", toJson depth)]
  | .merkleTreeResetAt slot depth _ keys emptyHistory => Json.mkObj ([
      ("op", toJson ("merkleTreeReset" : String)), ("slot", toJson slot),
      ("depth", toJson depth),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key)))] ++
        (if emptyHistory then [("emptyHistory", toJson Bool.true)] else []))
  | .merkleTreeResetHistory slot depth => Json.mkObj [
      ("op", toJson ("merkleTreeResetHistory" : String)), ("slot", toJson slot),
      ("depth", toJson depth)]
  | .merkleTreeResetHistoryAt slot depth keys => Json.mkObj [
      ("op", toJson ("merkleTreeResetHistory" : String)), ("slot", toJson slot),
      ("depth", toJson depth),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key)))]
  | .mapRemove slot keys => Json.mkObj [
      ("op", toJson ("mapRemove" : String)), ("slot", toJson slot),
      ("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key)))]
  | .mapRemoveRecord slot schema keys values => Json.mkObj (
      [("op", toJson ("mapRemoveRecord" : String)), ("slot", toJson slot),
       ("schema", schema)] ++
      (if keys.isEmpty then [] else [("keys", toJson (keys.map fun key => Json.mkObj (alignedJson key)))]) ++
      [("expressions", toJson (values.map ledgerFieldExprJson))])
  | .claimContractCall address entryPointHash commitment => Json.mkObj [
      ("op", toJson ("claimcontractcall" : String)),
      ("address", nativeExpressionJson address),
      ("entryPointHash", nativeExpressionJson entryPointHash),
      ("commitment", nativeExpressionJson commitment)]
  | .claimShielded kind digest => Json.mkObj [
      ("op", toJson ("claimShielded" : String)), ("kind", toJson kind.name),
      ("digest", nativeExpressionJson digest)]
  | .shielded action nonce color amount address =>
    shieldedActionJson (@nativeExpressionJson) action nonce color amount address _root_.Bool.true
  | .mintShielded domain amount => Json.mkObj [
      ("op", toJson ("mintShielded" : String)), ("domain", nativeExpressionJson domain),
      ("amount", nativeExpressionJson amount)]
  | .mintUnshielded domain amount => Json.mkObj [
      ("op", toJson ("mintUnshielded" : String)), ("domain", nativeExpressionJson domain),
      ("amount", nativeExpressionJson amount)]
  | .incUnshieldedInputs color amount isUnshielded => Json.mkObj [
      ("op", toJson ("incUnshieldedInputs" : String)),
      ("color", nativeExpressionJson color), ("amount", nativeExpressionJson amount),
      ("isUnshielded", nativeExpressionJson isUnshielded)]
  | .incUnshieldedOutputs color amount isUnshielded => Json.mkObj [
      ("op", toJson ("incUnshieldedOutputs" : String)),
      ("color", nativeExpressionJson color), ("amount", nativeExpressionJson amount),
      ("isUnshielded", nativeExpressionJson isUnshielded)]
  | .claimUnshieldedCoinSpend color amount isUnshielded isContract recipient => Json.mkObj [
      ("op", toJson ("claimUnshieldedCoinSpend" : String)),
      ("color", nativeExpressionJson color), ("amount", nativeExpressionJson amount),
      ("isUnshielded", nativeExpressionJson isUnshielded),
      ("isContract", nativeExpressionJson isContract),
      ("recipient", nativeExpressionJson recipient)]
  | .requireContractCaller address => Json.mkObj [
      ("op", toJson ("requireContractCaller" : String)), ("address", nativeExpressionJson address)]
  | .readCaller names => Json.mkObj [
      ("op", toJson ("readCaller" : String)),
      ("present", toJson names.present), ("isContract", toJson names.isContract),
      ("contractAddress", toJson names.contractAddress), ("userAddress", toJson names.userAddress)]
  | .readContractAddress destination => Json.mkObj [
      ("op", toJson ("readContractAddress" : String)), ("destination", toJson destination)]
  | .readTokenBalance destination color isUnshielded query => Json.mkObj (
      [("op", toJson ("readTokenBalance" : String)),
        ("destination", toJson destination), ("color", nativeExpressionJson color),
        ("isUnshielded", nativeExpressionJson isUnshielded)] ++ match query with
      | .exact => []
      | .compare less limit =>
        [("comparison", Json.mkObj [
          (if less then "lessThan" else "greaterThan", nativeExpressionJson limit)])])
  | .blockTimeCompare destination before deadline => Json.mkObj [
      ("op", toJson ("blockTimeCompare" : String)), ("destination", toJson destination),
      ("before", toJson before), ("deadline", nativeExpressionJson deadline)]

  | .checkpoint => Json.mkObj [("op", toJson ("checkpoint" : String))]
  | .emitEvent kind payload => Json.mkObj [
      ("op", toJson ("emitEvent" : String)), ("tag", toJson kind.tag),
      ("payload", nativeExpressionJson payload)]

private def operationJson (activityGuard : Option (Expr .bool))
    (operation : Backend.Impact.Op) : Json :=
  let encoded := operationJsonBare operation
  match activityGuard with
  | none => encoded
  | some guard => Json.mkObj [
      ("op", toJson ("guarded" : String)),
      ("guard", nativeExpressionJson guard),
      ("operation", encoded)]

private def effectJson : Effect → Json
  | .readCell state destination ty => Json.mkObj [("op", toJson ("readCell" : String)),
      ("state", toJson state), ("destination", toJson destination), ("type", toJson (typeName ty))]
  | .readMap state destination _ ty key => Json.mkObj [("op", toJson ("readMap" : String)),
      ("state", toJson state), ("destination", toJson destination), ("type", toJson (typeName ty)),
      ("key", expressionJson key)]
  | .readMember state destination _ _ key => Json.mkObj [("op", toJson ("readMember" : String)),
      ("state", toJson state), ("destination", toJson destination),
      ("type", toJson (typeName .bool)), ("key", expressionJson key)]
  | .require condition => Json.mkObj [("op", toJson ("require" : String)), ("condition", expressionJson condition)]
  | .claimContractCall address entryPointHash commitment => Json.mkObj [
      ("op", toJson ("claimContractCall" : String)),
      ("address", expressionJson address),
      ("entryPointHash", expressionJson entryPointHash),
      ("commitment", expressionJson commitment)]
  | .claimShielded kind digest => Json.mkObj [
      ("op", toJson ("claimShielded" : String)), ("kind", toJson kind.name),
      ("digest", expressionJson digest)]
  | .shielded action nonce color amount address =>
    shieldedActionJson (@expressionJson) action nonce color amount address _root_.Bool.false
  | .mintShielded domain amount => Json.mkObj [
      ("op", toJson ("mintShielded" : String)), ("domain", expressionJson domain),
      ("amount", expressionJson amount)]
  | .mintUnshielded domain amount => Json.mkObj [
      ("op", toJson ("mintUnshielded" : String)), ("domain", expressionJson domain),
      ("amount", expressionJson amount)]
  | .incUnshieldedInputs color amount isUnshielded => Json.mkObj [
      ("op", toJson ("incUnshieldedInputs" : String)),
      ("color", expressionJson color), ("amount", expressionJson amount),
      ("isUnshielded", expressionJson isUnshielded)]
  | .incUnshieldedOutputs color amount isUnshielded => Json.mkObj [
      ("op", toJson ("incUnshieldedOutputs" : String)),
      ("color", expressionJson color), ("amount", expressionJson amount),
      ("isUnshielded", expressionJson isUnshielded)]
  | .claimUnshieldedCoinSpend color amount isUnshielded isContract recipient => Json.mkObj [
      ("op", toJson ("claimUnshieldedCoinSpend" : String)),
      ("color", expressionJson color), ("amount", expressionJson amount),
      ("isUnshielded", expressionJson isUnshielded),
      ("isContract", expressionJson isContract), ("recipient", expressionJson recipient)]
  | .requireContractCaller address => Json.mkObj [
      ("op", toJson ("requireContractCaller" : String)), ("address", expressionJson address)]
  | .checkpoint => Json.mkObj [("op", toJson ("checkpoint" : String))]
  | .readCaller names => Json.mkObj [
      ("op", toJson ("readCaller" : String)),
      ("present", toJson names.present), ("isContract", toJson names.isContract),
      ("contractAddress", toJson names.contractAddress), ("userAddress", toJson names.userAddress)]
  | .readContractAddress destination => Json.mkObj [
      ("op", toJson ("readContractAddress" : String)), ("destination", toJson destination)]
  | .readTokenBalance destination color isUnshielded query => Json.mkObj (
      [("op", toJson ("readTokenBalance" : String)),
        ("destination", toJson destination), ("color", expressionJson color),
        ("isUnshielded", expressionJson isUnshielded)] ++ match query with
      | .exact => []
      | .compare less limit =>
        [("comparison", Json.mkObj [
          (if less then "lessThan" else "greaterThan", expressionJson limit)])])
  | .blockTimeCompare destination before deadline => Json.mkObj [
      ("op", toJson ("blockTimeCompare" : String)), ("destination", toJson destination),
      ("before", toJson before), ("deadline", expressionJson deadline)]
  | .emitEvent kind payload => Json.mkObj [
      ("op", toJson ("emitEvent" : String)), ("tag", toJson kind.tag),
      ("payload", expressionJson payload)]
  | .writeCell state _ value => Json.mkObj [("op", toJson ("writeCell" : String)),
      ("state", toJson state), ("value", expressionJson value)]
  | .writeMap state _ _ key value => Json.mkObj [("op", toJson ("writeMap" : String)),
      ("state", toJson state), ("key", expressionJson key), ("value", expressionJson value)]
  | .requireAbsent state _ key => Json.mkObj [("op", toJson ("requireAbsent" : String)),
      ("state", toJson state), ("key", expressionJson key)]
  | .readPath state destination keys ty => Json.mkObj [
      ("op", toJson ("readPath" : String)), ("state", toJson state),
      ("destination", toJson destination), ("type", toJson (typeName ty)),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value))]
  | .memberPath state destination keys => Json.mkObj [
      ("op", toJson ("memberPath" : String)), ("state", toJson state),
      ("destination", toJson destination),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value))]
  | .memberRecordSet state destination keys values => Json.mkObj (
      [("op", toJson ("memberRecordSet" : String)), ("state", toJson state),
       ("destination", toJson destination)] ++
      (if keys.isEmpty then [] else [("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value))]) ++
      [("values", toJson (values.map sourceLedgerFieldExprJson))])
  | .readRecordMap state destination _ values parentKeys => Json.mkObj (
      [("op", toJson ("readRecordMap" : String)), ("state", toJson state),
       ("destination", toJson destination),
       ("values", toJson (values.map sourceLedgerFieldExprJson))] ++
      (if parentKeys.isEmpty then [] else [("keys", toJson (parentKeys.map fun key =>
        match key with | .mk _ value => expressionJson value))]))
  | .readRecordMapComposite state destination _ values destinations parentKeys => Json.mkObj (
      [("op", toJson ("readRecordMapComposite" : String)), ("state", toJson state),
       ("destination", toJson destination),
       ("values", toJson (values.map sourceLedgerFieldExprJson)),
       ("destinations", toJson (destinations.map Prod.fst))] ++
      (if parentKeys.isEmpty then [] else [("keys", toJson (parentKeys.map fun key =>
        match key with | .mk _ value => expressionJson value))]))
  | .memberRecordMap state destination values parentKeys => Json.mkObj (
      [("op", toJson ("memberRecordMap" : String)), ("state", toJson state),
       ("destination", toJson destination),
       ("values", toJson (values.map sourceLedgerFieldExprJson))] ++
      (if parentKeys.isEmpty then [] else [("keys", toJson (parentKeys.map fun key =>
        match key with | .mk _ value => expressionJson value))]))
  | .writeRecordMap state values _ value parentKeys => Json.mkObj (
      [("op", toJson ("writeRecordMap" : String)), ("state", toJson state),
       ("values", toJson (values.map sourceLedgerFieldExprJson)),
       ("value", expressionJson value)] ++
      (if parentKeys.isEmpty then [] else [("keys", toJson (parentKeys.map fun key =>
        match key with | .mk _ pathValue => expressionJson pathValue))]))
  | .writeRecordMapComposite state _ keyValues valueValues parentKeys => Json.mkObj (
      [("op", toJson ("writeRecordMapComposite" : String)), ("state", toJson state),
       ("keyValues", toJson (keyValues.map sourceLedgerFieldExprJson)),
       ("valueValues", toJson (valueValues.map sourceLedgerFieldExprJson))] ++
      (if parentKeys.isEmpty then [] else [("keys", toJson (parentKeys.map fun key =>
        match key with | .mk _ value => expressionJson value))]))
  | .removeRecordMap state values parentKeys => Json.mkObj (
      [("op", toJson ("removeRecordMap" : String)), ("state", toJson state),
       ("values", toJson (values.map sourceLedgerFieldExprJson))] ++
      (if parentKeys.isEmpty then [] else [("keys", toJson (parentKeys.map fun key =>
        match key with | .mk _ value => expressionJson value))]))
  | .counterRead state destination keys => Json.mkObj [
      ("op", toJson ("counterRead" : String)), ("state", toJson state),
      ("destination", toJson destination),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value))]
  | .counterLessThan state destination keys threshold => Json.mkObj [
      ("op", toJson ("counterLessThan" : String)), ("state", toJson state),
      ("destination", toJson destination),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value)),
      ("threshold", expressionJson threshold)]
  | .numberedInsert state key advance => Json.mkObj [
      ("op", toJson ("numberedInsert" : String)), ("state", toJson state),
      ("key", match key with | .mk _ value => expressionJson value), ("advance", toJson advance)]
  | .counterBound state keys bound threshold => Json.mkObj [
      ("op", toJson bound.name), ("state", toJson state),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value)),
      ("threshold", expressionJson threshold)]
  | .counterAdjust state keys subtract amount => Json.mkObj [
      ("op", toJson ("counterAdjust" : String)), ("state", toJson state),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value)),
      ("subtract", toJson subtract), ("amount", sourceImmediateAmountJson amount)]
  | .counterReset state keys => Json.mkObj [
      ("op", toJson ("counterReset" : String)), ("state", toJson state),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value))]
  | .merkleTreeIsFull state destination => Json.mkObj [
      ("op", toJson ("merkleTreeIsFull" : String)), ("state", toJson state),
      ("destination", toJson destination)]
  | .merkleTreeIsFullAt state keys destination => Json.mkObj [
      ("op", toJson ("merkleTreeIsFull" : String)), ("state", toJson state),
      ("destination", toJson destination),
      ("keys", toJson (keys.map fun key => match key with | .mk _ value => expressionJson value))]
  | .merkleTreeCheckRoot state expected destination => Json.mkObj [
      ("op", toJson ("merkleTreeCheckRoot" : String)), ("state", toJson state),
      ("expected", expressionJson expected), ("destination", toJson destination)]
  | .merkleTreeCheckRootAt state keys expected destination => Json.mkObj [
      ("op", toJson ("merkleTreeCheckRoot" : String)), ("state", toJson state),
      ("expected", expressionJson expected), ("destination", toJson destination),
      ("keys", toJson (keys.map fun key => match key with | .mk _ value => expressionJson value))]
  | .merkleTreeInsertHash state hash => Json.mkObj [
      ("op", toJson ("merkleTreeInsertHash" : String)), ("state", toJson state),
      ("hash", expressionJson hash)]
  | .merkleTreeInsertHashAt state keys hash => Json.mkObj [
      ("op", toJson ("merkleTreeInsertHash" : String)), ("state", toJson state),
      ("hash", expressionJson hash),
      ("keys", toJson (keys.map fun key => match key with | .mk _ value => expressionJson value))]
  | .merkleTreeInsertHashIndex state hash index => Json.mkObj [
      ("op", toJson ("merkleTreeInsertHashIndex" : String)),
      ("state", toJson state), ("hash", expressionJson hash),
      ("index", expressionJson index)]
  | .merkleTreeInsertHashIndexAt state keys hash index => Json.mkObj [
      ("op", toJson ("merkleTreeInsertHashIndex" : String)), ("state", toJson state),
      ("hash", expressionJson hash), ("index", expressionJson index),
      ("keys", toJson (keys.map fun key => match key with | .mk _ value => expressionJson value))]
  | .merkleTreeReset state => Json.mkObj [
      ("op", toJson ("merkleTreeReset" : String)), ("state", toJson state)]
  | .merkleTreeResetAt state keys _ _ emptyHistory => Json.mkObj ([
      ("op", toJson ("merkleTreeReset" : String)), ("state", toJson state),
      ("keys", toJson (keys.map fun key => match key with | .mk _ value => expressionJson value))] ++
        (if emptyHistory then [("emptyHistory", toJson Bool.true)] else []))
  | .merkleTreeResetHistory state => Json.mkObj [
      ("op", toJson ("merkleTreeResetHistory" : String)), ("state", toJson state)]
  | .merkleTreeResetHistoryAt state keys => Json.mkObj [
      ("op", toJson ("merkleTreeResetHistory" : String)), ("state", toJson state),
      ("keys", toJson (keys.map fun key => match key with | .mk _ value => expressionJson value))]
  | .listLength state destination keys => Json.mkObj [
      ("op", toJson ("listLength" : String)), ("state", toJson state),
      ("destination", toJson destination), ("type", toJson (typeName (.uint (2 ^ 64 - 1)))),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value))]
  | .mapIsEmpty state destination keys => Json.mkObj [
      ("op", toJson ("mapIsEmpty" : String)), ("state", toJson state),
      ("destination", toJson destination),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value))]
  | .mapSize state destination keys => Json.mkObj [
      ("op", toJson ("mapSize" : String)), ("state", toJson state),
      ("destination", toJson destination),
      ("type", toJson (typeName (.uint (2 ^ 64 - 1)))),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value))]
  | .listHead state destination keys _ destinations => Json.mkObj [
      ("op", toJson ("listHead" : String)), ("state", toJson state),
      ("destination", toJson destination),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value)),
      ("destinations", toJson (destinations.map Prod.fst))]
  | .listPushFront state keys _ values => Json.mkObj [
      ("op", toJson ("listPushFront" : String)), ("state", toJson state),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value)),
      ("values", toJson (values.map sourceLedgerFieldExprJson))]
  | .listPopFront state keys => Json.mkObj [
      ("op", toJson ("listPopFront" : String)), ("state", toJson state),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value))]
  | .listReset state keys => Json.mkObj [
      ("op", toJson ("listReset" : String)), ("state", toJson state),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value))]
  | .insertPath state keys _ value => Json.mkObj [
      ("op", toJson ("insertPath" : String)), ("state", toJson state),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value)), ("value", expressionJson value)]
  | .writePath state keys _ value => Json.mkObj [
      ("op", toJson ("writePath" : String)), ("state", toJson state),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value)), ("value", expressionJson value)]
  | .readCompositePath state destination keys _ destinations => Json.mkObj [
        ("op", toJson ("readCompositePath" : String)), ("state", toJson state),
        ("destination", toJson destination),
        ("destinations", toJson (destinations.map Prod.fst)),
        ("keys", toJson (keys.map fun key => match key with
          | .mk _ value => expressionJson value))]
  | .writeCompositePath state keys _ values => Json.mkObj [
      ("op", toJson ("writeCompositePath" : String)), ("state", toJson state),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value)),
      ("values", toJson (values.map sourceLedgerFieldExprJson))]
  | .emptyMapPath state keys => Json.mkObj [
      ("op", toJson ("emptyMapPath" : String)), ("state", toJson state),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value))]
  | .setInsert state keys => Json.mkObj [
      ("op", toJson ("setInsert" : String)), ("state", toJson state),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value))]
  | .setInsertRecord state keys values => Json.mkObj (
      [("op", toJson ("setInsertRecord" : String)), ("state", toJson state)] ++
      (if keys.isEmpty then [] else [("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value))]) ++
      [("values", toJson (values.map sourceLedgerFieldExprJson))])
  | .removeRecordSet state keys values => Json.mkObj (
      [("op", toJson ("removeRecordSet" : String)), ("state", toJson state)] ++
      (if keys.isEmpty then [] else [("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value))]) ++
      [("values", toJson (values.map sourceLedgerFieldExprJson))])
  | .removePath state keys => Json.mkObj [
      ("op", toJson ("removePath" : String)), ("state", toJson state),
      ("keys", toJson (keys.map fun key => match key with
        | .mk _ value => expressionJson value))]

private def guardedEffectJson (guard : Option (Expr .bool)) (effect : Effect) : Json :=
  let encoded := effectJson effect
  match guard with
  | none => encoded
  | some condition => Json.mkObj [
      ("op", toJson ("guarded" : String)),
      ("guard", expressionJson condition),
      ("effect", encoded)]

private def treeJson (rootCell mapValue : _root_.Bool) : LedgerValueType → Except String Json
  | .scalar ty => pure (Json.mkObj [("scalar", toJson (typeName ty))])
  | .map keyTy value => do
    pure (Json.mkObj [("map", toJson [toJson (typeName keyTy),
      ← treeJson Bool.false Bool.true value])])
  | .set keyTy => pure (Json.mkObj [("set", toJson (typeName keyTy))])
  | .recordSet environment type => do
    pure (Json.mkObj [("set", composite (← Backend.Impact.recordSetSchema environment type))])
  | .recordMapKey environment type valueTy => do
    pure (Json.mkObj [("map", toJson [
      composite (← Backend.Impact.ledgerRecordSchema environment type),
      Json.mkObj [("scalar", toJson (typeName valueTy))]])])
  | .recordMapComposite keyEnvironment keyType valueEnvironment valueType => do
    pure (Json.mkObj [("map", toJson [
      composite (← Backend.Impact.ledgerRecordSchema keyEnvironment keyType),
      composite (← Backend.Impact.cellRecordSchema valueEnvironment valueType)])])
  | .composite environment type =>
    composite <$> if rootCell || mapValue then Backend.Impact.cellRecordSchema environment type
      else Backend.Impact.recordSchema environment type
  | .list _ (.scalar ty) =>
    pure (Json.mkObj [("list", Json.mkObj [("scalar", toJson (typeName ty))])])
  | .list environment type => do
    pure (Json.mkObj [("list",
      composite (← Backend.Impact.listElementOperationSchema environment type))])
  | .numberedSet ty => pure (Json.mkObj [("numberedSet", toJson (typeName ty))])
  | .counter => pure (Json.mkObj [("counter", toJson Bool.true)])
  | .merkleTree depth historic => pure (Json.mkObj (
      [("merkleTree", toJson depth)] ++
      (if historic then [("historic", toJson Bool.true)] else [])))
where
  composite (schema : Json) : Json := Json.mkObj [("composite", schema)]

private def stateJsonChecked (state : StateDecl) : Except String Json := do
  let kind ← match state.kind with
    | .cell ty => pure (Json.mkObj [("cell", toJson (typeName ty))])
    | .map kt vt => pure (Json.mkObj [("map", toJson [typeName kt, typeName vt])])
    | .tree value => do
      let encoded ← (treeJson Bool.true Bool.false value).mapError
        (s!"state '{state.name}' has no valid record schema: " ++ ·)
      pure (Json.mkObj [("tree", encoded)])
    | .merkleTree depth => pure (Json.mkObj [("merkleTree", toJson depth)])
    | .historicMerkleTree depth => pure (Json.mkObj [
        ("merkleTree", toJson depth), ("historic", toJson Bool.true)])
    | .opaqueString => pure (Json.mkObj [("opaqueString", toJson Bool.true)])
  pure (Json.mkObj ([("name", toJson state.name), ("kind", kind)] ++
    (if state.sealed then [("sealed", toJson Bool.true)] else [])))

/-- Theorems about a plan need a total function, so an invalid schema becomes an object with its
message. It has no field of a real schema, and the runtime refuses it. The compiler reports the
message through `nativePlanJsonChecked`. -/
private def schemaJsonOrInvalid : Except String Json → Json
  | .ok json => json
  | .error message => Json.mkObj [("invalidSchema", toJson message)]

private def stateJson (state : StateDecl) : Json :=
  schemaJsonOrInvalid (stateJsonChecked state)

private def constructorTypeName : ConstructorType → String
  | .scalar ty => typeName ty
  | .opaqueString => "OpaqueString"

private def constructorParameterJson (parameter : ConstructorParameter) : Except String Json := do
  let baseFields := [("name", toJson parameter.name)]
  match parameter.type with
  | .scalar ty =>
    pure (Json.mkObj (baseFields ++ [("type", toJson (typeName ty))]))
  | .opaqueString =>
    pure (Json.mkObj (baseFields ++ [("type", toJson ("OpaqueString" : String))]))
  | .aggregate environment type projections => do
    let (_, leafTypes) ← ConstructorParameterType.checkedAggregateLeafTypes environment type
    let compiled ← (Types.compileType environment type).mapError (·.message)
    let schema ← Types.schemaJson compiled
    for projection in projections do
      let some expectedType := leafTypes[projection.index]? |
        throw s!"constructor projection '{projection.name}' has an out-of-range leaf index"
      unless expectedType == projection.type do
        throw s!"constructor projection '{projection.name}' type does not match its aggregate leaf"
    pure (Json.mkObj (baseFields ++ [
      ("type", toJson ("Composite" : String)),
      ("schema", schema),
      ("projections", toJson (projections.map fun projection => Json.mkObj [
        ("name", toJson projection.name),
        ("index", toJson projection.index),
        ("type", toJson (typeName projection.type))]))]))

private def constructorValueJson : ConstructorValue → Json
  | .scalar value => Json.mkObj [
      ("kind", toJson ("scalarExpression" : String)),
      ("expression", nativeExpressionJson value)]
  | .opaqueStringParameter name => Json.mkObj [
      ("kind", toJson ("opaqueStringParameter" : String)),
      ("name", toJson name)]
  | .opaqueStringLiteral value => Json.mkObj [
      ("kind", toJson ("opaqueStringLiteral" : String)),
      ("value", toJson value)]

private def constructorMapInsertJson (insertion : ConstructorMapInsert) : Json := Json.mkObj [
  ("state", toJson insertion.state),
  ("key", match insertion.key with | .mk _ expression => nativeExpressionJson expression),
  ("value", nativeExpressionJson insertion.value)]

private def constructorCounterIncrementJson (action : ConstructorCounterIncrement) : Json :=
  Json.mkObj ([
    ("state", toJson action.state),
    ("amount", nativeExpressionJson action.amount)] ++
    action.guard.toList.map fun guard => ("guard", nativeExpressionJson guard))

private def constructorListPushJson (push : ConstructorListPush) : Json :=
  Json.mkObj ([
    ("state", toJson push.state),
    ("value", nativeExpressionJson push.value)] ++
    push.guard.toList.map fun guard => ("guard", nativeExpressionJson guard))

private def constructorSetInsertJson (insertion : ConstructorSetInsert) : Json :=
  Json.mkObj ([
    ("name", toJson insertion.name),
    ("key", match insertion.key with | .mk _ expression => nativeExpressionJson expression)] ++
    insertion.guard.toList.map fun guard => ("guard", nativeExpressionJson guard))

private def constructorStepJson (effect : Effect) : Json :=
  let named := fun (op state : String) (fields : List (String × Json)) =>
    Json.mkObj ([("op", toJson op), ("state", toJson state)] ++ fields)
  let keyed := fun (op state : String) (key : PathKey) (fields : List (String × Json)) =>
    match key with
    | .mk _ value => named op state (("key", nativeExpressionJson value) :: fields)
  let dest := fun (name : String) => [("destination", toJson name)]
  match effect with
  | .require condition => Json.mkObj [("op", toJson "require"), ("condition", nativeExpressionJson condition)]
  | .readCell state name _ | .counterRead state name [] => named "read" state (dest name)
  | .readMap state name ty _ value => keyed "lookup" state (.mk ty value) (dest name)
  | .readMember state name ty _ value => keyed "member" state (.mk ty value) (dest name)
  | .memberPath state name [key] => keyed "member" state key (dest name)
  | .setInsert state [key] => keyed "insert" state key []
  | .removePath state [key] => keyed "remove" state key []
  | .emptyMapPath state [] | .counterReset state [] => named "reset" state []
  | .counterAdjust state [] Bool.true amount => named "decrement" state [("amount", nativeExpressionJson amount)]
  | _ => Json.null

private def constructorActionJson (action : ConstructorAction) : Json :=
  match action with
  | .step effect guard => Json.mkObj ([
      ("kind", toJson "step"), ("effect", constructorStepJson effect)] ++
      guard.toList.map fun condition => ("guard", nativeExpressionJson condition))
  | .mapInsert insertion => Json.mkObj ([
      ("kind", toJson ("mapInsert" : String)),
      ("state", toJson insertion.state),
      ("key", match insertion.key with | .mk _ expression => nativeExpressionJson expression),
      ("value", nativeExpressionJson insertion.value)] ++
      insertion.guard.toList.map fun guard => ("guard", nativeExpressionJson guard))
  | .initializeNestedMap state owner => Json.mkObj [
      ("kind", toJson ("initializeNestedMap" : String)),
      ("state", toJson state),
      ("owner", match owner with | .mk _ expression => nativeExpressionJson expression)]
  | .insertNestedScalarMap state owner key valueType value => Json.mkObj [
      ("kind", toJson ("insertNestedScalarMap" : String)),
      ("state", toJson state),
      ("owner", match owner with | .mk _ expression => nativeExpressionJson expression),
      ("key", match key with | .mk _ expression => nativeExpressionJson expression),
      ("valueType", toJson (typeName valueType)),
      ("value", nativeExpressionJson value)]
  | .merkleInsert state hash index => Json.mkObj ([
      ("kind", toJson ("merkleInsert" : String)),
      ("state", toJson state), ("hash", nativeExpressionJson hash)] ++
      index.toList.map fun position => ("index", nativeExpressionJson position))
  | .counterIncrement counterAction => Json.mkObj ([
      ("kind", toJson ("counterIncrement" : String)),
      ("state", toJson counterAction.state),
      ("amount", nativeExpressionJson counterAction.amount)] ++
      counterAction.guard.toList.map fun guard => ("guard", nativeExpressionJson guard))
  | .initializeCellFromCounter state counterName => Json.mkObj [
      ("kind", toJson ("initializeCellFromCounter" : String)),
      ("state", toJson state),
      ("counter", toJson counterName)]
  | .initializeCellFromMapMember initializer => Json.mkObj [
      ("kind", toJson ("initializeCellFromMapMember" : String)),
      ("state", toJson initializer.state),
      ("map", toJson initializer.map),
      ("key", match initializer.key with | .mk _ expression => nativeExpressionJson expression)]
  | .initializeRecordCell state fields => Json.mkObj [
      ("kind", toJson ("initializeRecordCell" : String)),
      ("state", toJson state),
      ("fields", toJson (fields.map ledgerFieldExprJson))]
  | .insertRecordKeyMap insertion => Json.mkObj ([
      ("kind", toJson ("insertRecordKeyMap" : String)),
      ("state", toJson insertion.state),
      ("fields", toJson (insertion.fields.map ledgerFieldExprJson)),
      ("value", match insertion.value with
        | .scalar valueType value => Json.mkObj [
            ("kind", toJson ("scalar" : String)),
            ("valueType", toJson (typeName valueType)),
            ("expression", nativeExpressionJson value)]
        | .record _ fields => Json.mkObj [
            ("kind", toJson ("record" : String)),
            ("fields", toJson (fields.map ledgerFieldExprJson))])] ++
      insertion.guard.toList.map fun guard => ("guard", nativeExpressionJson guard))
  | .insertRecordMap state key fields guard => Json.mkObj ([
      ("kind", toJson ("insertRecordMap" : String)),
      ("state", toJson state),
      ("key", match key with | .mk _ expression => nativeExpressionJson expression),
      ("fields", toJson (fields.map ledgerFieldExprJson))] ++
      guard.toList.map fun expression => ("guard", nativeExpressionJson expression))
  | .insertRecordSet state fields guard => Json.mkObj ([
      ("kind", toJson ("insertRecordSet" : String)),
      ("state", toJson state),
      ("fields", toJson (fields.map ledgerFieldExprJson))] ++
      guard.toList.map fun expression => ("guard", nativeExpressionJson expression))
  | .pushRecordList state fields guard => Json.mkObj ([
      ("kind", toJson ("pushRecordList" : String)),
      ("state", toJson state),
      ("fields", toJson (fields.map ledgerFieldExprJson))] ++
      guard.toList.map fun expression => ("guard", nativeExpressionJson expression))

private def constructorJsonChecked (ctor : Constructor) : Except String Json := do
  let parameters ← ctor.parameters.mapM constructorParameterJson
  let witnessFields ← match ctor.witness with
    | none => pure []
    | some callback => do
      let control ← Json.parse callback.control
      unless (control.getObjVal? "mode").toOption == some (.str "native") do
        throw "constructor witness requires a native control plan"
      pure [("witness", Json.mkObj [("name", toJson callback.name),
        ("type", toJson (NativeExpression.typeName callback.type)), ("control", control)])]
  pure (Json.mkObj ([
  ("parameters", toJson parameters),
  ("initializers", toJson (ctor.initializers.map fun initializer => Json.mkObj [
    ("state", toJson initializer.state),
    ("type", toJson (constructorTypeName initializer.type)),
    ("value", constructorValueJson initializer.value)]))] ++ witnessFields ++
  (if ctor.mapInserts.isEmpty then [] else [
    ("mapInserts", toJson (ctor.mapInserts.map constructorMapInsertJson))]) ++
  (if ctor.counterIncrements.isEmpty then [] else [
    ("counterIncrements", toJson (ctor.counterIncrements.map constructorCounterIncrementJson))]) ++
  (if ctor.listPushes.isEmpty then [] else [
    ("listPushes", toJson (ctor.listPushes.map constructorListPushJson))]) ++
  (if ctor.setInserts.isEmpty then [] else [
    ("setInserts", toJson (ctor.setInserts.map constructorSetInsertJson))]) ++
  (if ctor.actions.isEmpty then [] else [
    ("actions", toJson (ctor.actions.map constructorActionJson))])))

private def constructorJson (ctor : Constructor) : Json :=
  schemaJsonOrInvalid (constructorJsonChecked ctor)

private def jsonLetParts (expression : Json) : Except String (Array Json × Json) := do
  let tag ← (← expression.getObjVal? "tag").getStr?
  let body ← expression.getObjVal? "body"
  match tag with
  | "lets" => return (← (← expression.getObjVal? "bindings").getArr?, body)
  | "let" =>
    let name ← expression.getObjVal? "name"
    let value ← expression.getObjVal? "value"
    return (#[Json.arr #[name, value]], body)
  | _ => throw "not a binding"

private def jsonBindingParts : Json → Option (String × Json)
  | .arr items =>
    if items.size != 2 then none else
      match items[0]?, items[1]? with
      | some (Json.str name), some value => some (name, value)
      | _, _ => none
  | _ => none

private def jsonStringField (expression : Json) (field : String) : Option String :=
  ((expression.getObjVal? field).toOption.bind fun value => value.getStr?.toOption)

private def jsonValueField (expression : Json) (field : String) : Option Json :=
  (expression.getObjVal? field).toOption

private def jsonArrayField (expression : Json) (field : String) : Option (Array Json) :=
  (jsonValueField expression field).bind fun value => value.getArr?.toOption

private partial def jsonFreeReferences (bound : List String) : Json → List String
  | .obj fields =>
    let expression := .obj fields
    match jsonStringField expression "tag" with
    | some "reference" =>
      match jsonStringField expression "name" with
      | some name => if bound.contains name then [] else [name]
      | none => [""]
    | some "let" =>
      match jsonStringField expression "name", jsonValueField expression "value",
          jsonValueField expression "body" with
      | some name, some value, some body =>
        jsonFreeReferences bound value ++ jsonFreeReferences (name :: bound) body
      | _, _, _ => fields.toList.flatMap (fun (_, value) => jsonFreeReferences bound value)
    | some "lets" =>
      match jsonArrayField expression "bindings", jsonValueField expression "body" with
      | some bindings, some body => Id.run do
        let mut scope := bound
        let mut references := []
        for binding in bindings do
          match jsonBindingParts binding with
          | some (name, value) =>
            references := references ++ jsonFreeReferences scope value
            scope := name :: scope
          | none => references := references ++ [""]
        return references ++ jsonFreeReferences scope body
      | _, _ => fields.toList.flatMap (fun (_, value) => jsonFreeReferences bound value)
    | _ => fields.toList.flatMap (fun (_, value) => jsonFreeReferences bound value)
  | .arr values => values.toList.flatMap (jsonFreeReferences bound)
  | _ => []

private def shareableBinding (inputNames outputNames earlierNames : List String)
    (binding : Json) : _root_.Bool :=
  match jsonBindingParts binding with
  | some (name, value) =>
    -- '$' marks compiler-generated temporaries in Noctium expressions.
    let allowedNames := inputNames ++ earlierNames
    name.startsWith "$" && !inputNames.contains name &&
      !outputNames.contains name && !earlierNames.contains name &&
      (jsonFreeReferences [] value).all fun reference =>
        !outputNames.contains reference && allowedNames.contains reference
  | none => _root_.Bool.false

private def commonSharedPrefix (outputs : List Json) (inputNames outputNames : List String) : Array Json := Id.run do
  if outputs.length < 2 then return #[]
  let some firstExpression := outputs.head? | return #[]
  let some (firstBindings, _) := (jsonLetParts firstExpression).toOption | return #[]
  let otherBindings := outputs.drop 1 |>.map fun expression =>
    ((jsonLetParts expression).toOption.map Prod.fst).getD #[]
  let mut common := #[]
  let mut earlierNames := []
  for index in List.range firstBindings.size do
    let some binding := firstBindings[index]? | break
    if otherBindings.all (fun bindings => bindings[index]? == some binding) &&
        shareableBinding inputNames outputNames earlierNames binding then
      common := common.push binding
      if let some (name, _) := jsonBindingParts binding then
        earlierNames := earlierNames ++ [name]
    else
      break
  return common

private def beginsWithBindings (bindings shared : Array Json) : _root_.Bool :=
  shared.size ≤ bindings.size && shared.toList.zipIdx.all fun (binding, index) =>
    bindings[index]? == some binding

private def wrapJsonLets (bindings : Array Json) (body : Json) : Json :=
  if bindings.isEmpty then body else if bindings.size == 1 then
    match jsonBindingParts bindings[0]! with
    | some (name, value) => Json.mkObj [
        ("tag", toJson ("let" : String)), ("name", toJson name), ("value", value), ("body", body)]
    | none => body
  else Json.mkObj [
    ("tag", toJson ("lets" : String)), ("bindings", Json.arr bindings), ("body", body)]

private def stripSharedPrefix (shared : Array Json) (expression : Json) : Json :=
  match jsonLetParts expression with
  | .ok (bindings, body) =>
    if beginsWithBindings bindings shared then
      wrapJsonLets (bindings.extract shared.size bindings.size) body
    else expression
  | .error _ => expression

private partial def markSharedConstraintLets (shared : Array Json) : Json → Json
  | .arr values => Json.arr (values.map (markSharedConstraintLets shared))
  | .obj fields =>
    let expression := Json.mkObj (fields.toList.map fun (key, value) =>
      (key, markSharedConstraintLets shared value))
    match jsonLetParts expression with
    | .ok (bindings, body) =>
      if beginsWithBindings bindings shared then
        Json.mkObj [("tag", toJson ("sharedLets" : String)),
          ("body", wrapJsonLets (bindings.extract shared.size bindings.size) body)]
      else expression
    | .error _ => expression
  | expression => expression

private def inputViewsJson (views : List CallInputView) : Json :=
  toJson (views.map fun view => Json.mkObj [
    ("name", toJson view.name),
    ("fields", toJson (view.fields.map fun (name, ty) => Json.mkObj [
      ("name", toJson name), ("type", toJson (typeName ty))]))])

private def circuitSchemaJson (name : Name) (circuit : Circuit)
    (standaloneFile : _root_.Bool := Bool.true) (inputViews : List CallInputView := []) : Json :=
  let files := if standaloneFile then [("file", toJson (name.toString ++ ".zkir"))] else []
  let views := if inputViews.isEmpty then [] else [("inputViews", inputViewsJson inputViews)]
  let outputExpressions := circuit.outputs.map fun out => nativeExpressionJson out.value
  let sharedBindings := commonSharedPrefix outputExpressions (circuit.inputs.map (·.name))
    (circuit.outputs.map (·.name))
  let outputs := (circuit.outputs.zip outputExpressions).map fun (out, expression) => Json.mkObj [
    ("name", toJson out.name), ("type", toJson (typeName out.ty)),
    ("visibility", toJson ("public" : String)),
    ("expression", if sharedBindings.isEmpty then expression
      else stripSharedPrefix sharedBindings expression)]
  Json.mkObj ([("name", toJson name.toString)] ++ files ++ [
    ("inputs", toJson (circuit.inputs.map fun input => Json.mkObj [
      ("name", toJson input.name), ("type", toJson (typeName input.ty)),
      ("visibility", toJson (if input.visibility == .«public» then "public" else "private"))])),
    ("outputs", toJson outputs)] ++ views ++
    [("sharedBindings", Json.arr sharedBindings),
    ("constraints", toJson (circuit.constraints.map fun constraint =>
      if sharedBindings.isEmpty then nativeExpressionJson constraint
      else markSharedConstraintLets sharedBindings (nativeExpressionJson constraint)))])

private def failDiagnostic (d : Diagnostic) : CommandElabM α :=
  throwError "{d.span.file}:{d.span.line}:{d.span.column}: {d.message}"

private def requireKeyGeneration (span : SourceSpan) (relation : Json) : CommandElabM Unit := do
  if let some message := Backend.KeyGeneration.refusalReason? relation then
    failDiagnostic {span, message}

/-- Rebuild module roots from their registered source constants for each
compiler inspection. Generated declarations remain convenient names for users,
but their cached values do not authorize compilation. -/
private unsafe def rebuildModuleOutputs : CommandElabM (Array (Name × ModuleBuildOutput)) := do
  let env ← getEnv
  let mut outputs := #[]
  for info in moduleBuildRegistry.getState env do
    unless env.isImportedConst info.contractName do
      outputs := outputs.push (info.contractName, ← rebuildModuleBuild info)
  return outputs

private def moduleCircuitFor (outputs : Array (Name × ModuleBuildOutput)) (name : Name) :
    Option ModuleCircuitBuildInfo :=
  outputs.toList.flatMap (·.2.circuits) |>.find? (·.declarationName == name)

private def importedModuleCircuit (env : Environment) (name : Name) : _root_.Bool :=
  match name with
  | .str (.str owner "__moduleCircuit") _ =>
    (moduleBuildRegistry.getState env).any fun info =>
      env.isImportedConst info.contractName && owner == info.contractName
  | _ => _root_.Bool.false

private def importedWitnessCircuit (env : Environment) (name : Name) : _root_.Bool :=
  (witnessRegistry.getState env).any (·.circuitName == name)

private def moduleWitnessProgramFor (outputs : Array (Name × ModuleBuildOutput))
    (info : WitnessInfo) : Option Helpers.Program := do
  let circuit ← outputs.toList.flatMap (·.2.circuits) |>.find? fun item =>
    item.source.kind == .witness && item.programName == info.sourceName &&
      item.source.outputName == info.exportName
  pure circuit.program

/-- Evaluate only definitions generated and registered by the Noctium elaborators. -/
private unsafe def registeredCircuits (moduleOutputs : Array (Name × ModuleBuildOutput))
    (contracts : Array (Name × Contract)) :
    CommandElabM (Array (Name × Circuit)) := do
  let env ← getEnv
  let referencedCircuits := contracts.toList.flatMap fun (_, contract) =>
    contract.entrypoints.map (·.circuit.name)
  let mut circuits := #[]
  for info in circuitRegistry.getState env do
    let imported := env.isImportedConst info.declName
    let selectedImportedOrdinary := imported &&
      referencedCircuits.contains info.declName.toString &&
      info.stateProgram?.isNone &&
      !importedWitnessCircuit env info.declName &&
      !importedModuleCircuit env info.declName
    if !imported || selectedImportedOrdinary then
      let moduleCircuit := moduleCircuitFor moduleOutputs info.declName
      if moduleCircuit.isNone then
        if let some (sourceName, exportName) := info.sourceProgram? then
          let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program sourceName
          match ComponentDisclosure.checkProgram program exportName with
          | .ok _ => pure ()
          | .error d => failDiagnostic d
      if let some text := info.specializationArtifact? then
        match Helpers.Specialization.parseSignatureArtifactText text with
        | .ok _ => pure ()
        | .error message => throwError "invalid generic specialization signature artifact: {message}"
      let circuit ← if info.stateProgram?.isSome then
          let some compiledEntry := contracts.toList.flatMap (·.2.entrypoints) |>.find?
            (·.circuit.name == info.declName.toString)
            | throwError "structured ledger circuit has no owning contract: {info.declName}"
          pure compiledEntry.circuit
        else match moduleCircuit with
          | some fresh => pure fresh.circuit
          | none => Evaluation.evalComplete Circuit ``Circuit info.declName
      match circuit.validate sourceCapabilities with
      | .error d => failDiagnostic d
      | .ok _ =>
        if selectedImportedOrdinary then
          unless circuit.name == info.declName.toString do
            throwError "registered circuit identity does not match declaration '{info.declName}'"
        match Disclosure.circuit circuit with
        | .error d => failDiagnostic d
        | .ok _ => circuits := circuits.push (info.declName, circuit)
  return circuits

private unsafe def registeredContracts (moduleOutputs : Array (Name × ModuleBuildOutput))
    (rewrites : Backend.Zkir.Rewrites) :
    CommandElabM (Array (Name × Contract) × Array (Name × String × Witness.Compiled)) := do
  let env ← getEnv
  let mut contracts : Array (Name × Contract) := #[]
  let mut hosted : Array (Name × String × Witness.Compiled) := #[]
  for name in contractRegistry.getState env do
    unless env.isImportedConst name do
      let contract ← match moduleOutputs.toList.find? (·.1 == name) with
        | some (_, rebuilt) => pure rebuilt.contract
        | none => Evaluation.evalComplete Contract ``Contract name
      let mut entries : List Entrypoint := []
      for compiledEntry in contract.entrypoints do
        let source := (circuitRegistry.getState env).find? fun info =>
          info.declName.toString == compiledEntry.circuit.name && info.stateProgram?.isSome
        let rebuilt : Entrypoint × Option Witness.Compiled ← match source with
          | some {stateProgram? := some (sourceName, exportName), stateNominalUIntCells, stateNominalFieldCells, stateNominalUIntMaps, stateNominalFieldMapKeys, stateNominalFieldMapValues, ..} => do
            let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program sourceName
            let program := program.withNominalUIntState stateNominalUIntCells stateNominalUIntMaps
            let nominalFieldCells := stateNominalFieldCells.map fun (storage, nominal) =>
              (storage, nominal.name)
            let program := program.withNominalFieldState nominalFieldCells
            let program := program.withNominalFieldMapKeys stateNominalFieldMapKeys
            let program := program.withNominalFieldMapValues stateNominalFieldMapValues
            let (fresh, hostWitness) ← match Witness.compileStateEntrypointWithWitness program exportName
                contract.state compiledEntry.circuit.name rewrites with
              | .ok value => pure value
              | .error d => failDiagnostic d
            let namedCircuit := {fresh.circuit with name := compiledEntry.circuit.name}
            pure ({fresh with name := compiledEntry.name, circuit := namedCircuit}, hostWitness)
          | _ => pure (compiledEntry, none)
        let (rebuiltEntry, hostWitness) := rebuilt
        if let some compiled := hostWitness then
          hosted := hosted.push (name, rebuiltEntry.name, compiled)
        entries := entries ++ [rebuiltEntry]
      let contract := {contract with entrypoints := entries}
      match contract.validate sourceCapabilities with
      | .error d => failDiagnostic d
      | .ok _ =>
        match Disclosure.contract contract with
        | .error d => failDiagnostic d
        | .ok _ => contracts := contracts.push (name, contract)
  return (contracts, hosted)

private def artifactName (name : Name) : String := name.toString

private def validateArtifactStem (text : String) : CommandElabM Unit := do
  if text.contains '/' || text.contains '\\' || (text.splitOn "..").length > 1 then
    throwError "declaration name is not a safe artifact filename: {text}"

private def validateArtifactName (name : Name) : CommandElabM Unit :=
  validateArtifactStem (artifactName name)

private def nativeCircuitFile (contract : Name) (ep : Entrypoint) : String :=
  artifactName contract ++ "." ++ ep.name ++ ".zkir"

private def nativePlanFile (contract : Name) (ep : Entrypoint) : String :=
  artifactName contract ++ "." ++ ep.name ++ ".impact.json"

private def returnViewsJsonChecked (views : List ReturnView) : Except String Json := do
  let encoded ← views.toArray.mapM fun view => do
    let schema : Except String Json := do
      let compiled ← (Types.compileType view.environment view.type Types.defaultLimits).mapError
        fun diagnostic => diagnostic.message
      Types.schemaJson compiled
    let schema ← schema.mapError (s!"return '{view.name}' has no valid schema: " ++ ·)
    let nominalUIntFields := view.nominalUIntFields.map fun field => Json.mkObj [
      ("path", toJson field.path),
      ("name", toJson field.nominalUInt.name),
      ("maximum", toJson (toString field.nominalUInt.maximum))]
    let nominalFields := if nominalUIntFields.isEmpty then [] else [
      ("nominalUIntFields", toJson nominalUIntFields)]
    let packedBytesFields := view.packedBytesFields.map fun field => Json.mkObj [
      ("leafOffset", toJson field.leafOffset),
      ("byteLength", toJson field.byteLength),
      ("fields", toJson field.fields),
      ("chunkWidths", toJson field.chunkWidths)]
    let packedFields := if packedBytesFields.isEmpty then [] else [
      ("packedBytesFields", toJson packedBytesFields)]
    pure (Json.mkObj ([
      ("name", toJson view.name),
      ("schema", schema),
      ("fields", toJson view.fields)] ++ nominalFields ++ packedFields))
  pure (Json.arr encoded)

private def returnViewsJson (views : List ReturnView) : Json :=
  schemaJsonOrInvalid (returnViewsJsonChecked views)

/-- The scheduled operation payload written to the native Impact plan. -/
abbrev nativeOperationJson := operationJson

/-- Inspect only compiler-produced type schemas, never contract names or source text. -/
private partial def typeSchemaUsesOpaqueBytes : Json → _root_.Bool
  | .str name => name == "OpaqueBytes"
  | .arr items => items.toList.any typeSchemaUsesOpaqueBytes
  | .obj fields => fields.toList.any (typeSchemaUsesOpaqueBytes ∘ Prod.snd)
  | _ => _root_.Bool.false

private def binaryKeySchema (schema : Json) : _root_.Bool := Id.run do
  let mut current := (schema.getObjVal? "tree").toOption.getD schema
  for _ in [:16] do
    if let .ok key := current.getObjVal? "set" then return typeSchemaUsesOpaqueBytes key
    let .ok (.arr parts) := current.getObjVal? "map" | return _root_.Bool.false
    let [key, value] := parts.toList | return _root_.Bool.false
    if typeSchemaUsesOpaqueBytes key then return _root_.Bool.true
    current := value
  return _root_.Bool.false

private def returnViewUsesOpaqueBytes (view : ReturnView) : _root_.Bool :=
  match Types.compileType view.environment view.type Types.defaultLimits with
  | .ok compiled => (Types.schemaJson compiled).toOption.any typeSchemaUsesOpaqueBytes
  | .error _ => _root_.Bool.false

/-- Encode operations in plan order with the guard at each matching index. -/
def nativeOperationsJson (plan : Backend.Impact.Plan) : Json :=
  toJson (plan.operations.zipIdx.map fun (operation, index) =>
    nativeOperationJson (plan.activityGuards[index]?.getD none) operation)

private def continuationJson (site : CallContinuation) : Json :=
  let field := fun (name : String) (ty : Ty) =>
    Json.mkObj [("name", toJson name), ("type", toJson (typeName ty))]
  let layout := Json.mkObj [
    ("interface", toJson site.interfaceName), ("method", toJson site.method),
    ("parameters", toJson (site.arguments.map fun arg => field arg.name arg.ty)),
    ("returns", toJson (site.results.map fun (name, ty) => field name ty))]
  Json.mkObj [
    ("id", toJson site.index),
    ("span", Json.mkObj [("file", toJson site.span.file), ("line", toJson site.span.line),
      ("column", toJson site.span.column)]),
    ("guard", nativeExpressionJson (site.guard.getD (.bool Bool.true))),
    ("target", nativeExpressionJson site.target),
    ("layout", layout),
    ("interfaceDigest", toJson (EntryPointHash.sha256Hex layout.compress.toUTF8)),
    ("arguments", toJson (site.arguments.map fun arg => nativeExpressionJson arg.value)),
    ("opening", toJson site.opening), ("wires", toJson site.wires)]

/-- The exact symbolic plan tree written by the compiler. This pure function
also gives proof modules a kernel-visible artifact boundary. -/
def nativePlanJson (profile : TargetProfile) (contractName : Name)
    (state : List StateDecl) (ctor : Option Constructor)
    (ep : Entrypoint) (plan : Backend.Impact.Plan)
    (standaloneFile : _root_.Bool := Bool.true) (inputViews : List CallInputView := []) :
    Json := Id.run do
  let publicReadCount := Backend.Impact.publicInputReadCount ep.circuit.inputs
  let reads := plan.reads.zipIdx.map fun (indexedRead : Backend.Impact.Read × Nat) =>
    let item := indexedRead.1
    let index := indexedRead.2
    let projections : List (String × Json) := if index < publicReadCount then [] else match item.ty with
      | .bytes _ | .jubjubPoint => [("projections", toJson ((Backend.Impact.Read.bindings item).map fun (binding : String × Ty) => Json.mkObj [
          ("name", toJson binding.1), ("type", toJson (typeName binding.2))]))]
      | _ => []
    Json.mkObj ([
      ("name", toJson item.name),
      ("type", toJson (if item.schema.isSome then "Composite" else typeName item.ty))] ++
      (match item.schema with
        | none => []
        | some schema => [
            ("components", toJson (item.components.map fun (name, ty) => Json.mkObj [
              ("name", toJson name), ("type", toJson (typeName ty))])),
            ("schema", schema)]) ++ projections ++
      (match item.guard with
        | none => []
        | some guard => [("guard", nativeExpressionJson guard)]))
  let targetPlanFields := [("target", toJson profile.name), ("targetProfile", toJson profile)]
  let returnFields := if ep.returns.isEmpty then [] else [
    ("returns", toJson (ep.returns.map fun returned => Json.mkObj [
      ("name", toJson returned.name), ("type", toJson (typeName returned.ty)),
      ("visibility", toJson ("public" : String)),
      ("expression", nativeExpressionJson returned.value)]))]
  let returnViewFields := if ep.returnViews.isEmpty then [] else [
    ("returnViews", returnViewsJson ep.returnViews)]
  let callInputFields := if ep.callInputs.isEmpty then [] else [
    ("callInputs", toJson ep.callInputs)]
  let constructorFields := match ctor with
    | none => []
    | some value => [("constructor", constructorJson value)]
  let circuit := circuitSchemaJson ep.circuit.name.toName ep.circuit standaloneFile inputViews
  let schemaVersion : Nat := 2
  let opaqueBytesUsed :=
    (state.map stateJson).any (fun declaration =>
      (declaration.getObjVal? "kind").toOption.any typeSchemaUsesOpaqueBytes) ||
    ep.circuit.inputs.any (fun input => input.ty == .opaqueBytes) ||
    ep.circuit.outputs.any (fun result => result.ty == .opaqueBytes) ||
    plan.reads.any (fun item => item.ty == .opaqueBytes ||
      item.schema.any typeSchemaUsesOpaqueBytes) ||
    ep.returns.any (fun result => result.ty == .opaqueBytes) ||
    ep.returnViews.any returnViewUsesOpaqueBytes
  let binaryKeys := state.any fun decl =>
    ((stateJson decl).getObjVal? "kind").toOption.any binaryKeySchema
  let codecFields := if opaqueBytesUsed then
    [("opaqueBytesCodec", toJson (if binaryKeys then "compact-key-v1" else "suffix-01-v1"))] else []
  return Json.mkObj ([
    ("schemaVersion", toJson schemaVersion)] ++ (if ep.continuations.isEmpty then [] else [("continuations", toJson (ep.continuations.map continuationJson))]) ++ targetPlanFields ++ codecFields ++ [
    ("contractName", toJson contractName.toString),
    ("entrypoint", toJson ep.name), ("nativeCircuitFile", toJson (nativeCircuitFile contractName ep)),
    ("stateLayout", StateLayout.json), ("state", toJson (state.map stateJson)),
    ("circuit", circuit),
    ("operations", nativeOperationsJson plan),
    ] ++ constructorFields ++ callInputFields ++ returnFields ++ returnViewFields ++ [
    ("reads", toJson reads),
    ("guards", toJson (plan.guards.map nativeExpressionJson))])

private def withPriorState (migration : Migration) : Json → Json
  | .obj fields => .obj (fields.insert "priorState" (toJson (migration.priorState.map stateJson)))
  | plan => plan

private def migrationUnit (migration : Migration) : Contract where
  name := migration.name
  state := migration.nextState
  entrypoints := [migration.entrypoint]
  span := migration.span

private def checkContinuations (ep : Entrypoint) : Except String Unit := do
  if ep.continuations.isEmpty then return
  let claims := ep.effects.zipIdx.filter fun (effect, _) =>
    match effect with
    | .claimContractCall .. => Bool.true
    | _ => Bool.false
  unless claims.length == ep.continuations.length do
    throw "each typed call requires one claim"
  for site in ep.continuations, (effect, index) in claims do
    unless site.index == index && effectJson site.claim == effectJson effect &&
        site.guard.map nativeExpressionJson == (ep.effectGuardAt index).map nativeExpressionJson do
      throw "typed call does not match its ordered guarded claim"
    unless site.results.length == site.wires.length && site.wires.length ≤ 1 do
      throw "typed call result layout does not match its wires"
  let hidden := CallContinuation.privateInputs ep.continuations
  let suffix := ep.circuit.inputs.drop (ep.circuit.inputs.length - hidden.length)
  let layout := fun (input : Input) => (input.name, input.ty, input.visibility)
  unless suffix.map layout == hidden.map layout &&
      hidden.all (fun input => !ep.callInputs.contains input.name) do
    throw "typed call inputs must form a private ordered suffix"

/-- Return the plan JSON only after checking constructor, state and return schemas. -/
def nativePlanJsonChecked (profile : TargetProfile) (contractName : Name)
    (state : List StateDecl) (ctor : Option Constructor)
    (ep : Entrypoint) (plan : Backend.Impact.Plan)
    (standaloneFile : _root_.Bool := Bool.true)
    (inputViews : List CallInputView := []) : Except String Json := do
  checkContinuations ep
  match ctor with
  | none => pure ()
  | some value => discard (constructorJsonChecked value)
  let limit := Backend.Impact.rootSegmentLength - 1
  let needsMarkerCheck := state.length > limit
  for declaration in state do
    let encoded ← stateJsonChecked declaration
    if needsMarkerCheck && (encoded.getObjVal? "kind").toOption.any typeSchemaUsesOpaqueBytes then
      throw s!"a contract storing OpaqueBytes has at most {limit} ledger fields"
  discard (returnViewsJsonChecked ep.returnViews)
  pure (nativePlanJson profile contractName state ctor ep plan standaloneFile inputViews)

theorem nativePlanJson_operations (profile : TargetProfile) (contractName : Name)
    (state : List StateDecl) (ctor : Option Constructor)
    (ep : Entrypoint) (plan : Backend.Impact.Plan) (standaloneFile : _root_.Bool)
    (inputViews : List CallInputView := []) :
    (nativePlanJson profile contractName state ctor ep plan standaloneFile inputViews).getObjVal?
      "operations" = .ok (nativeOperationsJson plan) := by
  unfold nativePlanJson
  change (Json.mkObj _).getObjVal? _ = _
  simp only [Json.mkObj, Json.getObjVal?, Std.TreeMap.Raw.get?_eq_getElem?,
    Std.TreeMap.Raw.ofList_eq_insertMany_empty,
    Std.TreeMap.Raw.getElem?_insertMany_list
      (t := (∅ : Std.TreeMap.Raw String Json compare)) Std.TreeMap.Raw.WF.empty,
    List.findSomeRev?_eq_findSome?_reverse, List.reverse_append, List.findSome?_append]
  cases ctor <;>
    by_cases sites : ep.continuations.isEmpty <;>
    by_cases inputs : ep.callInputs.isEmpty <;>
    by_cases returns : ep.returns.isEmpty <;>
    by_cases views : ep.returnViews.isEmpty <;>
    simp [sites, inputs, returns, views, List.reverse_cons] <;> rfl

private unsafe def inspectWithModules (moduleOutputs : Array (Name × ModuleBuildOutput))
    (rewrites : Backend.Zkir.Rewrites := .disabled) :
    CommandElabM (Array (Name × Circuit) × Array (Name × Contract) × Array (Name × Migration) ×
      Array (Name × String × Witness.Compiled)) := do
  if (← get).messages.hasErrors then
    throwError "cannot export Noctium artifacts after source elaboration errors"
  let (contracts, hosted) ← registeredContracts moduleOutputs rewrites
  let circuits ← registeredCircuits moduleOutputs contracts
  let sourceEnv ← getEnv
  let controls := (controlRegistry.getState sourceEnv).filter (!sourceEnv.isImportedConst ·)
  let mut migrations := #[]
  for name in migrationRegistry.getState sourceEnv do
    unless sourceEnv.isImportedConst name do
      let migration ← Evaluation.evalComplete Migration ``Migration name
      match migration.validate sourceCapabilities with
      | .error diagnostic => failDiagnostic diagnostic
      | .ok _ => migrations := migrations.push (name, migration)
  if circuits.isEmpty && controls.isEmpty && migrations.isEmpty then
    throwError "source contains no Noctium circuit declarations"
  for (name, _) in migrations do validateArtifactName name
  for name in controls do validateArtifactName name
  for (name, _) in circuits do validateArtifactName name
  for (name, contract) in contracts do
    validateArtifactName name
    for ep in contract.entrypoints do
      validateArtifactStem ep.name
      unless circuits.any (fun (_, circuit) => circuit.name == ep.circuit.name) do
        throwError "contract entrypoint references imported circuit '{ep.circuit.name}'; include its source declaration in this compilation unit"
  return (circuits, contracts, migrations, hosted)

private unsafe def inspect : CommandElabM String := do
  let moduleOutputs ← rebuildModuleOutputs
  let (circuits, contracts, migrations, _) ← inspectWithModules moduleOutputs
  let counted := s!"checked {circuits.size} circuit(s), {contracts.size} contract(s)"
  return if migrations.isEmpty then counted else s!"{counted}, {migrations.size} migration(s)"

elab "#noctium_check" : command => do
  let checked ← unsafe inspect
  logInfo m!"{checked}; target integration unqualified"

private def checkRequiredTarget (profile : TargetProfile) : CommandElabM Unit := do
  checkSourceApiRequirements (← getEnv)
  let required := noctium.requiredTarget.get (← getOptions)
  unless required.isEmpty do
    unless required == TargetProfile.current.name do
      throwError "unknown Noctium source target requirement '{required}', \
        expected '{TargetProfile.current.name}'"
  for requirement in sourceTargetRequirements (← getEnv) do
    unless requirement.profileName == profile.name do
      throwError "Noctium module '{requirement.moduleName}' requires target '{requirement.profileName}', selected '{profile.name}'"

private unsafe def checkTarget (profile : TargetProfile) : CommandElabM Unit := do
  checkRequiredTarget profile
  let checked ← unsafe inspect
  logInfo m!"{checked}; target {profile.name} ({profile.qualification})"

private def parseTargetProfile (source : String) : CommandElabM TargetProfile := do
  match TargetProfile.parse source with
  | .ok profile => pure profile
  | .error message => throwError "invalid target profile: {message}"

elab "#noctium_check_target" profileJson:str : command => do
  if ← hasFailedDeclaration then return
  let profile ← parseTargetProfile profileJson.getString
  unsafe checkTarget profile

/-- Reject an unsupported target before writing the selected artifacts. -/
private def compileArtifacts (directory : String) (profile : TargetProfile)
    (displayDirectory : String := directory) (roles : List ArtifactRole := [])
    (rustBindings dedupRangeChecks : _root_.Bool := Bool.false)
    (ledgerReadBound : String := "") (typescriptBindings : _root_.Bool := Bool.false) : CommandElabM Unit := do
  checkRequiredTarget profile
  if !ledgerReadBound.isEmpty then
    if dedupRangeChecks then
      throwError "--ledger-read-bound and --dedup-range-checks require separate builds"
  let rewrites : Backend.Zkir.Rewrites :=
    if dedupRangeChecks then .includingComparisons
    else if ledgerReadBound.isEmpty then .rangeAndAssertions
    else .disabled
  let moduleOutputs ← unsafe rebuildModuleOutputs
  let (circuits, contracts, migrations, hosted) ← unsafe inspectWithModules moduleOutputs rewrites
  if typescriptBindings && !migrations.isEmpty then
    throwError "a migration has no TypeScript binding; the layout migration host runs it"
  let migrationNamed := fun name => (migrations.find? (·.1 == name)).map (·.2)
  let contracts := contracts ++ migrations.map fun (name, step) => (name, migrationUnit step)
  let emit := fun role => roles.isEmpty || roles.contains role
  let contracts := if emit .ledger then contracts else #[]
  let entryCircuits := contracts.toList.flatMap fun (_, contract) => contract.entrypoints.map (·.circuit.name)
  -- Lower and validate the requested products before publishing files.
  let mut lowered : Array (ArtifactRole × String × String) := #[]
  let mut ledgerReadAssumptions : Std.HashMap String Json := {}
  let sourceEnv ← getEnv
  let circuitInfos := circuitRegistry.getState sourceEnv
  let controls := if emit .control then
    (controlRegistry.getState sourceEnv).filter (!sourceEnv.isImportedConst ·) else #[]
  let witnesses := (witnessRegistry.getState sourceEnv).filter (!sourceEnv.isImportedConst ·.circuitName)
  let mut witnessMetadata : Array Json := #[]
  let mut standaloneWitnesses : Array (String × Witness.Compiled) := #[]
  for name in controls do
    validateArtifactName name
    let plan ← unsafe Evaluation.evalComplete Json ``Lean.Json name
    lowered := lowered.push (.control, artifactName name ++ ".control.json", plan.pretty)
  for (name, circuit) in (if emit .standalone then circuits else #[]) do
    match Backend.Zkir.lowerCircuit circuit rewrites with
    | .error d => failDiagnostic d
    | .ok json =>
      requireKeyGeneration circuit.span json
      lowered := lowered.push (.standalone, artifactName name ++ ".zkir", json.pretty)
  for (name, _) in (if emit .specialization then circuits else #[]) do
    let some info := circuitRegistry.getState (← getEnv) |>.find? (·.declName == name)
      | throwError "missing circuit registry entry for '{name}'"
    if let some fresh := moduleCircuitFor moduleOutputs name then
      lowered := lowered.push (.specialization, artifactName name ++ ".specialization.json",
        (Lean.toJson fresh.signatureArtifact).pretty)
    else if let some text := info.specializationArtifact? then
      let artifact ← match Helpers.Specialization.parseSignatureArtifactText text with
        | .ok artifact => pure artifact
        | .error message => throwError "invalid generic specialization signature artifact: {message}"
      lowered := lowered.push (.specialization, artifactName name ++ ".specialization.json", (Lean.toJson artifact).pretty)
  for info in witnesses do
    let witnessPrefix := artifactName info.circuitName
    if emit .witness && (emit .standalone || entryCircuits.contains info.circuitName.toString) then
      let moduleProgram := moduleWitnessProgramFor moduleOutputs info
      -- Ledger-only bindings replace the standalone relation with the checked ledger relation.
      let cached := if moduleProgram.isNone && !(rewrites != .disabled && emit .standalone) then
        (checkedWitnesses.getState sourceEnv).find? info.circuitName
        else none
      let compiled ← match cached with
        | some value => pure value
        | none => do
          let program ← match moduleProgram with
            | some fresh => pure fresh
            | none =>
              unsafe Evaluation.evalComplete Helpers.Program ``Helpers.Program info.sourceName
          match Witness.compile program info.exportName info.circuitName.toString info.outputName rewrites with
          | .ok value => pure value
          | .error diagnostic => failDiagnostic diagnostic
      standaloneWitnesses := standaloneWitnesses.push (info.circuitName.toString, compiled)
      if emit .standalone then
        lowered := lowered.push (.witness, witnessPrefix ++ ".witness.json", compiled.binding.compress)
        lowered := lowered.push (.witness, witnessPrefix ++ ".witness.control.json", compiled.plan.pretty)
        witnessMetadata := witnessMetadata.push (Json.mkObj [("circuit", toJson info.circuitName.toString),
          ("bindingFile", toJson (witnessPrefix ++ ".witness.json")), ("controlFile", toJson (witnessPrefix ++ ".witness.control.json")),
          ("target", toJson ("standalone" : String)), ("nativeWitnessQualified", toJson Bool.false)])
    if emit .observations then
      if let some text := info.observationArtifact? then
        let observation ← match Json.parse text with
          | .ok value => pure value
          | .error message => throwError "invalid source observation artifact: {message}"
        lowered := lowered.push (.observations, witnessPrefix ++ ".observations.json", observation.pretty)
  for (name, contract) in contracts do
    for ep in contract.entrypoints do
      let ep := Passes.pruneEntrypoint ep
      if !(emit .witness) && witnesses.any (·.circuitName.toString == ep.circuit.name) then
        throwError "ledger entrypoint '{name}.{ep.name}' requires --emit witness"
      let (plan, json) ← if let some migration := migrationNamed name then
        match migration.lower rewrites with
        | .error diagnostic => failDiagnostic diagnostic
        | .ok artifacts => pure artifacts
      else if !ledgerReadBound.isEmpty && s!"{name}.{ep.name}" == ledgerReadBound then do
        let reads := ep.effects.zipIdx.filterMap fun (effect, index) =>
          match effect with
          | .readCell stateName destination (.uint maximum) =>
            if maximum == 2 ^ 128 - 1 && (ep.effectGuardAt index).isNone then
              some (some stateName, destination) else none
          | .readRecordMapComposite _ destination _ _ _ _ => some (none, destination)
          | _ => none
        let [(sourceCell, destination)] := reads
          | throwError "--ledger-read-bound requires one eligible UInt128 cell or fixed-byte record Map read in '{ledgerReadBound}'"
        let (plan, relation, assumption) ← match sourceCell with
          | some stateName =>
            match Backend.LedgerReadOptimization.lower contract ep.name stateName destination with
            | .error reason => throwError "ledger-bound lowering for '{ledgerReadBound}': {reason}"
            | .ok optimized => pure (optimized.plan, optimized.optimized, Json.mkObj [
                ("input", toJson optimized.proofInput), ("stateCell", toJson stateName),
                ("encoding", toJson ("Bytes(16)" : String))])
          | none =>
            match Backend.LedgerReadOptimization.lowerRecordMap contract ep.name destination with
            | .error reason => throwError "ledger-bound lowering for '{ledgerReadBound}': {reason}"
            | .ok optimized =>
              let certificate := optimized.certificate
              pure (optimized.plan, optimized.optimized, Json.mkObj [
                ("stateMap", toJson certificate.stateName),
                ("destination", toJson certificate.destination),
                ("popeqGroup", toJson certificate.popeqGroup),
                ("fieldWidths", toJson certificate.fieldWidths),
                ("chunks", toJson (certificate.chunks.map fun (input, bits) => Json.mkObj [
                  ("input", toJson input), ("bits", toJson bits)]))])
        ledgerReadAssumptions := ledgerReadAssumptions.insert (nativeCircuitFile name ep) assumption
        pure (plan, relation)
      else
        match Backend.Zkir.lowerPrunedEntrypoint contract.state ep rewrites with
        | .error d => failDiagnostic d
        | .ok artifacts => pure artifacts
      requireKeyGeneration ep.circuit.span json
      lowered := lowered.push (.ledger, nativeCircuitFile name ep, json.pretty)
      let compiledWitness? ← if let some (_, compiled) :=
          standaloneWitnesses.find? (fun (circuitName, _) => circuitName == ep.circuit.name) then
          pure (some compiled)
        else if let some (_, _, compiled) := hosted.find? (fun (owner, entrypoint, _) =>
            owner == name && entrypoint == ep.name) then do
          unless emit .witness do
            throwError "ledger entrypoint '{name}.{ep.name}' requires --emit witness"
          pure (some compiled)
        else pure none
      if let some compiled := compiledWitness? then
        let compiled ← match Witness.bindEntrypoint compiled json name.toString ep.name
            (nativeCircuitFile name ep) profile.name
            ((plan.reads.drop (Backend.Impact.publicInputReadCount ep.circuit.inputs)).flatMap (·.bindings))
            ep.callInputs with
          | .ok value => pure value
          | .error diagnostic => failDiagnostic diagnostic
        let witnessPrefix := artifactName name ++ "." ++ ep.name
        lowered := lowered.push (.witness, witnessPrefix ++ ".witness.json", compiled.binding.compress)
        lowered := lowered.push (.witness, witnessPrefix ++ ".witness.control.json", compiled.plan.pretty)
        if rustBindings then
          let code ← match RustBinding.generate (witnessPrefix ++ ".witness.control.json") compiled.binding with
            | .ok value => pure value
            | .error message => throwError "invalid Rust witness interface: {message}"
          lowered := lowered.push (.rustBinding, "bindings/rust/" ++ witnessPrefix ++ ".rs", code)
        witnessMetadata := witnessMetadata.push (Json.mkObj [("circuit", toJson ep.circuit.name),
          ("bindingFile", toJson (witnessPrefix ++ ".witness.json")), ("controlFile", toJson (witnessPrefix ++ ".witness.control.json")),
          ("target", toJson ("entrypoint" : String)), ("contract", toJson name.toString),
          ("entrypoint", toJson ep.name), ("nativeWitnessQualified", toJson Bool.false)])
      let info := circuitInfos.find? fun info =>
        info.declName.toString == ep.circuit.name && info.witnessCallArguments?.isNone
      let inputViews := (info.map CircuitInfo.aggregateInputs).getD []
      let planJson ← match nativePlanJsonChecked profile name contract.state contract.constructor ep plan
          (emit .standalone) inputViews with
        | .ok value => pure value
        | .error message => throwError "invalid native plan metadata: {message}"
      let planJson := match migrationNamed name with
        | some migration => withPriorState migration planJson
        | none => planJson
      unless PlanFields.listed planJson do
        throwError "the plan of {name}.{ep.name} has other fields than Noctium.PlanFields lists. \
          Proof readers that call currentPlan accept a new field of PlanFields.always unseen, so \
          decide in each of them what the field means"
      if typescriptBindings then
        let code ← match TypeScriptBinding.generate profile.name planJson (compiledWitness?.map (·.plan)) with
          | .ok value => pure value
          | .error message => throwError "invalid TypeScript interface for {name}.{ep.name}: {message}"
        let moduleFile := "bindings/typescript/" ++ artifactName name ++ "." ++ ep.name ++ ".ts"
        lowered := lowered.push (.typescriptBinding, moduleFile, code)
      let file := nativePlanFile name ep
      let content := if emit .standalone then planJson.pretty else planJson.compress
      lowered := lowered.push (.ledger, file, content)
  if !ledgerReadBound.isEmpty && ledgerReadAssumptions.isEmpty then
    throwError "no emitted ledger entrypoint matches '{ledgerReadBound}'"
  if lowered.isEmpty then throwError "source has no artifacts for the selected roles"
  if typescriptBindings && !(lowered.any (·.1 == .typescriptBinding)) then
    throwError "--bindings typescript requires a ledger entrypoint"
  if rustBindings && !(lowered.any (·.1 == .rustBinding)) then
    throwError "--bindings rust requires a ledger entrypoint with a host witness"
  let ordered := lowered.toList.mergeSort fun left right =>
    if left.2.1 == right.2.1 then decide (left.1.label < right.1.label)
    else decide (left.2.1 < right.2.1)
  let mut previous : Option (String × ArtifactRole) := none
  for (role, file, _) in ordered do
    if let some (previousFile, previousRole) := previous then
      if previousFile == file then
        throwError "generated artifact filenames collide: '{file}' ({previousRole.label} and {role.label}); rename the circuit or contract entrypoint"
    previous := some (file, role)
  let fileText := fun (content : String) => content ++ "\n"
  let fileDigest? := fun (file : String) =>
    (lowered.find? (·.2.1 == file)).map fun (_, _, content) =>
      EntryPointHash.sha256Hex (fileText content).toUTF8
  let assertions := assertionRegistry.getState (← getEnv)
  let diagnostics := fun (name : Name) (operation : Option String) =>
    match assertions.find? (fun row => row.1 == name && row.2.1 == operation) with
    | none => []
    | some (_, _, rows) => rows
  let diagnosticFields := fun (rows : List Json) =>
    if rows.isEmpty then [] else [("assertionDiagnostics", toJson rows)]
  let contractMetadata ← contracts.mapM fun (name, contract) => do
    let entrypoints ← contract.entrypoints.mapM fun ep => do
      let baseFields : List (String × Json) := [
        ("name", toJson ep.name), ("circuit", toJson ep.circuit.name),
        ("nativeCircuitFile", toJson (nativeCircuitFile name ep)),
        ("nativePlanFile", toJson (nativePlanFile name ep)),
        ("nativeCircuitQualified", toJson Bool.false),
        ("effects", toJson (ep.effects.zipIdx.map fun (effect, index) =>
          guardedEffectJson (ep.effectGuards[index]?.getD none) effect))]
      let callInputFields : List (String × Json) := if ep.callInputs.isEmpty then [] else [
        ("callInputs", toJson ep.callInputs)]
      let callInputViewFields := if ep.callInputViews.isEmpty then [] else [
        ("callInputViews", inputViewsJson ep.callInputViews)]
      let returnFields : List (String × Json) := if ep.returns.isEmpty then [] else [
        ("returns", toJson (ep.returns.map fun returned => Json.mkObj [
          ("name", toJson returned.name), ("type", toJson (typeName returned.ty)),
          ("visibility", toJson ("public" : String)),
          ("expression", nativeExpressionJson returned.value)]))]
      let returnViews ← ofExcept (returnViewsJsonChecked ep.returnViews)
      let returnViewFields : List (String × Json) := if ep.returnViews.isEmpty then [] else [
        ("returnViews", returnViews)]
      let some planDigest := fileDigest? (nativePlanFile name ep)
        | throwError "no digest for the plan of entrypoint '{ep.name}'"
      let some circuitDigest := fileDigest? (nativeCircuitFile name ep)
        | throwError "no digest for the circuit of entrypoint '{ep.name}'"
      let digestFields : List (String × Json) := [
        ("nativePlanSha256", toJson planDigest), ("nativeCircuitSha256", toJson circuitDigest)]
      let boundFields := (ledgerReadAssumptions[nativeCircuitFile name ep]?).toList.map
        fun assumption => ("ledgerReadBound", assumption)
      let checks := diagnostics ep.circuit.name.toName none ++ diagnostics name (some ep.name)
      pure (Json.mkObj (baseFields ++ diagnosticFields checks ++ digestFields ++ boundFields ++ callInputFields ++
        callInputViewFields ++ returnFields ++ returnViewFields))
    let constructorFields ← match contract.constructor with
      | none => pure []
      | some ctor => do
        let encoded ← match constructorJsonChecked ctor with
          | .ok value => pure value
          | .error message => throwError "invalid constructor metadata: {message}"
        pure [("constructor", encoded)]
    let state ← ofExcept (contract.state.mapM stateJsonChecked)
    let priorFields ← match migrationNamed name with
      | none => pure []
      | some migration => do
        pure [("priorState", toJson (← ofExcept (migration.priorState.mapM stateJsonChecked)))]
    pure (Json.mkObj ([
      ("name", toJson name.toString),
      ("state", toJson state),
      ("entrypoints", toJson entrypoints)] ++ constructorFields ++ priorFields))
  let controlFields := if controls.isEmpty then [] else [
    ("hostControlPlans", toJson (controls.toList.map fun name => Json.mkObj [
      ("name", toJson name.toString), ("file", toJson (artifactName name ++ ".control.json")),
      ("nativeGuardQualified", toJson Bool.false)]))]
  let witnessFields := if witnessMetadata.isEmpty then [] else [("hostWitnessPlans", Json.arr witnessMetadata)]
  let selectedRoles := ArtifactRole.selectable.filter emit ++
    (if rustBindings then [.rustBinding] else []) ++
    (if typescriptBindings then [.typescriptBinding] else [])
  let inventory := [("artifacts", Json.arr (lowered.map fun (role, file, content) =>
    Json.mkObj ([("role", toJson role.label), ("file", toJson file)] ++
      if role == .typescriptBinding then
        [("abiVersion", toJson (1 : Nat)), ("sha256", toJson (EntryPointHash.sha256Hex (content ++ "\n").toUTF8))]
      else if role == .rustBinding then
        [("sha256", toJson (EntryPointHash.sha256Hex (content ++ "\n").toUTF8))]
      else [])))]
  let circuitSchemas := (if emit .standalone then circuits else #[]).map fun (name, circuit) =>
    let info := circuitInfos.find? (fun (info : CircuitInfo) => info.declName == name)
    let views := (info.map CircuitInfo.aggregateInputs).getD []
    let schema := circuitSchemaJson name circuit (inputViews := views)
    (diagnosticFields (diagnostics name none)).foldl (fun (json : Json) (key, value) => json.setObjVal! key value) schema
  let metadata := Json.mkObj ([
    ("schemaVersion", toJson (4 : Nat)),
    ("stateLayout", StateLayout.json),
    ("roles", toJson (selectedRoles.map ArtifactRole.label)), ("target", toJson profile.name),
    ("targetProfile", toJson profile),
    ("qualification", toJson ("unqualified-relation-and-state-description" : String)),
    ("deployable", toJson Bool.false),
    ("contracts", Json.arr contractMetadata),
    ("circuits", toJson circuitSchemas)] ++
    controlFields ++ witnessFields ++ inventory)
  let path : System.FilePath := directory
  liftIO <| IO.FS.createDirAll path
  if typescriptBindings then liftIO <| IO.FS.createDirAll (path / "bindings" / "typescript")
  if rustBindings then liftIO <| IO.FS.createDirAll (path / "bindings" / "rust")
  for (_, name, content) in lowered do
    liftIO <| IO.FS.writeFile (path / name) (fileText content)
  liftIO <| IO.FS.writeFile (path / "noctium.json") (metadata.pretty ++ "\n")
  let nativeCount : Nat := contracts.foldl (fun total (_, contract) => total + contract.entrypoints.length) 0
  let standaloneCount := if emit .standalone then circuits.size else 0
  if controls.isEmpty then
    logInfo m!"emitted {standaloneCount} circuit relation(s), {nativeCount} native entrypoint relation(s), and state metadata to {displayDirectory}; not a deployable contract bundle"
  else
    logInfo m!"emitted {controls.size} host-only control plan(s), {standaloneCount} circuit relation(s), and {nativeCount} native entrypoint relation(s) to {displayDirectory}; structured native guards unavailable"

elab "#noctium_compile_target" directory:str profileJson:str displayDirectory:(str)? selection:(str)?
    bindings:(str)? optimization:(str)? ledgerReadBound:(str)? : command => do
  if ← hasFailedDeclaration then return
  let profile ← parseTargetProfile profileJson.getString
  let selection ← match selection with
    | none => pure []
    | some value =>
      match Json.parse value.getString >>= fromJson? >>= List.mapM ArtifactRole.parse with
      | .ok roles => pure roles
      | .error message => throwError "{message}"
  let target := (bindings.map (·.getString)).getD ""
  if !target.isEmpty && target != "rust" && target != "typescript" then throwError "unsupported binding target '{target}'"
  let rustBindings := target == "rust"
  let mode := (optimization.map (·.getString)).getD ""
  if !mode.isEmpty && mode != "dedup-range-checks" then throwError "unsupported optimization '{mode}'"
  match ArtifactRole.validateSelection selection rustBindings (target == "typescript") with
  | .ok _ =>
    let display := (displayDirectory.map (·.getString)).getD directory.getString
    compileArtifacts directory.getString profile display selection rustBindings (mode == "dedup-range-checks")
      ((ledgerReadBound.map (·.getString)).getD "") (target == "typescript")
  | .error message => throwError "{message}"

end Noctium.Compiler
