import Noctium.Backend.Impact

namespace Noctium.Compiler

open Lean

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

def ledgerFieldExprJson (value : LedgerFieldExpr) : Json :=
  match value with
  | .mk _ expression => nativeExpressionJson expression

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

def effectJson : Effect → Json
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

def guardedEffectJson (guard : Option (Expr .bool)) (effect : Effect) : Json :=
  let encoded := effectJson effect
  match guard with
  | none => encoded
  | some condition => Json.mkObj [
      ("op", toJson ("guarded" : String)),
      ("guard", expressionJson condition),
      ("effect", encoded)]

abbrev nativeOperationJson := operationJson

/-- Encode operations in plan order with the guard at each matching index. -/
def nativeOperationsJson (plan : Backend.Impact.Plan) : Json :=
  toJson (plan.operations.zipIdx.map fun (operation, index) =>
    nativeOperationJson (plan.activityGuards[index]?.getD none) operation)

end Noctium.Compiler
