import Noctium.Backend.Impact.Plan
import Noctium.Semantics
import Lean

namespace Noctium.Backend.Impact

private def natBytes (n : Nat) : List Nat := if n == 0 then [] else go n (n.log2 / 8 + 1)
where
  go (n : Nat) : Nat → List Nat
    | 0 => []
    | fuel + 1 => n % 256 :: go (n / 256) fuel

private def keyValueJson (kind : Foreign.Kind) (value : Expr (.foreign kind))
    (ctx : EvalContext) (env : EvalEnv) : Except String Lean.Json := do
  let fields ← Foreign.encodeValue kind (← value.eval ctx env)
  pure (Lean.Json.arr (fields.toArray.map fun field =>
    Lean.Json.arr ((natBytes field).toArray.map Lean.toJson))
  )

private def fieldAlignmentJson : Lean.Json :=
  Lean.Json.mkObj [("tag", Lean.toJson ("field" : String))]

private def bytesAlignmentJson (width : Nat) : Lean.Json :=
  Lean.Json.mkObj [("tag", Lean.toJson ("bytes" : String)), ("length", Lean.toJson width)]

/-- JSON value atoms must be hydrated into Uint8Array by the ledger JS adapter. -/
def Aligned.toJson (ctx : EvalContext) (env : EvalEnv) (value : Aligned) : Except String Lean.Json := do
  let (atoms, alignments) ← match value with
    | .field expression => do
      pure (Lean.toJson [natBytes (← expression.eval ctx env)],
        [fieldAlignmentJson])
    | .foreignKey kind expression => do
      let atoms ← keyValueJson kind expression ctx env
      pure (atoms, kind.fieldWidths.map fun
        | some width => bytesAlignmentJson width
        | none => fieldAlignmentJson)
    | .sized width expression => do
      pure (Lean.toJson [natBytes (← expression.eval ctx env)], [bytesAlignmentJson width])
    | .bit b => pure (Lean.toJson [natBytes (if b then 1 else 0)],
        [bytesAlignmentJson 1])
    | .bitExpr expression => pure (Lean.toJson [natBytes (if ← expression.eval ctx env then 1 else 0)],
        [bytesAlignmentJson 1])
    | .bytes32 expression => do
      let values ← expression.eval ctx env
      pure (Lean.Json.arr #[Lean.Json.arr (values.toArray.map Lean.toJson)],
        [bytesAlignmentJson 32])
    | .bytes length expression => do
      let values ← expression.eval ctx env
      pure (Lean.Json.arr #[Lean.Json.arr (values.toArray.map Lean.toJson)],
        [bytesAlignmentJson length])
    | .compress expression => do
      let values ← expression.eval ctx env
      pure (Lean.Json.arr #[Lean.Json.arr (values.toArray.map Lean.toJson)],
        [Lean.Json.mkObj [("tag", Lean.toJson ("compress" : String))]])
    | .compressString expression => do
      let text ← expression.eval ctx env
      let bytes := text.toUTF8.data.toList.map UInt8.toNat
      unless bytes.length ≤ maxOpaqueStringBytes && (bytes.isEmpty || bytes.getLast! != 0) do
        throw "opaque string is not in canonical UTF-8 Compress form"
      pure (Lean.Json.arr #[Lean.Json.arr (bytes.toArray.map Lean.toJson)],
        [Lean.Json.mkObj [("tag", Lean.toJson ("compress" : String))]])
    | .nativeFields expressions => do
      let atoms ← expressions.mapM fun expression => do pure (natBytes (← expression.eval ctx env))
      pure (Lean.toJson atoms, List.replicate atoms.length fieldAlignmentJson)
    | .counter expression => do
      let value ← expression.eval ctx env
      pure (Lean.toJson [natBytes value], [bytesAlignmentJson 8])
  let segments := alignments.toArray.map fun alignment =>
    Lean.Json.mkObj [("tag", Lean.toJson ("atom" : String)), ("value", alignment)]
  pure (Lean.Json.mkObj [("value", atoms), ("alignment", Lean.Json.arr segments)])

def Op.toJson (ctx : EvalContext) (env : EvalEnv) : Op → Except String Lean.Json
  | .dup => pure (Lean.Json.mkObj [("dup", Lean.Json.mkObj [("n", Lean.toJson (0 : Nat))])])
  | .index slot pushPath => do
    let value ← (slotKey slot).toJson ctx env
    pure (Lean.Json.mkObj [("idx", Lean.Json.mkObj [
      ("cached", Lean.toJson false), ("pushPath", Lean.toJson pushPath),
      ("path", Lean.Json.arr #[Lean.Json.mkObj [("tag", Lean.toJson ("value" : String)), ("value", value)]])])])
  | .mapIndex slot key => do
    let slotValue ← (slotKey slot).toJson ctx env
    let keyValue ← key.toJson ctx env
    pure (Lean.Json.mkObj [("idx", Lean.Json.mkObj [
      ("cached", Lean.toJson false), ("pushPath", Lean.toJson false),
      ("path", Lean.Json.arr #[
        Lean.Json.mkObj [("tag", Lean.toJson ("value" : String)), ("value", slotValue)],
        Lean.Json.mkObj [("tag", Lean.toJson ("value" : String)), ("value", keyValue)]])])])
  | .indexRecordPath slot schema expressions keys => do
    let values ← (expressions.flatMap ledgerFieldPayloads).mapM (fun value => value.eval ctx env)
    let keyValues ← keys.mapM fun key => key.toJson ctx env
    let keyParts := keyValues.map fun value =>
      Lean.Json.mkObj [("tag", Lean.toJson ("value" : String)), ("value", value)]
    pure (Lean.Json.mkObj [("indexRecordPath", Lean.Json.mkObj (
      [("slot", Lean.toJson slot), ("schema", schema), ("values", Lean.toJson values)] ++
      (if keyParts.isEmpty then [] else [("keys", Lean.Json.arr keyParts.toArray)])))])
  | .indexPath slot pushPath keys => do
    let slotValue ← (slotKey slot).toJson ctx env
    let keyValues ← keys.mapM fun key => key.toJson ctx env
    let path := (slotValue :: keyValues).map fun value =>
      Lean.Json.mkObj [("tag", Lean.toJson ("value" : String)), ("value", value)]
    pure (Lean.Json.mkObj [("idx", Lean.Json.mkObj [
      ("cached", Lean.toJson false), ("pushPath", Lean.toJson pushPath),
      ("path", Lean.Json.arr path.toArray)])])
  | .push value storage => do
    pure (Lean.Json.mkObj [("push", Lean.Json.mkObj [("storage", Lean.toJson storage),
      ("value", Lean.Json.mkObj [("tag", Lean.toJson ("cell" : String)),
        ("content", ← value.toJson ctx env)])])])
  | .newMap => pure (Lean.Json.mkObj [("new", Lean.Json.mkObj [])])
  | .popeq value => do
    pure (Lean.Json.mkObj [("popeq", Lean.Json.mkObj [("cached", Lean.toJson false),
      ("result", ← value.toJson ctx env)])])
  | .pushFields schema values storage => do
    let values ← (values.flatMap ledgerFieldPayloads).mapM (fun value => value.eval ctx env)
    pure (Lean.Json.mkObj [("pushFields", Lean.Json.mkObj [
      ("schema", schema), ("storage", Lean.toJson storage), ("values", Lean.toJson values)])])
  | .popeqFields schema values => do
    let values ← (values.flatMap ledgerFieldPayloads).mapM (fun value => value.eval ctx env)
    pure (Lean.Json.mkObj [("popeqFields", Lean.Json.mkObj [
      ("schema", schema), ("values", Lean.toJson values)])])
  | .member => pure (Lean.toJson ("member" : String))
  | .insert levels => pure (Lean.Json.mkObj [("ins", Lean.Json.mkObj [
      ("cached", Lean.toJson false), ("n", Lean.toJson levels)])])
  | .addImmediate amount => do
    pure (Lean.Json.mkObj [("addi", Lean.Json.mkObj [
      ("immediate", Lean.toJson (← amount.eval ctx env))])])
  | .subImmediate amount => do
    pure (Lean.Json.mkObj [("subi", Lean.Json.mkObj [
      ("immediate", Lean.toJson (← amount.eval ctx env))])])
  | .listLength slot keys value => do
    pure (Lean.Json.mkObj [("listLength", Lean.Json.mkObj [
      ("slot", Lean.toJson slot), ("keyCount", Lean.toJson keys.length),
      ("value", Lean.toJson (← value.eval ctx env))])])
  | .mapSize .. => throw "mapSize uses its dedicated native-plan operation JSON"
  | .mapIsEmpty .. => throw "mapIsEmpty uses its dedicated native-plan operation JSON"
  | .numberedInsert .. => throw "numberedInsert uses its dedicated native-plan operation JSON"
  | .counterBound .. => throw "counterBound uses its dedicated native-plan operation JSON"
  | .counterLessThan .. => throw "counterLessThan uses its dedicated native-plan operation JSON"
  | .merkleTreeIsFull .. | .merkleTreeIsFullAt .. =>
    throw "merkleTreeIsFull uses its dedicated native-plan operation JSON"
  | .merkleTreeCheckRoot .. | .historicMerkleTreeCheckRoot .. | .merkleTreeCheckRootAt .. =>
    throw "merkleTreeCheckRoot uses its dedicated native-plan operation JSON"
  | .merkleTreeInsertHash .. | .historicMerkleTreeInsertHash .. | .merkleTreeInsertHashAt .. =>
    throw "merkleTreeInsertHash uses its dedicated native-plan operation JSON"
  | .merkleTreeInsertHashIndex .. | .historicMerkleTreeInsertHashIndex .. | .merkleTreeInsertHashIndexAt .. =>
    throw "merkleTreeInsertHashIndex uses its dedicated native-plan operation JSON"
  | .merkleTreeReset .. | .historicMerkleTreeReset .. | .merkleTreeResetAt .. =>
    throw "merkleTreeReset uses its dedicated native-plan operation JSON"
  | .merkleTreeResetHistory .. | .merkleTreeResetHistoryAt .. =>
    throw "merkleTreeResetHistory uses its dedicated native-plan operation JSON"
  | .listHead slot keys schema values => do
    let values ← (values.flatMap ledgerFieldPayloads).mapM (fun value => value.eval ctx env)
    pure (Lean.Json.mkObj [("listHead", Lean.Json.mkObj [
      ("slot", Lean.toJson slot), ("keyCount", Lean.toJson keys.length),
      ("schema", schema), ("values", Lean.toJson values)])])
  | .listPushFront slot keys schema values => do
    let values ← (values.flatMap ledgerFieldPayloads).mapM (fun value => value.eval ctx env)
    pure (Lean.Json.mkObj [("listPushFront", Lean.Json.mkObj [
      ("slot", Lean.toJson slot), ("keyCount", Lean.toJson keys.length),
      ("schema", schema), ("values", Lean.toJson values)])])
  | .listPopFront slot keys => pure (Lean.Json.mkObj [("listPopFront", Lean.Json.mkObj [
      ("slot", Lean.toJson slot), ("keyCount", Lean.toJson keys.length)])])
  | .listReset slot keys => pure (Lean.Json.mkObj [("listReset", Lean.Json.mkObj [
      ("slot", Lean.toJson slot), ("keyCount", Lean.toJson keys.length)])])
  | .mapRemove slot keys => pure (Lean.Json.mkObj [("mapRemove", Lean.Json.mkObj [
      ("slot", Lean.toJson slot), ("keyCount", Lean.toJson keys.length)])])
  | .mapRemoveRecord slot schema keys values => do
      let values ← (values.flatMap ledgerFieldPayloads).mapM (fun value => value.eval ctx env)
      let keys ← keys.mapM (fun key => key.toJson ctx env)
      pure (Lean.Json.mkObj [("mapRemoveRecord", Lean.Json.mkObj (
        [("slot", Lean.toJson slot), ("schema", schema)] ++
        (if keys.isEmpty then [] else [("keys", Lean.Json.arr keys.toArray)]) ++
        [("values", Lean.toJson values)]))])
  | .claimContractCall .. => throw "claimContractCall uses its dedicated native-plan operation JSON"
  | .shielded .. => throw "staged shielded coins use their dedicated native-plan operation JSON"
  | .claimShielded .. => throw "claimShielded uses its dedicated native-plan operation JSON"
  | .mintShielded .. => throw "shielded mint uses its dedicated native-plan operation JSON"
  | .mintUnshielded .. => throw "unshielded mint uses its dedicated native-plan operation JSON"
  | .incUnshieldedInputs .. => throw "unshielded input accumulation uses its dedicated native-plan operation JSON"
  | .incUnshieldedOutputs .. => throw "unshielded output accumulation uses its dedicated native-plan operation JSON"
  | .claimUnshieldedCoinSpend .. => throw "unshielded spend claim uses its dedicated native-plan operation JSON"
  | .requireContractCaller .. => throw "requireContractCaller uses its dedicated native-plan operation JSON"
  | .checkpoint => pure (Lean.toJson ("ckpt" : String))
  | .readCaller .. => throw "caller read uses its dedicated native-plan operation JSON"
  | .readContractAddress .. => throw "contract address read uses its dedicated native-plan operation JSON"
  | .readTokenBalance .. => throw "readTokenBalance uses its dedicated native-plan operation JSON"
  | .blockTimeCompare .. => throw "block-time comparison uses its dedicated native-plan operation JSON"
  | .emitEvent .. => throw "emitEvent uses its dedicated native-plan operation JSON"

def Plan.toJson (ctx : EvalContext) (env : EvalEnv) (plan : Plan) : Except String Lean.Json := do
  plan.checkOperands
  pure (Lean.Json.arr (← plan.operations.mapM (Op.toJson ctx env)).toArray)

end Noctium.Backend.Impact
