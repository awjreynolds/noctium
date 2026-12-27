import examples.openzeppelin.ConfidentialToken
import Noctium.Types.ValueSchema
import Noctium.Verification.NativeRelationJson

namespace OpenZeppelinPort.ConfidentialTokenPlanState

open Lean Noctium

private def composite (env : Types.CompositeEnv) (ty : Types.CompositeType) : Except String Json := do
  let checked ← (Types.compileType env ty).mapError (·.message)
  return Json.mkObj [("composite", ← Types.schemaJson checked)]

private def treeKind : LedgerValueType → Except String Json
  | .map (.bytes 32) value => do
    return Json.mkObj [("map", toJson [Json.str "Bytes<32>", ← treeKind value])]
  | .list env ty => do return Json.mkObj [("list", ← composite env ty)]
  | .composite env ty => composite env ty
  | .counter => pure (Json.mkObj [("counter", .bool Bool.true)])
  | _ => throw "unexpected ConfidentialToken tree"

def declaration (slot : StateDecl) : Except String Json := do
  let kind ← match slot.kind with
    | .tree value => do pure (Json.mkObj [("tree", ← treeKind value)])
    | .cell .bool => pure (Json.mkObj [("cell", .str "Bool")])
    | .cell (.uint max) => pure (Json.mkObj [("cell", .str s!"UIntRange<{max + 1}>")])
    | .opaqueString => pure (Json.mkObj [("opaqueString", .bool Bool.true)])
    | _ => throw "unexpected ConfidentialToken state declaration"
  return Json.mkObj ([("name", .str slot.name), ("kind", kind)] ++
    if slot.sealed then [("sealed", .bool Bool.true)] else [])

def stateMatches (raw : Json) : _root_.Bool :=
  match ConfidentialToken.state.mapM declaration, raw.getObjVal? "state" with
  | .ok slots, .ok actual => actual == toJson slots
  | _, _ => Bool.false

def validHeader (raw : Json) : _root_.Bool :=
  Verification.NativeRelationJson.currentHeader raw && stateMatches raw

end OpenZeppelinPort.ConfidentialTokenPlanState
