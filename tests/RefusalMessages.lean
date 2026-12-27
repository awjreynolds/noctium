import Noctium.Compiler
import Noctium.Frontend

/-! A program that the compiler refuses must get the reason, and never the name of an internal
opcode or a plan with a missing schema. -/

open Lean
open scoped Noctium
open Noctium

private def loweringMessage (circuit : Circuit) : String :=
  match Backend.Zkir.lowerCircuit circuit with
  | .ok _ => "accepted"
  | .error diagnostic => diagnostic.message

private def document : Expr .opaqueBytes := .ref "document"

private def opaqueOutput (value : Expr .opaqueBytes) : Circuit := {
  name := "opaqueOutput"
  inputs := [⟨"document", .opaqueBytes, .«public», {}⟩]
  outputs := [⟨"result", .opaqueBytes, value, {}⟩]
}

#guard loweringMessage (opaqueOutput document) == "accepted"
#guard loweringMessage (opaqueOutput (.letE "count" (.native 1) document)) ==
  "unsupported OpaqueBytes expression in Compress projection"

noctium_circuit refusalInputs where
  public amount : UInt 16
end

noctium_contract RefusalMessages where
  cell total : struct Total {
    active : Bool
    size : UInt 16
  }
  entry update uses refusalInputs where
    read total as value
    return size : UInt 16 := value_size
  end
end

private def planMessage (state : List StateDecl) (change : Entrypoint → Entrypoint := id) :
    Except String String := do
  let some source := RefusalMessages.entrypoints.head? | throw "missing entrypoint"
  let plan ← (Backend.Impact.lower RefusalMessages.state source).mapError (·.message)
  match Compiler.nativePlanJsonChecked TargetProfile.current `RefusalMessages state none
      (change source) plan with
  | .ok _ => pure "accepted"
  | .error message => pure message

private def says (result : Except String String) (expected : String) : _root_.Bool :=
  result.toOption == some expected

private def missingRecord : Types.CompositeType := .structure "Missing"

private def treeState (type : LedgerValueType) : List StateDecl :=
  [{name := "total", kind := .tree type}]

#guard says (planMessage RefusalMessages.state) "accepted"

#guard says (planMessage RefusalMessages.state fun source => {source with
    returnViews := [
      {name := "size", environment := {}, type := missingRecord, fields := ["size"]}]})
  "return 'size' has no valid schema: unknown structure 'Missing'"

#guard [LedgerValueType.composite {} missingRecord, .map .native (.composite {} missingRecord),
    .recordSet {} missingRecord, .map .native (.recordSet {} missingRecord),
    .recordMapKey {} missingRecord .native, .recordMapComposite {} missingRecord {} missingRecord].all fun type => says (planMessage (treeState type))
  "state 'total' has no valid record schema: typed ledger record declaration is missing"

#guard says (planMessage (treeState (.list {} missingRecord)))
  "state 'total' has no valid record schema: List record declaration 'Missing' is missing"

/-! `nativePlanJson` has no error result. An invalid schema shows its message there, and no field
that the runtime would read. -/

private def uncheckedPlan (state : List StateDecl) (ctor : Option Noctium.Constructor := none)
    (returnViews : List ReturnView := []) : Except String Json := do
  let some source := RefusalMessages.entrypoints.head? | throw "missing entrypoint"
  let plan ← (Backend.Impact.lower RefusalMessages.state source).mapError (·.message)
  pure (Compiler.nativePlanJson .current `RefusalMessages state ctor
    {source with returnViews} plan)

private def shows (plan : Except String Json) (find : Json → Except String Json)
    (message : String) : _root_.Bool :=
  match plan >>= find with
  | .ok json => json == Json.mkObj [("invalidSchema", .str message)]
  | .error _ => _root_.Bool.false

#guard shows (uncheckedPlan (treeState (.composite {} missingRecord)))
  (fun plan => do (← plan.getObjVal? "state").getArrVal? 0)
  "state 'total' has no valid record schema: typed ledger record declaration is missing"

#guard shows (uncheckedPlan RefusalMessages.state none
    [{name := "size", environment := {}, type := missingRecord, fields := ["size"]}])
  (·.getObjVal? "returnViews")
  "return 'size' has no valid schema: unknown structure 'Missing'"

#guard shows (uncheckedPlan RefusalMessages.state
    (some {parameters := [{name := "total", type := .aggregate {} missingRecord []}]}))
  (·.getObjVal? "constructor")
  "unknown structure 'Missing'"
