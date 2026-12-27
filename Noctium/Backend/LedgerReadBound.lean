import Noctium.Backend.Impact
import Noctium.Backend.NativeExpected
import Noctium.Passes

namespace Noctium.Backend.LedgerReadBound

open Noctium

/-- Source and Impact evidence for one unconditional UInt128 root-cell read.
This identifies the external ledger premise. It is not a standalone circuit proof. -/
structure Certificate where
  contractName : String
  entrypointName : String
  cellName : String
  cellSlot : Nat
  readInput : String
  popeqOperation : Nat
  popeqGroup : Nat
  popeqFields : List Backend.Impact.Scalar
  deriving Repr

/-- Identifies the fixed byte fields bound by one unconditional record Map
Popeq. The ledger verifier must authenticate this group before its bounds apply. -/
structure RecordCertificate where
  stateName : String
  destination : String
  fieldWidths : List Nat
  chunks : List (String × Nat)
  popeqGroup : Nat
  deriving Repr

private def uint128Maximum : Nat := 2 ^ 128 - 1

private def sourceCellSlot (contract : Contract) (cellName : String) : Except String Nat := do
  let some slot := contract.state.findIdx? (·.name == cellName)
    | throw s!"unknown state cell '{cellName}'"
  let some cell := contract.state[slot]?
    | throw s!"unknown state cell '{cellName}'"
  unless cell.kind == .cell (.uint uint128Maximum) do
    throw s!"state cell '{cellName}' is not a UInt 128 root cell"
  pure slot

/-- The number of ledger operations before a plan operation. -/
private def precedingGroups (contract : Contract) (plan : Impact.Plan) (operation : Nat) :
    Except String Nat := do
  let preceding : Impact.Plan := {operations := plan.operations.take operation}
  pure (← preceding.nestRoot contract.state.length).fieldGroups.length

/-- Check that the named source read lowers to the exact unconditional
`Popeq(Bytes(16), value)` transcript operation for its declared root cell. -/
def check (contract : Contract) (entrypointName cellName destination : String) :
    Except String Certificate := do
  match Contract.validate Capabilities.source contract with
  | .error diagnostic => throw diagnostic.message
  | .ok _ => pure ()
  let cellSlot ← sourceCellSlot contract cellName
  let some entry := contract.entrypoints.find? (·.name == entrypointName)
    | throw s!"unknown entrypoint '{entrypointName}'"
  let effectMatches := entry.effects.zipIdx.filterMap fun (effect, index) =>
    match effect with
    | .readCell readCell readDestination (.uint maximum) =>
      if readCell == cellName && readDestination == destination && maximum == uint128Maximum
      then some index else none
    | _ => none
  let effectIndex ← match effectMatches with
    | [index] => pure index
    | _ => throw s!"expected one direct UInt128 read of '{cellName}' as '{destination}'"
  if entry.effectGuardAt effectIndex |>.isSome then
    throw "guarded ledger reads do not have an unconditional UInt128 bound"

  let checkedEntry := Noctium.Passes.pruneEntrypoint entry
  let expected ← (Backend.Native.expectedEntrypoint contract.state checkedEntry).mapError
    (fun diagnostic => diagnostic.message)
  let inputIdentifier := "%input_" ++ destination
  let matchingInputs := expected.inputs.filter (·.identifier == inputIdentifier)
  let inputRequirement ← match matchingInputs with
    | [requirement] => pure requirement
    | _ => throw "UInt128 ledger read does not map to one unique source input"
  if expected.rawInputs.any (·.identifier == inputIdentifier) then
    throw "UInt128 ledger read input collides with a call argument"
  unless inputRequirement.visibility == .«public» && inputRequirement.ty == .uint uint128Maximum do
    throw "UInt128 ledger read input does not match its public source type"
  let (plan, boundaries) ←
    (Backend.Impact.lowerWithEffectBoundaries contract.state checkedEntry).mapError
    (fun diagnostic => diagnostic.message)
  let readMatches := plan.reads.filter (·.name == destination)
  let read ← match readMatches with
    | [read] => pure read
    | _ => throw s!"expected one Impact read for '{destination}'"
  unless read.ty == .uint uint128Maximum && read.components.isEmpty && read.schema.isNone &&
      read.guard.isNone do
    throw s!"Impact read '{destination}' does not match a scalar UInt128 ledger input"

  let inputPlan ← (Backend.Impact.publicInputPlan entry.circuit.inputs).mapError id
  let start ← if effectIndex == 0 then pure inputPlan.operations.length else do
    let some previousEnd := boundaries[effectIndex - 1]?
      | throw "missing prior Impact effect boundary"
    pure previousEnd
  let some operationEnd := boundaries[effectIndex]?
    | throw "missing Impact effect boundary for the source read"
  unless operationEnd == start + 3 do
    throw "UInt128 read did not lower to exactly three ledger operations"
  let [.dup, .index readSlot false, .popeq value] := plan.operations.drop start |>.take 3
    | throw "expected an index of the root cell and a Popeq"
  unless readSlot == cellSlot do
    throw "Impact index does not select the requested root cell"
  let [.native 1, .native 16, .cast .native (.ref popeqInput)] := value.fields
    | throw "Impact read is not an exact UInt128 Bytes(16) Popeq"
  unless popeqInput == destination do
    throw "Impact Popeq fields do not bind the requested read input"
  if !plan.activityGuards.isEmpty then
    unless (plan.activityGuards.drop start |>.take 3).all Option.isNone do
      throw "UInt128 read has a conditional Impact operation"

  let popeqOperation := start + 2
  let popeqGroup ← precedingGroups contract plan popeqOperation
  pure {
    contractName := contract.name
    entrypointName
    cellName
    cellSlot
    readInput := inputIdentifier
    popeqOperation
    popeqGroup
    popeqFields := (Impact.Op.popeq value).fields
  }

/-- Check the exact source effect, Impact read, and native group supplying a
fixed-byte record Map result. This does not rewrite the relation. -/
def checkRecordMap (contract : Contract) (entrypointName destination : String) :
    Except String RecordCertificate := do
  match Contract.validate Capabilities.source contract with
  | .error diagnostic => throw diagnostic.message
  | .ok _ => pure ()
  let some entry := contract.entrypoints.find? (·.name == entrypointName)
    | throw s!"unknown entrypoint '{entrypointName}'"
  let entry := Passes.pruneEntrypoint entry
  let matchingReads := entry.effects.zipIdx.filterMap fun (effect, index) =>
    match effect with
    | .readRecordMapComposite stateName name _ _ fields parentKeys =>
      if name == destination then some (index, stateName, fields, parentKeys.length) else none
    | _ => none
  let [(effectIndex, stateName, fields, depth)] := matchingReads
    | throw s!"expected one record Map read as '{destination}'"
  if (entry.effectGuardAt effectIndex).isSome then
    throw "guarded record Map reads do not have unconditional byte bounds"
  let fieldWidths ← fields.mapM fun (_, ty) =>
    match ty with
    | .bytes length =>
      if length > 0 then pure length else throw "record Map read contains an empty byte field"
    | _ => throw "record Map read contains a field without a fixed byte width"
  let (plan, boundaries) ← (Impact.lowerWithEffectBoundaries contract.state entry).mapError
    (·.message)
  let [read] := plan.reads.filter (·.name == destination)
    | throw s!"expected one Impact read as '{destination}'"
  let some schema := read.schema
    | throw "record Map read lacks an Impact schema"
  unless read.ty == .native && read.components == fields && read.guard.isNone do
    throw "record Map read does not match its unguarded Impact fields"
  let some endIndex := boundaries[effectIndex]?
    | throw "missing record Map effect boundary"
  let start ← if effectIndex == 0 then do
    let inputPlan ← Impact.publicInputPlan entry.circuit.inputs
    pure inputPlan.operations.length
  else
    let some start := boundaries[effectIndex - 1]?
      | throw "missing prior Impact effect boundary"
    pure start
  let guards := plan.activityGuards.drop start |>.take 3
  unless endIndex == start + 3 &&
      (plan.activityGuards.isEmpty || (guards.length == 3 && guards.all Option.isNone)) do
    throw "expected three unguarded record Map read operations"
  let [.dup, .indexRecordPath slot _ _ parents, .popeqFields resultSchema _] :=
    plan.operations.drop start |>.take 3
    | throw "expected a record Map index and Popeq"
  unless contract.state[slot]?.map (·.name) == some stateName &&
      parents.length == depth && resultSchema == schema do
    throw "record Map index and result do not match their source schema"
  let expected ← (Native.expectedEntrypoint contract.state entry).mapError (·.message)
  let chunks ← read.bindings.mapM fun (name, ty) => do
    let .uint maximum := ty | throw "record Map byte chunk must bind an unsigned scalar"
    let bits := (maximum + 1).log2
    let identifier := "%input_" ++ name
    let [input] := expected.inputs.filter (·.identifier == identifier)
      | throw "record Map byte chunk must bind exactly one public input"
    unless 0 < bits && bits ≤ 248 && maximum + 1 == 2 ^ bits &&
        input.ty == ty && input.visibility == .«public» && input.activityGuard.isNone &&
        !expected.rawInputs.any (·.identifier == identifier) do
      throw "record Map byte chunk does not match its unconditional source input"
    pure (identifier, bits)
  let popeqGroup ← precedingGroups contract plan (start + 2)
  let group : List Native.Term := [.constant 0x0c, .constant fieldWidths.length] ++
    fieldWidths.map .constant ++ chunks.map (fun (name, _) => .input name)
  unless !chunks.isEmpty && expected.groups[popeqGroup]? == some group &&
      expected.groupGuards[popeqGroup]? == some (.constant 1) do
    throw "record Map group does not bind the exact fixed-byte fields"
  pure {stateName, destination, fieldWidths, chunks, popeqGroup}

end Noctium.Backend.LedgerReadBound
