import Noctium.Compiler
import Noctium.Verification.RangeDedupAcceptedEntrypoint
import Noctium.Verification.GuardedScalarWitnessCheck

open Lean Noctium Noctium.Backend Noctium.Verification
open NativeRelationJson ScalarValidationOpcodeProfile
open scoped Noctium

noctium_circuit rangeDedupRawCall where
  private amount : Native
  output first : UIntRange 200 := disclose(cast(UIntRange 200, amount))
  output second : UIntRange 200 := disclose(cast(UIntRange 200, amount))
end

noctium_circuit rangeDedupTypedRawCall where
  private enabled : Bool
  private amount : UInt 8
  output flag : Bool := disclose(enabled)
  output first : UIntRange 200 := disclose(cast(UIntRange 200, amount))
  output second : UIntRange 200 := disclose(cast(UIntRange 200, amount))
end

noctium_contract RangeDedupRawCall where
  entry convert uses rangeDedupRawCall arguments [amount] where
    return firstResult : UIntRange 200 := first
    return secondResult : UIntRange 200 := second
  end
  entry convertTyped uses rangeDedupTypedRawCall arguments [enabled, amount] where
    return flagResult : Bool := flag
    return firstResult : UIntRange 200 := first
    return secondResult : UIntRange 200 := second
  end
end

private def decodeCallArtifact (ep : Entrypoint) (rewrites : Zkir.Rewrites) :
    Except String
      (Json × ScalarCall × List Json × List Noctium.Verification.NativeRelation.Instruction) := do
  let artifact ← (Zkir.lowerEntrypoint RangeDedupRawCall.state ep rewrites)
    |>.mapError (·.message)
  let call ← decodeScalarCall artifact
  let rows ← arrayField artifact "instructions"
  let instructions ← rows.toList.mapM decodeInstruction
  ensure
    (checkedScalarOpcodeProfile rows.toList.zipIdx instructions)
    "emitted native call does not pass the checked scalar opcode profile"
  ensure (instructions == call.body.instructions)
    "decoded call body differs from its emitted instruction rows"
  pure (artifact, call, rows.toList, instructions)
where
  ensure (condition : _root_.Bool) (message : String) : Except String Unit :=
    if condition then .ok () else .error message

private def rawCallRewriteChecks (entryName : String) (expectedArguments : List String)
    (expectedOutputs : Nat) :
    Except String _root_.Bool := do
  let some ep := RangeDedupRawCall.entrypoints.find? (·.name == entryName)
    | throw s!"missing entrypoint {entryName}"
  let (_, rangeCall, rangeRows, rangeInstructions) ←
    decodeCallArtifact ep .rangeAndAssertions
  let (_, comparisonCall, comparisonRows, comparisonInstructions) ←
    decodeCallArtifact ep .includingComparisons
  let opcodeCount (opcode : String) (rows : List Json) :=
    rows.countP fun row => (stringField row "op").toOption == some opcode
  ensure (rangeCall.arguments == expectedArguments)
    "range-only call header lost its declared raw caller argument"
  ensure (comparisonCall.arguments == expectedArguments)
    "comparison rewrite changed the declared raw caller argument"
  ensure (rangeCall.body.outputArity == expectedOutputs &&
      comparisonCall.body.outputArity == expectedOutputs)
    "rewrite modes did not preserve the expected call result arity"
  ensure (opcodeCount "less_than" rangeRows == 2 && opcodeCount "copy" rangeRows == 0)
    "range-only call did not retain the expected repeated checks"
  ensure (opcodeCount "less_than" comparisonRows == 1 && opcodeCount "copy" comparisonRows == 1)
    "comparison rewrite did not replace exactly one repeated range check with Copy"
  ensure (rangeInstructions != comparisonInstructions)
    "comparison rewrite left the accepted call body unchanged"
  pure _root_.Bool.true

#guard (rawCallRewriteChecks "convert" ["%input_amount"] 2).toOption == some _root_.Bool.true
#guard (rawCallRewriteChecks "convertTyped" ["%input_enabled", "%input_amount"] 3).toOption ==
  some _root_.Bool.true


open NativeRelation

private def validAssignment : Assignment
  | "%input_amount" => scalar 17
  | "%input_enabled" | "%v0" | "%v1" => one
  | _ => zero

-- The changed destination remains nonzero, so the assertion still holds.
-- The emitted Copy must enforce equality with %v0.
private def wrongCopy : Assignment := fun name =>
  if name == "%v1" then scalar 2 else validAssignment name

private def serializedWitnessChecks (rewrites : Zkir.Rewrites)
    (assignment : Assignment) : Except String _root_.Bool := do
  let some ep := RangeDedupRawCall.entrypoints.find? (·.name == "convertTyped")
    | throw "missing typed comparison entrypoint"
  let (json, call, _, _) ← decodeCallArtifact ep rewrites
  let bytes := (json.pretty ++ "\n").toUTF8.data.toList
  let parsed ← ScalarCellZkirByteBinding.decodeScalarCallBytes bytes
  if parsed != call then throw "the emitted bytes decode to a different call"
  let rows := parsed.body.instructions.map GuardedScalarRows.Row.strict
  pure (GuardedScalarWitnessCheck.check (fun _ => zero) assignment rows)

#guard (serializedWitnessChecks .rangeAndAssertions validAssignment).toOption ==
  some _root_.Bool.true
#guard (serializedWitnessChecks .includingComparisons validAssignment).toOption ==
  some _root_.Bool.true
#guard (serializedWitnessChecks .rangeAndAssertions wrongCopy).toOption ==
  some _root_.Bool.false
#guard (serializedWitnessChecks .includingComparisons wrongCopy).toOption ==
  some _root_.Bool.false
