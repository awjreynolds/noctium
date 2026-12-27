import Noctium.Compiler
import Noctium.Frontend
import Noctium.Verification

open scoped Noctium
open Noctium
open Noctium.Types

private def payloadType : CompositeType := .structure "Payload"
private def loaded : Except String CompositeEnv := .error "not loaded"

/-- error: cannot evaluate a condition that uses an incomplete definition -/
#guard_msgs (substring := true) in
#guard match loaded with | .ok value => value.structures.isEmpty

/-- error: Missing cases: -/
#guard_msgs (substring := true) in
private def incomplete : CompositeEnv := match loaded with | .ok value => value

/-- error: cannot evaluate a condition that uses an incomplete definition -/
#guard_msgs (substring := true) in
#guard incomplete.structures.isEmpty

/-- error: Missing cases: -/
#guard_msgs (substring := true) in
private partial def incompleteLoop (count : Nat) : Nat :=
  match loaded with | .ok _ => if count == 0 then 0 else incompleteLoop (count - 1)

/-- error: cannot evaluate a condition that uses an incomplete definition -/
#guard_msgs (substring := true) in
#guard incompleteLoop 1 == 0

/-- error: 'incompleteInputs' uses an incomplete definition -/
#guard_msgs (substring := true) in
noctium_circuit incompleteInputs where
  public value : Bytes 32
  output digest : Bytes 64 := sha512Fab(incomplete, payloadType, [value])
end

private def wire : Helpers.Wire.Codec := {
  payload := .structure "Payload"
  frameBytes := 32
  composites := incomplete
}

/-- uses an incomplete definition: correct the errors or replace `sorry` first -/
#guard_msgs (substring := true) in
noctium_witness readPayload() : Payload wire

/-- warning: declaration uses `sorry` -/
#guard_msgs in
private def unfinished : Helpers.Wire.Codec := sorry

/-- 'unfinished' uses an incomplete definition: correct the errors or replace `sorry` first -/
#guard_msgs (substring := true) in
noctium_witness readUnfinished() : Payload unfinished

private def loadedPolicy : Except String Verification.AuditPolicy := .error "not loaded"
private def loadedContract : Except String Contract := .error "not loaded"
private def emptyContract : Contract := {name := "Empty"}

/-- error: Missing cases: -/
#guard_msgs (substring := true) in
private def incompletePolicy : Verification.AuditPolicy :=
  match loadedPolicy with | .ok value => value

/-- error: Missing cases: -/
#guard_msgs (substring := true) in
private def incompleteContract : Contract := match loadedContract with | .ok value => value

/-- 'incompletePolicy' uses an incomplete definition -/
#guard_msgs (substring := true) in
#noctium_proof_scaffold functional for incompletePolicy in emptyContract "run"

/-- 'incompleteContract' uses an incomplete definition -/
#guard_msgs (substring := true) in
#noctium_source_proof_coverage incompleteContract

private def unfinishedRecords : CompositeEnv := unfinished.composites

/-- error: 'UnfinishedStep' uses an incomplete definition:
correct the errors or replace `sorry` first -/
#guard_msgs (whitespace := lax) in
noctium_migration UnfinishedStep where
  prior value : Bytes 32
  next digest : Bytes 64 := sha512Fab(unfinishedRecords, payloadType, [value])
end

/-- warning: declaration uses `sorry` -/
#guard_msgs in
private def registeredStep : Migration := sorry

run_cmd Lean.modifyEnv (migrationRegistry.addEntry · ``registeredStep)

/-- error: 'registeredStep' uses an incomplete definition:
correct the errors or replace `sorry` first -/
#guard_msgs (whitespace := lax) in
#noctium_check

#guard 1 + 1 == 2

/-- did not evaluate to `true` -/
#guard_msgs (substring := true) in
#guard 1 + 1 == 3
