import Noctium.Witness.Semantics.Evaluator
import Noctium.Witness.Semantics.ReplayInputs

namespace Noctium.Witness.Semantics.Internal
open Helpers

def executionObservation (result : Except String RuntimeValue)
    (state : MachineState) : ExecutionObservation := {
  result := match result with
    | .ok value => .success value
    | .error message => .failure message
  cursor := state.cursor
  tape := state.tape
  journal := state.journal
  stagedState := state.stagedState
}

private theorem executionObservation_ignoresBoundaryRejections
    (result : Except String RuntimeValue) (state : MachineState)
    (rejections : List HostBoundaryRejection) :
    executionObservation result {state with boundaryRejections := rejections} =
      executionObservation result state := by
  rfl

def canonicalInitialState (program : Program) (context : EvalContext)
    (state : List (String × RuntimeValue)) : Bool :=
  uniqueNames (state.map Prod.fst) && state.all fun (_, value) =>
    runtimeMatches program context (resultTypeOfRuntime value) value

end Noctium.Witness.Semantics.Internal

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal

/-- Run source once. Stage writes update the provider-visible source store.
Every typed witness call records its exact declaration, call path, typed
arguments, reply, and ordinal, including provider failures and zero-leaf Unit
calls. -/
def recordInvocation (limits : Helpers.Limits) (fuel : Nat) (context : EvalContext)
    (program : Program) (entryName : String) (originalInputs initialState : List (String × RuntimeValue))
    (grants : HostGrants) (provider : Provider) : Except String RecordedInvocation := do
  unless context.modulus == Field.modulus do .error "execution context uses an unpinned field modulus"
  if fuel > limits.maxExecutionSteps then .error "execution fuel exceeds the configured limit"
  let admission ← admitNativeReplay limits program entryName
  let originalInputs ← normalizeExternalInputs context admission.externalInputs originalInputs
  unless canonicalInitialState program context initialState do
    .error "initial private state contains duplicate keys or invalid canonical values"
  let environment ← entryEnvironment program context entryName originalInputs
  let (_, declaration) ← entrypoint program entryName
  let initial : MachineState := {
    mode := .record, stagedState := initialState, path := [declaration.id]}
  let (result, finalState) :=
    (evalBody fuel program context grants provider declaration environment declaration.body) initial
  pure {
    source := program, entryName, originalInputs, initialState, grants,
    observation := executionObservation result finalState}

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers

def sameExecution (left right : ExecutionObservation) : Bool :=
  left.result == right.result && left.cursor == right.cursor && left.tape == right.tape

theorem sameExecution_iff {left right : ExecutionObservation} :
    sameExecution left right = true ↔
      left.result = right.result ∧ left.cursor = right.cursor ∧ left.tape = right.tape := by
  simp [sameExecution, and_assoc]

def runReplay (limits : Helpers.Limits) (fuel : Nat) (context : EvalContext)
    (invocation : RecordedInvocation) (suppliedInputs : List (String × RuntimeValue)) :
    Except String RawReplay := do
  unless context.modulus == Field.modulus do .error "execution context uses an unpinned field modulus"
  if fuel > limits.maxExecutionSteps then .error "execution fuel exceeds the configured limit"
  let admission ← admitNativeReplay limits invocation.source invocation.entryName
  let suppliedInputs ← normalizeExternalInputs context admission.externalInputs suppliedInputs
  unless sameRuntimeBindings suppliedInputs invocation.originalInputs do
    .error "replay inputs differ from the recorded proof invocation"
  let requireComplete := match invocation.observation.result with
    | .success _ => true
    | .failure _ => false
  let fresh ← replayTapeInputs invocation.source context invocation.originalInputs admission.host.calls
    invocation.observation.tape requireComplete
  let completeValues ← match invocation.observation.result with
    | .success _ => validateCompleteInputMap context admission invocation.originalInputs fresh
    | .failure _ => pure []
  let completeInputs := match invocation.observation.result with
    | .success _ =>
        (admission.host.circuit.inputs.zip completeValues).map fun (input, (name, value)) => {
          name, type := input.ty, visibility := input.visibility, value}
    | .failure _ => []
  let erased := Noctium.Witness.eraseProgram invocation.source
  let (_, declaration) ← entrypoint erased invocation.entryName
  let environment ← entryEnvironment erased context invocation.entryName invocation.originalInputs
  let replayState : MachineState := {
    mode := .replay, stagedState := invocation.initialState,
    tape := invocation.observation.tape, path := [declaration.id]}
  let neverRunProvider : Provider := fun _ => .failure "replay attempted to rerun a host provider"
  let (rawResult, finalState) :=
    (evalBody fuel erased context invocation.grants neverRunProvider declaration
      environment declaration.body) replayState
  let replayResult :=
    if finalState.cursor == invocation.observation.tape.length then rawResult
    else .error "native witness replay left unused invocation records"
  let execution := executionObservation replayResult finalState
  pure {execution, completeInputs}

end Noctium.Witness.Semantics.Internal

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal

def differingReplay : String := "replay differs from its recorded invocation"

/-- Replay uses the stored source object, recompiles its exact erased program,
validates actual compiler call bindings, and consumes the frozen tape. The
provider callback is deliberately unreachable in replay mode. -/
def replayInvocation (limits : Helpers.Limits) (fuel : Nat) (context : EvalContext)
    (invocation : RecordedInvocation) (suppliedInputs : List (String × RuntimeValue)) :
    Except String ReplayReport := do
  let raw ← runReplay limits fuel context invocation suppliedInputs
  if same : sameExecution raw.execution invocation.observation = true then
    pure {
      execution := raw.execution, completeInputs := raw.completeInputs, recorded := invocation.observation
      sameResult := (sameExecution_iff.mp same).1
      sameCursor := (sameExecution_iff.mp same).2.1
      sameTape := (sameExecution_iff.mp same).2.2}
  else .error differingReplay

end Noctium.Witness.Semantics
