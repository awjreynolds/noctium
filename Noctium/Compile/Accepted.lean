import Noctium.Backend.ArtifactBytes
import Noctium.Compile.Entry

namespace Noctium.Compile
open Lean (Name)
open Backend
open Compiler (artifactName nativeCircuitFile)
open Verification.ArtifactBytes (Bytes parseWithLimit)

def circuitByteLimit : Nat := 4194304

inductive Target where
  | circuit (name : Name) (value : Circuit)
  | call (owner : Name) (state : List StateDecl) (entrypoint : Entrypoint)
  | migration (name : Name) (value : Migration)

def Target.path : Target → String
  | .circuit name _ => artifactName name ++ ".zkir"
  | .call owner _ entrypoint => nativeCircuitFile owner entrypoint
  | .migration name value => nativeCircuitFile name value.entrypoint

def Target.expected : Target → Except Diagnostic Native.Expected
  | .circuit _ value => Native.expectedCircuit (Passes.pruneCircuit value)
  | .call _ state entrypoint => Native.expectedEntrypoint state (Passes.pruneEntrypoint entrypoint)
  | .migration _ value => do
    let plan ← Impact.nestPlan value.nextState value.entrypoint (← value.lowerPlan)
    Native.expectedEntrypointFromPlan plan value.entrypoint

private def Owner.targets (owner : Owner) : List Target :=
  owner.contract.entrypoints.map fun entrypoint => match owner.migration? with
    | some migration => .migration owner.name migration
    | none => .call owner.name owner.contract.state entrypoint

def Resolved.targets (resolved : Resolved) (request : Request) : List Target :=
  (if request.emits .standalone then resolved.circuits.toList.map fun item =>
    .circuit item.name item.circuit else []) ++
  (resolved.selectedOwners request).toList.flatMap Owner.targets

def gate (expected : Except Diagnostic Native.Expected) (bytes : Bytes) : Prop :=
  ∃ tree want, parseWithLimit circuitByteLimit bytes = .ok tree ∧ expected = .ok want ∧
    Native.validate (Zkir.optimizedExpected .rangeAndAssertions want) tree = .ok () ∧
    KeyGeneration.refusalReason? tree = none

private def circuitRefusal (target : Target) (message : String) : Refusal :=
  .plain s!"circuit file '{target.path}' is not accepted: {message}"

def checkCircuit (target : Target) (bytes : Bytes) : Except Refusal Unit :=
  match parseWithLimit circuitByteLimit bytes with
  | .error message => .error (circuitRefusal target message)
  | .ok tree => match target.expected with
    | .error diagnostic => .error (.located diagnostic)
    | .ok want =>
      match Native.validate (Zkir.optimizedExpected .rangeAndAssertions want) tree with
      | .error message => .error (circuitRefusal target message)
      | .ok () => match KeyGeneration.refusalReason? tree with
        | some message => .error (circuitRefusal target message)
        | none => .ok ()

theorem checkCircuit_gate {target : Target} {bytes : Bytes}
    (accepted : checkCircuit target bytes = .ok ()) : gate target.expected bytes := by
  unfold checkCircuit at accepted
  split at accepted
  · contradiction
  · rename_i tree parsed
    split at accepted
    · contradiction
    · rename_i want expected
      split at accepted
      · contradiction
      · rename_i valid
        split at accepted
        · contradiction
        · rename_i key
          exact ⟨tree, want, parsed, expected, valid, key⟩

end Noctium.Compile
