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

structure WrittenFile where
  path : String
  text : String
  target? : Option Target := none

def WrittenFile.bytes (file : WrittenFile) : Bytes := file.text.toUTF8.toList

def Target.Owns (target : Target) (file : WrittenFile) : Prop :=
  file.target? = some target ∧ file.path = target.path ∧ gate target.expected file.bytes

def Accepted (targets : List Target) (files : List WrittenFile) : Prop :=
  (∀ target ∈ targets, ∃ file ∈ files, target.Owns file) ∧
  (∀ file ∈ files, file.path.endsWith ".zkir" → ∃ target ∈ targets, target.Owns file) ∧
  (files.map (·.path.toLower)).Nodup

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

private def ownFile (files : List WrittenFile) (target : Target) : Except Refusal WrittenFile :=
  match files.find? (·.path == target.path) with
  | none => .error (circuitRefusal target "the file is missing")
  | some {text, ..} =>
    let file : WrittenFile := {path := target.path, text, target? := some target}
    match checkCircuit target file.bytes with
    | .error refusal => .error refusal
    | .ok () => .ok file

private theorem ownFile_owns {files : List WrittenFile} {target : Target} {file : WrittenFile}
    (found : ownFile files target = .ok file) : target.Owns file := by
  unfold ownFile at found
  split at found
  · contradiction
  · dsimp only at found
    split at found
    · contradiction
    · rename_i checked
      cases found
      exact ⟨rfl, rfl, checkCircuit_gate checked⟩

private def ownFiles (files : List WrittenFile) : List Target → Except Refusal (List WrittenFile)
  | [] => .ok []
  | target :: rest => match ownFile files target with
    | .error refusal => .error refusal
    | .ok file => match ownFiles files rest with
      | .error refusal => .error refusal
      | .ok owned => .ok (file :: owned)

private theorem ownFiles_owns {files owned : List WrittenFile} {targets : List Target}
    (found : ownFiles files targets = .ok owned) :
    (∀ target ∈ targets, ∃ file ∈ owned, target.Owns file) ∧
      ∀ file ∈ owned, ∃ target ∈ targets, target.Owns file := by
  induction targets generalizing owned with
  | nil => cases found; simp
  | cons target rest ih =>
    unfold ownFiles at found
    split at found
    · contradiction
    · rename_i file own
      split at found
      · contradiction
      · rename_i tail others
        cases found
        obtain ⟨forward, backward⟩ := ih others
        have first := ownFile_owns own
        constructor
        · intro item member
          rcases List.mem_cons.mp member with rfl | member
          · exact ⟨file, List.mem_cons_self, first⟩
          · obtain ⟨found, inside, owns⟩ := forward item member
            exact ⟨found, List.mem_cons_of_mem _ inside, owns⟩
        · intro item member
          rcases List.mem_cons.mp member with rfl | member
          · exact ⟨target, List.mem_cons_self, first⟩
          · obtain ⟨found, inside, owns⟩ := backward item member
            exact ⟨found, List.mem_cons_of_mem _ inside, owns⟩

private def isCircuit (file : WrittenFile) : Bool := file.path.endsWith ".zkir"

def complete (targets : List Target) (files : List WrittenFile) :
    Except Refusal {written : List WrittenFile // Accepted targets written} :=
  match owned : ownFiles files targets with
  | .error refusal => .error refusal
  | .ok circuits =>
    match files.find? fun file => isCircuit file && !targets.any (·.path == file.path) with
    | some stray => .error (.plain s!"circuit file '{stray.path}' belongs to no selected circuit")
    | none =>
      let written := circuits ++ files.filter (!isCircuit ·)
      if distinct : (written.map (·.path.toLower)).Nodup then
        .ok ⟨written, by
          obtain ⟨forward, backward⟩ := ownFiles_owns owned
          refine ⟨?_, ?_, distinct⟩
          · intro target member
            obtain ⟨file, inside, owns⟩ := forward target member
            exact ⟨file, List.mem_append_left _ inside, owns⟩
          · intro file member circuit
            rcases List.mem_append.mp member with inside | outside
            · exact backward file inside
            · simp [isCircuit, circuit] at outside⟩
      else .error (.plain "two written files have the same name apart from letter case")

end Noctium.Compile
