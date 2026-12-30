import proofs.TwoPersonCalls
import proofs.TwoPersonBlind

namespace TwoPersonBlind
open TwoPersonRules
open EitherKeyRules (Bytes32 CodeHash Run secretTape)
open Noctium.Verification.NativeRelation (Hash)

variable {H : CodeHash} {hash : Hash} {A B : Bytes32}

def both (H : CodeHash) (A B : Bytes32) (codes : List Bytes32) : Prop :=
  ∃ a b, a ≠ b ∧ a ∈ codes ∧ b ∈ codes ∧ H a = A ∧ H b = B

theorem accepted_release {codes : List Bytes32} {s : State}
    (history : Series H A B (codes.map fun code => (code, true)) s) :
    released s = true ↔ both H A B codes := by
  rw [rules.historyRule history]
  simp [both]

theorem source_release {args after} (calls : SourceCalls names TwoCodeRelease H A B args after) :
    ∃ (codes : List Bytes32) (s : State), args = codes.map (arguments names) ∧ Stores names after s ∧
      (released s = true ↔ both H A B codes) := by
  obtain ⟨codes, s, inputs, stored, history⟩ := calls.series sourceRules
  exact ⟨codes, s, inputs, stored, accepted_release history⟩

theorem circuit_release {runs final}
    (calls : CircuitCalls names TwoCodeRelease CircuitBytes.circuit H hash A B runs final) :
    ∃ (codes : List Bytes32) (s : State), runs.map Run.secrets = codes.map secretTape ∧
      final = machine s ∧ (released s = true ↔ both H A B codes) := by
  obtain ⟨codes, s, inputs, stored, history⟩ := calls.series firstState circuitRules
  exact ⟨codes, s, inputs, stored, accepted_release history⟩

run_cmd CellTrace.checkAxioms [``SourceCalls.series, ``CircuitCalls.series, ``source_release,
  ``circuit_release]

end TwoPersonBlind
