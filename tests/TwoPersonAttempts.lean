import proofs.TwoPersonAttempts
import proofs.TwoPersonBlind

namespace TwoPersonBlind
open TwoPersonRules
open EitherKeyRules (Bytes32 CodeHash secretTape context)
open Noctium.Verification.NativeRelation (Hash bit)

variable {H : CodeHash} {A B : Bytes32}

theorem source_history {events after}
    (calls : SourceAttempts names TwoCodeRelease H A B events after) :
    ∃ history s, Stores names after s ∧
      Follows H A B (arguments names) (fun released_ => [.bool released_]) events history s ∧
      (released s = true ↔ BothAccepted H A B history) := by
  obtain ⟨history, s, stores, follows⟩ := calls.follows sourceRules
  exact ⟨history, s, stores, follows, follows.released_iff⟩

theorem circuit_history {events final}
    (calls : CircuitAttempts names TwoCodeRelease CircuitBytes.circuit H A B events final) :
    ∃ history s, final = machine s ∧
      Follows H A B secretTape (fun released_ => [bit released_]) events history s ∧
      (released s = true ↔ BothAccepted H A B history) := by
  obtain ⟨history, s, same, follows⟩ := calls.follows firstState circuitRules
  exact ⟨history, s, same, follows, follows.released_iff⟩

def x : Bytes32 := ⟨List.replicate 32 0, by simp, by simp⟩
def y : Bytes32 := ⟨List.replicate 32 1, by simp, by simp⟩
theorem distinct : x ≠ y := fun same => absurd (congrArg Bytes32.bytes same) (by decide)

theorem accept_then_refuse_then_release : ∃ final,
    CircuitAttempts names TwoCodeRelease CircuitBytes.circuit id x y
      [(secretTape y, some [bit true]), (secretTape x, none), (secretTape x, some [bit false])]
      final := by
  obtain ⟨made, built, _⟩ := (firstState setup rfl id (context id) x y).2 distinct
  obtain ⟨view, fixed⟩ := circuitRules id
  let hash : Hash := fun _ => bit false
  have one := (fixed hash (start x y) _ distinct).mpr ⟨x, .a, ⟨rfl, rfl⟩, rfl⟩
  have again : ∀ run, run.secrets = secretTape x →
      ¬ Runs CircuitBytes.circuit id hash (mark (start x y) .a) run := by
    intro run used ran
    obtain ⟨code, who, fits, rfl⟩ := (fixed hash _ _ distinct).mp ran
    cases CellTrace.same_code used
    cases who with
    | a => cases fits.2
    | b => exact distinct fits.1
  have two := (fixed hash (mark (start x y) .a) _ distinct).mpr ⟨y, .b, ⟨rfl, rfl⟩, rfl⟩
  exact ⟨_, .accepted hash (.refused hash (.accepted hash (.initial ⟨setup, _, rfl, built⟩) one)
    again) two⟩

run_cmd CellTrace.checkAxioms [``SourceAttempts.follows, ``CircuitAttempts.follows,
  ``source_history, ``circuit_history, ``accept_then_refuse_then_release]

end TwoPersonBlind
