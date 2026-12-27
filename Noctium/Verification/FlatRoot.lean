import Noctium.Backend.Zkir

/-! The scalar ledger proofs cover a root of at most fifteen fields.

`Impact.lower` names every field by its declaration. `Impact.lowerLedger` gives the
operations that the ledger runs: the same plan up to fifteen fields, and a plan with nested
paths above that. The proofs about scalar cells and maps read the declaration indices as
positions in one root array, so they hold for the first case only. -/

namespace Noctium.Verification

open Backend

/-- The fields of the contract share one root array. -/
class FlatRoot (state : List StateDecl) : Prop where
  small : state.length ≤ Impact.rootSegmentLength

namespace FlatRoot

variable {state : List StateDecl} [FlatRoot state] {entry : Entrypoint}

theorem slot_small {slot : Nat} (inside : slot < state.length) : slot < 256 :=
  Nat.lt_of_lt_of_le inside (Nat.le_trans (small (state := state)) (by decide))

/-- In a flat root the plan of a contract is the sequence that the ledger runs. -/
theorem lowered {plan : Impact.Plan} (accepted : Impact.lowerLedger state entry = .ok plan) :
    Impact.lower state entry = .ok plan :=
  (Impact.lowerLedger_flat small entry).symm.trans accepted

/-- `Zkir.lowerEntrypoint_validation_and_instructions_with_rewrites` for a flat root. -/
theorem lowerEntrypoint_validation_and_instructions_with_rewrites (state : List StateDecl)
    [FlatRoot state] (entry : Entrypoint) (rewrites : Zkir.Rewrites) (program : Lean.Json)
    (accepted : Zkir.lowerEntrypoint state entry rewrites = .ok program) :
    ∃ plan expected, Impact.lower state (Passes.pruneEntrypoint entry) = .ok plan ∧
      Native.expectedEntrypoint state (Passes.pruneEntrypoint entry) = .ok expected ∧
      Native.validate (Zkir.optimizedExpected rewrites expected) program = .ok () ∧
      Native.arrayField program "instructions" = .ok (Zkir.optimizedInstructions rewrites
        ((Zkir.lowerEntrypointBody (Passes.pruneEntrypoint entry) plan).run {}).2.instructions) :=
    by
  obtain ⟨plan, expected, planned, rest⟩ :=
    Zkir.lowerEntrypoint_validation_and_instructions_with_rewrites state entry rewrites program
      accepted
  exact ⟨plan, expected, lowered planned, rest⟩

/-- `Zkir.lowerEntrypoint_validation_and_instructions` for a flat root. -/
theorem lowerEntrypoint_validation_and_instructions (state : List StateDecl) [FlatRoot state]
    (entry : Entrypoint) (program : Lean.Json)
    (accepted : Zkir.lowerEntrypoint state entry = .ok program) :
    ∃ plan expected, Impact.lower state (Passes.pruneEntrypoint entry) = .ok plan ∧
      Native.expectedEntrypoint state (Passes.pruneEntrypoint entry) = .ok expected ∧
      Native.validate expected program = .ok () ∧
      Native.arrayField program "instructions" =
        .ok ((Zkir.lowerEntrypointBody (Passes.pruneEntrypoint entry) plan).run {}).2.instructions :=
    by
  obtain ⟨plan, expected, planned, rest⟩ :=
    Zkir.lowerEntrypoint_validation_and_instructions state entry program accepted
  exact ⟨plan, expected, lowered planned, rest⟩

/-- `Zkir.lowerEntrypoint_instructions` for a flat root. -/
theorem lowerEntrypoint_instructions (state : List StateDecl) [FlatRoot state]
    (entry : Entrypoint) (program : Lean.Json)
    (accepted : Zkir.lowerEntrypoint state entry = .ok program) :
    ∃ plan, Impact.lower state (Passes.pruneEntrypoint entry) = .ok plan ∧
      Native.arrayField program "instructions" =
        .ok ((Zkir.lowerEntrypointBody (Passes.pruneEntrypoint entry) plan).run {}).2.instructions :=
    by
  obtain ⟨plan, planned, rows⟩ := Zkir.lowerEntrypoint_instructions state entry program accepted
  exact ⟨plan, lowered planned, rows⟩

end FlatRoot
end Noctium.Verification
