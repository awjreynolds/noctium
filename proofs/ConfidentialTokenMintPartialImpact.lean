import proofs.ConfidentialTokenMintProcessorReplay

namespace OpenZeppelinPort.ConfidentialTokenMintPartialImpact

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorTranscript
open ConfidentialTokenMintRustImpactRefinement

private theorem operand_value {r : RustImpactState} {a : Assignment}
    (memory : ∀ name value, r.memory name = some value → a name = value)
    {op : Operand} {value : Scalar} (found : rustRead r.memory op = some value) :
    op.read a = value := by
  cases op with
  | immediate _ => exact Option.some.inj found
  | reference name => exact memory name value found

private theorem field_values {r : RustImpactState} {a : Assignment}
    (memory : ∀ name value, r.memory name = some value → a name = value)
    {inputs : List Operand} {fields : List Scalar}
    (found : rustReadFields r.memory inputs = some fields) :
    inputs.map (·.read a) = fields := by
  induction inputs generalizing fields with
  | nil => exact Option.some.inj found
  | cons op inputs ih =>
    obtain ⟨_, head, tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, rest, doneRead⟩ := Option.bind_eq_some_iff.mp tail
    rw [List.map_cons, operand_value memory head, ih rest]
    exact Option.some.inj doneRead

private theorem step_prefix {r next : RustImpactState} {a : Assignment}
    (memory : ∀ name value, r.memory name = some value → a name = value)
    (guard : Operand) (inputs : List Operand)
    (accepted : rustImpactStep r guard inputs = some next) :
    r.transcript.drop r.cursor =
      (if guard.read a = one then inputs.map (·.read a) else []) ++
        next.transcript.drop next.cursor := by
  obtain ⟨g, guardRead, action⟩ := Option.bind_eq_some_iff.mp accepted
  rw [operand_value memory guardRead]
  by_cases off : g = zero
  · simp [off] at action
    subst next
    simp [off, zero_ne_one, rustInactive]
  by_cases onGuard : g = one
  · have ran : rustActive r inputs = some next := by
      simpa only [ite_eq_right off, ite_eq_left onGuard] using action
    obtain ⟨fields, found, tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, compared, result⟩ := Option.bind_eq_some_iff.mp tail
    cases result
    rw [ite_eq_left onGuard, field_values memory found]
    change r.transcript.drop r.cursor = fields ++ r.transcript.drop (r.cursor + fields.length)
    rw [← List.drop_drop, compareFields_sound compared, List.drop_left]
  · simp [off, onGuard] at action

private theorem row_prefix {r next : RustImpactState} {a : Assignment} {row : Row}
    (memory : ∀ name value, r.memory name = some value → a name = value)
    (accepted : rustImpactRow r row = some next) :
    r.transcript.drop r.cursor = activeFields a row ++ next.transcript.drop next.cursor := by
  cases row with
  | scalar instruction =>
    cases instruction with
    | impact guard inputs => exact step_prefix memory guard inputs accepted
    | _ => cases accepted; rfl
  | guardedImpact guard inputs =>
    exact step_prefix memory (.reference guard) inputs accepted
  | _ => cases accepted; rfl

/-- A successful partial-memory replay consumes exactly the active fields
starting at its input cursor. Only resolved wires constrain the assignment.
Inactive inputs need no memory bindings. -/
theorem partial_consumed_fields {r next : RustImpactState} {a : Assignment} {rows : List Row}
    (memory : ∀ name value, r.memory name = some value → a name = value)
    (accepted : rustImpactRows r rows = some next) :
    r.transcript.drop r.cursor = rows.flatMap (activeFields a) ++
      next.transcript.drop next.cursor := by
  induction rows generalizing r with
  | nil => cases accepted; rfl
  | cons row rows ih =>
    obtain ⟨middle, first, remaining⟩ := Option.bind_eq_some_iff.mp accepted
    have preserved : ∀ name value, middle.memory name = some value → a name = value := by
      rw [(rustImpactRow_preserves_frame first).1]
      exact memory
    rw [row_prefix memory first, ih preserved remaining, List.flatMap_cons, List.append_assoc]

end OpenZeppelinPort.ConfidentialTokenMintPartialImpact
