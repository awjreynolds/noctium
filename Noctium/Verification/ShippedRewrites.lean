import Noctium.Verification.RangeDedup
import Noctium.Verification.NativeRelationInstructionProjection
import Noctium.Verification.ScalarCallHeaderProjection
import Noctium.Verification.ScalarCallInstructionProjection

/-! The default build runs the range pass and then the assertion pass. This
file composes both passes over accepted production lowerings, so a theorem
about the build with rewrites off also describes the artifact that ships. -/

namespace Noctium.Verification.ShippedRewrites

open Lean Backend NativeRelation NativeRelationJson
open RangeDedup (nonRange nonAssert)

/-- The mode an ordinary build selects when no rewrite
option is given. The replay script compares its bytes with the CLI. -/
abbrev defaultRewrites : Zkir.Rewrites := .rangeAndAssertions

/-- The rewrite pipeline of `defaultRewrites`, in production order. -/
def rewrittenRows (rows : Array Json) : Array Json :=
  Backend.RangeDedup.removeDuplicateAssertions (Backend.RangeDedup.run rows)

/-- Range checks and assertions carry no input, Impact group or output. -/
private def observed (instruction : Instruction) : _root_.Bool :=
  nonRange instruction && nonAssert instruction

private theorem filterMap_observed (instructions : List Instruction)
    (observe : Instruction → Option α)
    (silent : ∀ instruction, observed instruction = false → observe instruction = none) :
    (instructions.filter observed).filterMap observe = instructions.filterMap observe := by
  induction instructions with
  | nil => rfl
  | cons instruction rest ih =>
    cases kept : observed instruction <;>
      simp [List.filterMap_cons, kept, ih, silent instruction]

private theorem flatMap_observed (instructions : List Instruction)
    (observe : Instruction → List α)
    (silent : ∀ instruction, observed instruction = false → observe instruction = []) :
    (instructions.filter observed).flatMap observe = instructions.flatMap observe := by
  induction instructions with
  | nil => rfl
  | cons instruction rest ih =>
    cases kept : observed instruction <;> simp [kept, ih, silent instruction]

/-- Programs with the same constraints and the same ordered observations have
the same satisfying assignments, streams, groups and returns. -/
private theorem satisfies_iff {left right : Program}
    (same : left.instructions.filter observed = right.instructions.filter observed)
    (holds : ∀ hash witness,
      (∀ instruction ∈ left.instructions, instruction.Holds hash witness) ↔
        (∀ instruction ∈ right.instructions, instruction.Holds hash witness)) :
    ∀ hash streams witness groups returns,
      Satisfies hash left streams witness groups returns ↔
        Satisfies hash right streams witness groups returns := by
  intro hash streams witness groups returns
  have inputs (visibility : Visibility) :
      left.inputValues visibility witness = right.inputValues visibility witness := by
    unfold Program.inputValues
    rw [← filterMap_observed left.instructions, ← filterMap_observed right.instructions, same] <;>
      intro instruction dropped <;> cases instruction <;> simp_all [observed, nonRange, nonAssert]
  have impact : left.groups witness = right.groups witness := by
    unfold Program.groups
    rw [← filterMap_observed left.instructions, ← filterMap_observed right.instructions, same] <;>
      intro instruction dropped <;> cases instruction <;> simp_all [observed, nonRange, nonAssert]
  have outputs : left.returns witness = right.returns witness := by
    unfold Program.returns
    rw [← flatMap_observed left.instructions, ← flatMap_observed right.instructions, same] <;>
      intro instruction dropped <;> cases instruction <;> simp_all [observed, nonRange, nonAssert]
  constructor
  · rintro ⟨constraints, publicInputs, privateInputs, publicGroups, results⟩
    exact ⟨(holds hash witness).mp constraints, (inputs _) ▸ publicInputs,
      (inputs _) ▸ privateInputs, impact ▸ publicGroups, outputs ▸ results⟩
  · rintro ⟨constraints, publicInputs, privateInputs, publicGroups, results⟩
    exact ⟨(holds hash witness).mpr constraints, (inputs _) ▸ publicInputs,
      (inputs _) ▸ privateInputs, impact ▸ publicGroups, outputs ▸ results⟩

/-- Both default passes together preserve decoding, every constraint and the
ordered observations of one decoded instruction array. -/
theorem rewrittenRows_preserve (rows : Array Json) (left right : Program)
    (source : rows.toList.mapM decodeInstruction = .ok left.instructions)
    (rewritten : (rewrittenRows rows).toList.mapM decodeInstruction = .ok right.instructions) :
    ∀ hash streams witness groups returns,
      Satisfies hash left streams witness groups returns ↔
        Satisfies hash right streams witness groups returns := by
  obtain ⟨ranged, rangedDecoded, rangeOrder, rangeHolds⟩ :=
    RangeDedup.preserves_decoded rows left.instructions source
  obtain ⟨final, finalDecoded, assertOrder, assertHolds⟩ :=
    RangeDedup.removeDuplicateAssertions_preserves_decoded _ ranged rangedDecoded
  cases Except.ok.inj (finalDecoded.symm.trans rewritten)
  apply satisfies_iff
  · have split (instructions : List Instruction) :
        instructions.filter observed = (instructions.filter nonRange).filter nonAssert := by
      rw [List.filter_filter]
      exact List.filter_congr fun _ _ => Bool.and_comm _ _
    have commuted (instructions : List Instruction) :
        instructions.filter observed = (instructions.filter nonAssert).filter nonRange := by
      rw [List.filter_filter]
      rfl
    rw [split, ← rangeOrder, ← split, commuted, ← assertOrder, ← commuted]
  · intro hash witness
    exact ((assertHolds hash witness).trans (rangeHolds hash witness)).symm

/-- The two accepted ledger lowerings of one entrypoint share the plan and the
source schedule, and the shipped rows are the default passes over the rows
emitted with rewrites off. -/
theorem lowerEntrypoint_shipped_rows {state : List StateDecl} {entry : Entrypoint}
    {baseline shipped : Json}
    (rewritesOff : Zkir.lowerEntrypoint state entry = .ok baseline)
    (lowered : Zkir.lowerEntrypoint state entry defaultRewrites = .ok shipped) :
    ∃ plan expected rows,
      Impact.lowerLedger state (Passes.pruneEntrypoint entry) = .ok plan ∧
      Native.expectedEntrypoint state (Passes.pruneEntrypoint entry) = .ok expected ∧
      Native.validate expected baseline = .ok () ∧
      Native.validate {expected with assertions := expected.assertions.eraseDups} shipped =
        .ok () ∧
      Native.arrayField baseline "instructions" = .ok rows ∧
      Native.arrayField shipped "instructions" = .ok (rewrittenRows rows) := by
  obtain ⟨plan, expected, planned, schedule, baselineValid, baselineRows⟩ :=
    Zkir.lowerEntrypoint_validation_and_instructions state entry baseline rewritesOff
  obtain ⟨otherPlan, otherExpected, otherPlanned, otherSchedule, shippedValid, shippedRows⟩ :=
    Zkir.lowerEntrypoint_validation_and_instructions_with_rewrites state entry defaultRewrites
      shipped lowered
  cases Except.ok.inj (otherPlanned.symm.trans planned)
  cases Except.ok.inj (otherSchedule.symm.trans schedule)
  exact ⟨plan, expected, _, planned, schedule, baselineValid, shippedValid, baselineRows,
    shippedRows⟩

/-- For any entrypoint whose two lowerings decode as scalar calls, the shipped
relation and the relation built with rewrites off take the same ordered call
arguments and accept exactly the same executions. Guards, returns and the
source expression fragment are unrestricted here. -/
theorem shipped_entrypoint_relation_iff {state : List StateDecl} {entry : Entrypoint}
    {baseline shipped : Json} {baselineCall shippedCall : ScalarCall}
    (rewritesOff : Zkir.lowerEntrypoint state entry = .ok baseline)
    (lowered : Zkir.lowerEntrypoint state entry defaultRewrites = .ok shipped)
    (baselineDecoded : decodeScalarCall baseline = .ok baselineCall)
    (decoded : decodeScalarCall shipped = .ok shippedCall) :
    shippedCall.arguments = baselineCall.arguments ∧
      ∀ hash streams witness groups returns,
        Satisfies hash baselineCall.body streams witness groups returns ↔
          Satisfies hash shippedCall.body streams witness groups returns := by
  obtain ⟨_, _, rows, _, _, baselineValid, shippedValid, baselineRows, shippedRows⟩ :=
    lowerEntrypoint_shipped_rows rewritesOff lowered
  constructor
  · exact (ScalarCallHeaderProjection.validate_decodeScalarCall_header_names
      shippedValid decoded).trans
        (ScalarCallHeaderProjection.validate_decodeScalarCall_header_names
          baselineValid baselineDecoded).symm
  · have project {rewrites : Zkir.Rewrites} {json : Json} {call : ScalarCall} {found : Array Json}
        (accepted : Zkir.lowerEntrypoint state entry rewrites = .ok json)
        (parsed : decodeScalarCall json = .ok call)
        (instructions : Native.arrayField json "instructions" = .ok found) :
        found.toList.mapM decodeInstruction = .ok call.body.instructions := by
      obtain ⟨fields, fieldsParsed, wellFormed⟩ :=
        ScalarCallInstructionProjection.lowerEntrypoint_root_fields_wf rewrites accepted
      obtain ⟨actual, actualParsed, actualDecoded⟩ :=
        ScalarCallInstructionProjection.decodeScalarCall_instructionProjection_of_wf
          parsed fields fieldsParsed wellFormed
      cases Except.ok.inj (actualParsed.symm.trans instructions)
      exact actualDecoded
    exact rewrittenRows_preserve rows _ _ (project rewritesOff baselineDecoded baselineRows)
      (project lowered decoded shippedRows)

private theorem bind_ok {ε α β : Type} {first : Except ε α} {next : α → Except ε β}
    {result : β} :
    (first >>= next) = .ok result ↔ ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

/-- The accepted standalone default lowering carries the rewritten rows of the
production body. -/
theorem lowerCircuit_shipped_rows {circuit : Circuit} {shipped : Json}
    (lowered : Zkir.lowerCircuit circuit defaultRewrites = .ok shipped) :
    Native.arrayField shipped "instructions" =
      .ok (rewrittenRows
        ((Zkir.lowerBody (Passes.pruneCircuit circuit)).run {}).2.instructions) := by
  simp only [Zkir.lowerCircuit, bind_ok] at lowered
  rcases lowered with ⟨_, _, _, _, _, _, _, _, gate⟩
  cases produced : (Zkir.lowerBody (Passes.pruneCircuit circuit)).run {} with
  | mk value final =>
    simp only [produced, bind_ok] at gate
    rcases gate with ⟨_, _, accepted⟩
    obtain ⟨rfl, _⟩ := (Zkir.validateProduced_ok _ _ _ _).mp accepted
    rw [Zkir.LowerState.instructions, show rewrittenRows (final.rows.map Zkir.Emitted.write) = _ from
      (Zkir.optimizedRows_write defaultRewrites final.rows).symm]
    rfl

/-- The standalone form of `shipped_entrypoint_relation_iff`. -/
theorem shipped_circuit_relation_iff {circuit : Circuit} {baseline shipped : Json}
    {baselineRelation shippedRelation : Program}
    (rewritesOff : Zkir.lowerCircuit circuit = .ok baseline)
    (lowered : Zkir.lowerCircuit circuit defaultRewrites = .ok shipped)
    (baselineDecoded : decode baseline = .ok baselineRelation)
    (decoded : decode shipped = .ok shippedRelation) :
    ∀ hash streams witness groups returns,
      Satisfies hash baselineRelation streams witness groups returns ↔
        Satisfies hash shippedRelation streams witness groups returns := by
  obtain ⟨rows, parsed, rowsDecoded⟩ :=
    NativeRelationInstructionProjection.decode_instructionProjection baselineDecoded
  cases Except.ok.inj
    (parsed.symm.trans (Zkir.lowerCircuit_instructions circuit baseline rewritesOff))
  obtain ⟨final, finalParsed, finalDecoded⟩ :=
    NativeRelationInstructionProjection.decode_instructionProjection decoded
  cases Except.ok.inj (finalParsed.symm.trans (lowerCircuit_shipped_rows lowered))
  exact rewrittenRows_preserve _ _ _ rowsDecoded finalDecoded

end Noctium.Verification.ShippedRewrites
