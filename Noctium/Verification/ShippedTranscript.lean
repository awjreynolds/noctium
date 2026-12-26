import Noctium.Verification.ShippedApplicability
import Noctium.Verification.ShippedEntrypoint

/-! What the public groups of a shipped scalar call fix. A satisfying assignment
publishes the fields of the operations that the compiled plan names, and those
fields belong to no other operations. So whoever produced a transcript,
operations that fit the relation are the operations of the plan. The relation
also keeps every circuit input in its source range. -/

namespace Noctium.Verification.ShippedTranscript

open Lean Backend NativeRelation NativeRelationJson ScalarNormalization
open GenericStateEffectFold (unguarded_read_scope)
open ScalarGuardedPlanAdmission (ScalarEffect)
open ShippedRewrites (defaultRewrites)

/-- The published fields hold a slot as a one-byte key and an insertion depth in
the low half of the opcode byte, and a cell names its width, so they determine
the operation only if these fit. -/
def Fits : NativeState.Op → Prop
  | .index slot _ => slot < 256
  | .mapIndex slot key => slot < 256 ∧ key.Fits
  | .push held _ | .popeq held => held.Fits
  | .insert levels => levels < 16
  | _ => True

instance (op : NativeState.Op) : Decidable (Fits op) := by
  cases op <;> unfold Fits <;> infer_instance

private theorem scalar_inj {left right : Nat} (leftFits : left < Field.modulus)
    (rightFits : right < Field.modulus) (same : scalar left = scalar right) : left = right := by
  have := congrArg Fin.val same
  simpa [scalar, Nat.mod_eq_of_lt leftFits, Nat.mod_eq_of_lt rightFits] using this

private theorem cell_inj {left right : NativeState.Cell} (leftFits : left.Fits)
    (rightFits : right.Fits) (same : left.fields = right.fields) : left = right := by
  obtain ⟨leftAlignment, leftValue⟩ := left
  obtain ⟨rightAlignment, rightValue⟩ := right
  simp only [NativeState.Cell.fields, List.cons.injEq, true_and, and_true] at same
  obtain ⟨tag, rfl⟩ := same
  have wide : 32 < Field.modulus - 2 := by decide
  have tagFits : Field.modulus - 2 < Field.modulus := by decide
  cases leftAlignment with
  | field =>
    cases rightAlignment with
    | field => rfl
    | bytes width =>
      simp only [NativeState.Cell.Fits] at rightFits
      have equal := scalar_inj tagFits (by omega) tag
      omega
  | bytes width =>
    simp only [NativeState.Cell.Fits] at leftFits
    cases rightAlignment with
    | field =>
      have equal := scalar_inj (by omega) tagFits tag
      omega
    | bytes other =>
      simp only [NativeState.Cell.Fits] at rightFits
      rw [scalar_inj (by omega) (by omega) tag]

/-- The opcode of an operation as a number. -/
private def opcode : NativeState.Op → Nat
  | .push _ storage => if storage then 0x11 else 0x10
  | .popeq _ => 0x0c
  | .dup => 0x30
  | .index _ path => if path then 0x70 else 0x50
  | .mapIndex _ _ => 0x51
  | .member => 0x18
  | .insert levels => 0x90 + levels

private theorem fields_opcode (op : NativeState.Op) :
    op.fields.head? = some (scalar (opcode op)) := by
  cases op <;> rfl

private theorem opcode_small {op : NativeState.Op} (fits : Fits op) : opcode op < 0xa0 := by
  cases op <;> simp only [opcode, Fits] at * <;> try split
  all_goals omega

private theorem slotKey_inj {left right : Nat} (leftFits : left < 256) (rightFits : right < 256)
    (same : (NativeState.slotKey left).fields = (NativeState.slotKey right).fields) :
    left = right := by
  have wide : 256 < Field.modulus := by decide
  simp only [NativeState.slotKey, NativeState.sized, NativeState.Cell.fields, List.cons.injEq,
    true_and, and_true] at same
  exact scalar_inj (Nat.lt_trans leftFits wide) (Nat.lt_trans rightFits wide) same

private theorem fields_inj {left right : NativeState.Op} (leftFits : Fits left)
    (rightFits : Fits right) (same : left.fields = right.fields) : left = right := by
  have wide : 0xa0 < Field.modulus := by decide
  have code : opcode left = opcode right := by
    have heads := congrArg List.head? same
    rw [fields_opcode, fields_opcode, Option.some.injEq] at heads
    exact scalar_inj (Nat.lt_trans (opcode_small leftFits) wide)
      (Nat.lt_trans (opcode_small rightFits) wide) heads
  cases left <;> cases right <;> simp only [opcode, Fits] at code leftFits rightFits <;>
    simp only [NativeState.Op.fields, List.cons_append, List.nil_append, List.cons.injEq,
      and_true, true_and] at same
  case push.push leftValue leftStored rightValue rightStored =>
    have stored : leftStored = rightStored := by
      cases leftStored <;> cases rightStored <;> simp_all
    rw [cell_inj leftFits rightFits same.2, stored]
  case popeq.popeq => rw [cell_inj leftFits rightFits same]
  case index.index leftSlot leftPath rightSlot rightPath =>
    have paths : leftPath = rightPath := by
      cases leftPath <;> cases rightPath <;> simp_all
    rw [slotKey_inj leftFits rightFits same.2, paths]
  case mapIndex.mapIndex =>
    obtain ⟨slots, keys⟩ := List.append_inj same rfl
    rw [slotKey_inj leftFits.1 rightFits.1 slots, cell_inj leftFits.2 rightFits.2 keys]
  case insert.insert => rw [Nat.add_left_cancel code]
  all_goals first
    | rfl
    | (split at code <;> omega)
    | (split at code <;> split at code <;> omega)
    | omega

/-- The fields of an operation say where they end. -/
private theorem fields_prefix {left right : NativeState.Op} (leftFits : Fits left)
    (rightFits : Fits right) {leftRest rightRest : List Scalar}
    (same : left.fields ++ leftRest = right.fields ++ rightRest) :
    left = right ∧ leftRest = rightRest := by
  have wide : 0xa0 < Field.modulus := by decide
  have code : opcode left = opcode right := by
    have heads := congrArg List.head? same
    rw [List.head?_append, List.head?_append, fields_opcode, fields_opcode, Option.some_or,
      Option.some_or, Option.some.injEq] at heads
    exact scalar_inj (Nat.lt_trans (opcode_small leftFits) wide)
      (Nat.lt_trans (opcode_small rightFits) wide) heads
  have length : left.fields.length = right.fields.length := by
    cases left <;> cases right <;>
      simp only [NativeState.Op.fields, NativeState.Cell.fields, List.length_cons, List.length_nil,
        List.length_append] <;>
      simp only [opcode] at code <;>
      first | omega | (split at code <;> omega) | (split at code <;> split at code <;> omega)
  obtain ⟨fields, rest⟩ := List.append_inj same length
  exact ⟨fields_inj leftFits rightFits fields, rest⟩

/-- The flat public vector determines the operations. No group boundary is needed. -/
theorem flat_inj {left right : List NativeState.Op} (leftFits : ∀ op ∈ left, Fits op)
    (rightFits : ∀ op ∈ right, Fits op)
    (same : (NativeState.groups left).flatten = (NativeState.groups right).flatten) :
    left = right := by
  have some_field (op : NativeState.Op) (rest : List Scalar) : op.fields ++ rest ≠ [] := by
    cases op <;> simp [NativeState.Op.fields]
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons other others => exact (some_field _ _ same.symm).elim
  | cons op rest ih =>
    cases right with
    | nil => exact (some_field _ _ same).elim
    | cons other others =>
      obtain ⟨rfl, tail⟩ := fields_prefix (leftFits op (by simp)) (rightFits other (by simp)) same
      rw [ih (fun op inside => leftFits op (by simp [inside]))
        (fun op inside => rightFits op (by simp [inside])) tail]

/-- `Fits` for an operation of the compiled plan. -/
def planFits : Impact.Op → _root_.Bool
  | .index slot _ | .mapIndex slot _ => decide (slot < 256)
  | .insert levels => decide (levels < 16)
  | _ => _root_.Bool.true

/-- An operation of a fitting plan fits on every assignment. -/
theorem evalOp_fits {ctx : EvalContext} {env : EvalEnv} {operation : Impact.Op}
    {native : NativeState.Op} (fits : planFits operation = _root_.Bool.true)
    (evaluated : GenericStateOps.evalOp ctx env operation = .ok native) : Fits native := by
  unfold GenericStateOps.evalOp at evaluated
  split at evaluated <;> try (cases evaluated; done)
  case h_3 slot key =>
    cases found : GenericStateOps.evalAligned ctx env key <;>
      simp only [found, Bind.bind, Except.bind] at evaluated <;> cases evaluated
    exact ⟨of_decide_eq_true fits, GenericStateOps.evalAligned_fits found⟩
  case h_4 value stored =>
    cases found : GenericStateOps.evalAligned ctx env value <;>
      simp only [found, Bind.bind, Except.bind] at evaluated <;> cases evaluated
    exact GenericStateOps.evalAligned_fits found
  case h_5 value =>
    cases found : GenericStateOps.evalAligned ctx env value <;>
      simp only [found, Bind.bind, Except.bind] at evaluated <;> cases evaluated
    exact GenericStateOps.evalAligned_fits found
  all_goals
    cases evaluated
    first | trivial | exact of_decide_eq_true fits

/-- The operations of a fitting plan fit on every assignment. -/
theorem evaluated_fits {ctx : EvalContext} {env : EvalEnv} {plan : Impact.Plan}
    {native : List NativeState.Op} (fitting : plan.operations.all planFits = _root_.Bool.true)
    (evaluated : GenericStateOps.evalPlan ctx env plan = .ok native) :
    ∀ op ∈ native, Fits op := by
  unfold GenericStateOps.evalPlan at evaluated
  generalize plan.operations = operations at fitting evaluated
  induction operations generalizing native with
  | nil => cases evaluated; simp
  | cons operation rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at fitting
    rw [List.mapM_cons] at evaluated
    cases head : GenericStateOps.evalOp ctx env operation with
    | error message => simp [head, Bind.bind, Except.bind] at evaluated
    | ok first =>
      cases tail : rest.mapM (GenericStateOps.evalOp ctx env) with
      | error message => simp [head, tail, Bind.bind, Except.bind] at evaluated
      | ok others =>
        simp only [head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure,
          Except.ok.injEq] at evaluated
        subst evaluated
        refine List.forall_mem_cons.mpr ⟨?_, ih fitting.2 tail⟩
        exact evalOp_fits fitting.1 head

/-- A satisfying assignment publishes exactly the groups of the operations that
the plan names. In particular the plan evaluates: the relation itself bounds the
reads and enforces every condition that an operand needs. -/
theorem satisfied_operations (state : List StateDecl) [FlatRoot state]
    (sourceEntry : Entrypoint) (shipped : Json) (call : ScalarCall)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values : EvalEnv) (assignment : NativeRelation.Assignment)
    (streams : InputStreams) (publicGroups : List (List Scalar))
    (admittedInputs : CanonicalInputs sourceEntry.circuit values assignment)
    (circuitScope : ScalarCircuitAdmission sourceEntry.circuit)
    (effects : ∀ effect ∈ sourceEntry.effects, ScalarEffect state effect)
    (alwaysActive : sourceEntry.effectGuards.all Option.isNone = _root_.Bool.true)
    (lowered : Zkir.lowerEntrypoint state sourceEntry defaultRewrites = .ok shipped)
    (decoded : decodeScalarCall shipped = .ok call)
    (rows : Array Json) (rowsParsed : Native.arrayField shipped "instructions" = .ok rows)
    (profile : ScalarValidationOpcodeProfile.checkedScalarOpcodeProfile
      rows.toList.zipIdx call.body.instructions = _root_.Bool.true)
    (satisfies : CircuitSatisfies hash call.body streams assignment publicGroups)
    (plan : Impact.Plan)
    (planAccepted : Impact.lower state (Passes.pruneEntrypoint sourceEntry) = .ok plan)
    (scalarSchema : ∀ expected,
      Native.expectedEntrypoint state (Passes.pruneEntrypoint sourceEntry) = .ok expected →
      (∀ required ∈ expected.rawInputs ++ expected.inputs,
        required.ty.isForeign = _root_.Bool.false) ∧
      (∀ required ∈ expected.inputs, required.activityGuard = none))
    (activeGroups : ∀ expected,
      Native.expectedEntrypoint state (Passes.pruneEntrypoint sourceEntry) = .ok expected →
      expected.groupGuards = List.replicate expected.groups.length (.constant 1)) :
    ∃ native, (do
      let outputs ← sourceEntry.circuit.outputs.mapM (evalOutput ctx values)
      let reads ← GenericStateInputValues.decodeReads
        (plan.reads.drop (Impact.publicInputReadCount sourceEntry.circuit.inputs)) assignment
      GenericStateOps.evalPlan ctx ((outputs ++ values) ++ reads) plan) = .ok native ∧
      NativeState.groups native = publicGroups := by
  let ep := Passes.pruneEntrypoint sourceEntry
  have scalarEffects := ScalarGuardedActivityAdmission.scalar_state_effects_of_admitted
    state sourceEntry.effects effects
  have guardScope : ∀ condition, some condition ∈ ep.effectGuards → ScalarExpression condition := by
    intro condition inside
    simpa using List.all_eq_true.mp alwaysActive (some condition) inside
  have scalarOps := ScalarGuardedPlanAdmission.lower_admitted_ops state ep plan planAccepted
    (ScalarCellPublicFields.canonical_inputs_scalar_compatible sourceEntry.circuit values assignment
      admittedInputs) effects guardScope
  have plainReads :=
    (ScalarGuardedReadAdmission.lower_read_admission state ep plan planAccepted effects).1
  obtain ⟨distinctReads, separateReads⟩ := ScalarStateSoundness.actual_read_name_scope state ep plan
    planAccepted alwaysActive scalarEffects
  have inputSchema := fun expected accepted => (scalarSchema expected accepted).1
  obtain ⟨frame, outputs, readValues, source, readDecoded, _, typedPlan, _, _, _, frameAccepted⟩ :=
    ScalarSourceFrame.lowerEntrypoint_sourceFrame_and_guards state sourceEntry defaultRewrites ctx
      hash implementation values assignment streams publicGroups shipped call rows plan lowered
      decoded rowsParsed profile satisfies planAccepted inputSchema admittedInputs circuitScope
      plainReads separateReads distinctReads
      (GuardedPlanAssertions.lower_plan_guards_scalar state ep plan planAccepted effects guardScope)
  obtain ⟨expected, expectedAccepted, requirements⟩ :=
    RangeDedupAcceptedEntrypoint.lowerEntrypoint_scalarCall_sourceRequirements
      defaultRewrites lowered decoded rowsParsed profile inputSchema
  obtain ⟨assertions, bounds, _⟩ := requirements satisfies
  obtain ⟨_, groupExpected, _, acceptedGroups, payloads⟩ :=
    RangeDedupAcceptedEntrypoint.lowerEntrypoint_scalarCall_impactPayloads
      defaultRewrites lowered decoded rowsParsed profile inputSchema
      (fun expected accepted => (scalarSchema expected accepted).2)
  cases Except.ok.inj (acceptedGroups.symm.trans expectedAccepted)
  obtain ⟨_, collectedBounds, collectedAssertions, normalized, collected, boundMembers,
    assertionMembers⟩ := GenericStateCircuitParts.expectedEntrypoint_operations
      state ep expected plan planAccepted expectedAccepted
      (ScalarSourceFrame.plain_scalar_read_scope ep plan fun found inside =>
        ⟨(plainReads found inside).1, (plainReads found inside).2.1⟩)
  cases Except.ok.inj (normalized.symm.trans frameAccepted)
  obtain ⟨native, evaluated, nativeGroups⟩ :=
    ScalarImpactOperationMeaning.collectPlan_scalar_schedule
      state ep plan planAccepted ctx hash implementation assignment frame.1
      ((outputs ++ values) ++ readValues) typedPlan frame.2.1 expected.groups collectedBounds
      collectedAssertions (fun operation inside => (scalarOps operation inside).1)
      (fun operation inside => (scalarOps operation inside).2.1)
      (fun operation inside => (scalarOps operation inside).2.2 ctx _ implementation.modulus)
      (fun bound inside => bounds bound (boundMembers bound inside))
      (fun term inside => assertions term (assertionMembers term inside)) collected
  refine ⟨native, ?_, ?_⟩
  · simpa only [(circuit_run_steps ctx sourceEntry.circuit values outputs source).2, readDecoded,
      Bind.bind, Except.bind] using evaluated
  · exact (ShippedWitness.active_payloads hash assignment expected
      (activeGroups expected expectedAccepted) expected.groups.length 0 publicGroups
      (NativeState.groups native) (by simp) (by simpa using nativeGroups)
      (payloads satisfies)).symm

private theorem find_named {inputs : List Input} (distinct : (inputs.map (·.name)).Nodup)
    {input : Input} (inside : input ∈ inputs) :
    inputs.find? (·.name == input.name) = some input := by
  induction inputs with
  | nil => cases inside
  | cons head rest ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp inside with rfl | later
    · simp
    · have other : head.name ≠ input.name := fun same =>
        distinct.1 (same ▸ List.mem_map_of_mem later)
      rw [List.find?_cons_of_neg (by simpa using other)]
      exact ih distinct.2 later

/-- The input requirements of an accepted entrypoint keep every circuit input in
its source range, whether it is an argument of the call or private to it. -/
theorem required_ranges {state : List StateDecl} [FlatRoot state] {sourceEntry : Entrypoint}
    {assignment : NativeRelation.Assignment} {expected : Native.Expected}
    (applicable : ShippedApplicability.inputsApplicable sourceEntry.circuit = _root_.Bool.true)
    (expectedAccepted :
      Native.expectedEntrypoint state (Passes.pruneEntrypoint sourceEntry) = .ok expected)
    (schema : ∀ required ∈ expected.rawInputs ++ expected.inputs,
      required.ty.isForeign = _root_.Bool.false)
    (ranges : ∀ required ∈ expected.rawInputs ++ expected.inputs,
      required.ty.isForeign = _root_.Bool.false →
      required.canonicalJubjubScalar = _root_.Bool.false →
      (assignment required.identifier).val ≤ Native.sourceMaximum required.ty) :
    ∀ input ∈ sourceEntry.circuit.inputs,
      (assignment ("%input_" ++ input.name)).val ≤ Native.sourceMaximum input.ty := by
  let ep := Passes.pruneEntrypoint sourceEntry
  simp only [ShippedApplicability.inputsApplicable, Bool.and_eq_true, List.all_eq_true]
    at applicable
  obtain ⟨unique, scalars⟩ := applicable
  have distinct := GenericStateKeys.nodup_of_eraseDups_length_eq _ (beq_iff_eq.mp unique)
  intro input inside
  let required : Native.InputRequirement :=
    {identifier := "%input_" ++ input.name, visibility := input.visibility, ty := input.ty}
  have shape : Native.Input.requirements input = [required] ∧
      Native.Input.callArgumentRequirements input = [required] := by
    have scalar := scalars input inside
    obtain ⟨name, ty, visibility, span⟩ := input
    cases ty <;> first | exact ⟨rfl, rfl⟩ | (cases scalar; done)
  by_cases argument : input.name ∈ ep.callInputs
  · have listed : required ∈ expected.rawInputs := by
      rw [GenericStateCircuitParts.expectedEntrypoint_rawInputs state ep expected expectedAccepted]
      refine List.mem_flatMap.mpr ⟨input, ?_, shape.2 ▸ List.mem_singleton.mpr rfl⟩
      exact List.mem_filterMap.mpr ⟨input.name, argument, find_named distinct inside⟩
    have there := List.mem_append_left expected.inputs listed
    exact ranges required there (schema required there) rfl
  · obtain ⟨emitted, listed, same⟩ :=
      GenericStateCircuitParts.expectedEntrypoint_initialInputCore state ep expected
        expectedAccepted required (List.mem_flatMap.mpr ⟨input,
          List.mem_filter.mpr ⟨inside, by simpa using argument⟩,
          shape.1 ▸ List.mem_singleton.mpr rfl⟩)
    simp only [GenericStateCircuitParts.inputRequirementCore, Prod.mk.injEq] at same
    obtain ⟨identifier, _, type, canonical⟩ := same
    have there := List.mem_append_right expected.rawInputs listed
    have range := ranges emitted there (schema emitted there) canonical
    rwa [identifier, type] at range

/-- A satisfying assignment keeps every circuit input within its source range. -/
theorem satisfied_ranges {state : List StateDecl} [FlatRoot state] {sourceEntry : Entrypoint}
    {shipped : Json}
    {call : ScalarCall} {hash : Hash} {assignment : NativeRelation.Assignment}
    {streams : InputStreams} {publicGroups : List (List Scalar)} {rows : Array Json}
    (applicable : ShippedApplicability.inputsApplicable sourceEntry.circuit = _root_.Bool.true)
    (lowered : Zkir.lowerEntrypoint state sourceEntry defaultRewrites = .ok shipped)
    (decoded : decodeScalarCall shipped = .ok call)
    (rowsParsed : Native.arrayField shipped "instructions" = .ok rows)
    (profile : ScalarValidationOpcodeProfile.checkedScalarOpcodeProfile
      rows.toList.zipIdx call.body.instructions = _root_.Bool.true)
    (scalarSchema : ∀ expected,
      Native.expectedEntrypoint state (Passes.pruneEntrypoint sourceEntry) = .ok expected →
      ∀ required ∈ expected.rawInputs ++ expected.inputs,
        required.ty.isForeign = _root_.Bool.false)
    (satisfies : CircuitSatisfies hash call.body streams assignment publicGroups) :
    ∀ input ∈ sourceEntry.circuit.inputs,
      (assignment ("%input_" ++ input.name)).val ≤ Native.sourceMaximum input.ty := by
  obtain ⟨expected, expectedAccepted, requirements⟩ :=
    RangeDedupAcceptedEntrypoint.lowerEntrypoint_scalarCall_sourceRequirements
      defaultRewrites lowered decoded rowsParsed profile scalarSchema
  exact required_ranges applicable expectedAccepted (scalarSchema expected expectedAccepted)
    (requirements satisfies).2.2

end Noctium.Verification.ShippedTranscript
