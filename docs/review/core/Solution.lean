import Noctium.Compiler
import Noctium.Verification.ImpactOpcodeSchedule
import Noctium.Verification.NativeSchedule

namespace Noctium.Backend.Impact

theorem fieldsBody (op : Op) : op.fields = op.fieldGroups.flatten := rfl

theorem checkpointGroup : Op.checkpoint.fieldGroups = [[.native 0xff]] := rfl

theorem appendCheckpoint (state : List StateDecl) (plan : Plan) :
    appendEffect state .checkpoint plan =
      .ok {plan with operations := plan.operations ++ [.checkpoint]} := rfl

theorem checkedNames (state : List StateDecl) (ep : Entrypoint) (plan : Plan) (ends : List Nat)
    (ok : lowerWithEffectBoundaries state ep = .ok (plan, ends)) :
    (sourceNames ep).any (·.startsWith "_noctium_") = Bool.false :=
  lowerWithEffectBoundaries_sourceNamesChecked state ep plan ends ok

theorem lowerBody (state : List StateDecl) (ep : Entrypoint) :
    lower state ep = (lowerWithEffectBoundaries state ep).map Prod.fst := rfl

theorem nestPlanBody (state : List StateDecl) (ep : Entrypoint) (plan : Plan) :
    nestPlan state ep plan =
      (plan.nestRoot state.length).mapError fun message => {span := ep.span, message} := rfl

theorem guardsAligned (state : List StateDecl) (ep : Entrypoint) (nested : Plan)
    (ok : lowerLedger state ep = .ok nested) :
    nested.activityGuards = [] ∨ nested.activityGuards.length = nested.operations.length := by
  exact (lowerLedger_aligned ok).imp List.isEmpty_iff.mp id

private inductive Scheduled : List (List Scalar) → List Nat → Prop where
  | nil : Scheduled [] []
  | literal {n payload groups codes} : Scheduled groups codes →
      Scheduled ((.native n :: payload) :: groups) (n :: codes)
  | operand {family operand payload groups codes} : Scheduled groups codes →
      Scheduled (operandGroup family operand payload :: groups)
        ((16 * family.val + operand) :: codes)

private theorem Scheduled.order {groups codes} (scheduled : Scheduled groups codes)
    (valid : ∀ group ∈ groups, group ≠ []) :
    groups.map List.head? = codes.map (fun n => some (Expr.native n)) := by
  induction scheduled with
  | nil => rfl
  | literal tail ih =>
    exact congrArg (List.cons _) (ih fun group inside => valid group (List.mem_cons_of_mem _ inside))
  | @operand family operand payload groups codes tail ih =>
    have nonempty := valid _ List.mem_cons_self
    have rest := ih fun group inside => valid group (List.mem_cons_of_mem _ inside)
    simp only [List.map_cons, rest]
    unfold operandGroup at nonempty ⊢
    split
    · rfl
    · simp_all

private theorem operationOrder (op : Op) : Scheduled op.fieldGroups (instructionOpcodes op) := by
  cases op
  case' indexPath path _ => cases path
  case' numberedInsert advance => cases advance
  case' counterBound bound _ => cases bound
  case' merkleTreeCheckRootAt history _ _ _ => cases history
  case' merkleTreeInsertHashAt history _ _ => cases history
  case' merkleTreeInsertHashIndexAt history _ _ _ => cases history
  case' merkleTreeResetAt keys _ => cases keys
  case' listReset keys => cases keys
  case' mapRemove keys => cases keys
  case' readTokenBalance query =>
    cases query
    case' compare less _ => cases less
  case' blockTimeCompare before _ => cases before
  all_goals
    repeat' first | exact .nil | apply Scheduled.literal | apply Scheduled.operand

theorem instructionOrder (state : List StateDecl) (ep : Entrypoint) (plan : Plan)
    (lowered : lowerLedger state ep = .ok plan) :
    plan.fieldGroups.map List.head? =
      (plan.operations.flatMap instructionOpcodes).map (fun n => some (Expr.native n)) := by
  have nonempty := Plan.groups_nonempty (lowerLedger_operands lowered)
  unfold Plan.fieldGroups at nonempty ⊢
  revert nonempty
  induction plan.operations with
  | nil => exact fun _ => rfl
  | cons op rest ih =>
    intro nonempty
    simp only [List.flatMap_cons, List.map_append] at nonempty ⊢
    rw [(operationOrder op).order (fun g h => nonempty g (List.mem_append_left _ h)),
      ih (fun g h => nonempty g (List.mem_append_right _ h))]

theorem pausedLog (payload : Expr (.bytes EventKind.paused.payloadSize)) :
    (Op.emitEvent .paused payload).fieldGroups.drop 1 = [[.native 0x09]] ∧
    decodeLog [0x09] = some [] := by
  exact ⟨rfl, rfl⟩

end Noctium.Backend.Impact

namespace Noctium.Backend.Native

open Lean

theorem expectedEntrypointBody (state : List StateDecl) (ep : Entrypoint) :
    expectedEntrypoint state ep = (do
      let plan ← Impact.lowerLedger state ep
      expectedEntrypointFromPlan plan ep) := rfl

theorem acceptedBounds (expected : Expected) (program : Json)
    (ok : validate expected program = .ok ()) :
    ∃ rows : Array Json, arrayField program "instructions" = .ok rows ∧
      rows.size ≤ maxInstructions ∧
      outputDefinitionsInInstructions rows.toList ≤ rows.size * maxVectorLength :=
  validate_instruction_and_output_bounds ok

theorem acceptedSchedule (expected : Expected) (program : Json)
    (accepted : validate expected program = .ok ()) :
    ∃ rows raw : Array Json, ∃ seed final : State,
      arrayField program "instructions" = .ok rows ∧
      arrayField program "inputs" = .ok raw ∧ raw.size = expected.rawInputs.length ∧
      seedRawInputs expected raw = .ok seed ∧
      validateInstructionLoop expected rows.toList.zipIdx seed = .ok final ∧
      rows.toList.countP (fun row => opcode row == "impact") = expected.groups.length ∧
      rows.toList.countP (fun row => opcode row == "public_input" || opcode row == "private_input") =
        expected.inputs.length ∧
      final.assertionCount = expected.assertions.length ∧
      expected.assertions.length ≤ rows.toList.countP (fun row => opcode row == "assert") :=
  validate_schedule accepted

end Noctium.Backend.Native

namespace Noctium.Backend.Zkir

open Lean

theorem bindPublicGuardedBody (guard : Expr .bool) (values : List String) :
    bindPublicGuarded guard values = (do
      emit (.impact (← lowerExpr guard) values)) ∧
    ∀ wire : String, (Emitted.row (.impact wire values)).write =
      instruction "impact" [("guard", toJson wire), ("inputs", toJson values)] :=
  ⟨rfl, fun _ => rfl⟩

theorem ledgerOperationsBody (plan : Impact.Plan) :
    (lowerLedgerOperations plan =
      if plan.Aligned then
        match plan.checkOperands with
        | .error message => modify fun s => {s with rows := s.rows.push (.refusal message)}
        | .ok () => do
            for (op, index) in plan.operations.zipIdx do
              let guard := ((plan.activityGuards[index]?).getD none).getD (.bool Bool.true)
              for fields in op.fieldGroups do
                bindPublicGuarded guard (← fields.mapM lowerExpr)
      else modify fun s =>
        {s with rows := s.rows.push (.refusal "native activity guard schedule length mismatch")}) ∧
    ∀ message : String, (Emitted.refusal message).write =
      instruction "noctium_invalid_lowering" [("message", toJson message)] :=
  ⟨rfl, fun _ => rfl⟩

theorem entrypointBodyStages (ep : Entrypoint) (plan : Impact.Plan) :
    lowerEntrypointBody ep plan = (do
      lowerEntrypointInputs ep
      lowerConstraints ep.circuit.constraints
      lowerEntrypointAliases ep
      lowerLedgerReads ep plan
      lowerConstraints plan.guards
      lowerLedgerOperations plan
      let returned ← lowerReturnFields ep.returns
      emit (.output returned)) ∧
    ∀ wires : List String, (Emitted.row (.output wires)).write =
      instruction "output" [("vals", toJson wires)] :=
  ⟨rfl, fun _ => rfl⟩

theorem prunedEntrypointBody (state : List StateDecl) (ep : Entrypoint) (rewrites : Rewrites) :
    lowerPrunedEntrypoint state ep rewrites = (do
      let plan ← Impact.lower state ep
      let nested ← Impact.nestPlan state ep plan
      let (_, result) := (lowerEntrypointBody ep nested).run {}
      let program := ledgerCallProgram ep (optimizedInstructions rewrites result.instructions)
      let expected ← Native.expectedEntrypoint state ep
      let relation ← validateProduced ep.span (optimizedExpected rewrites expected) program
      pure (plan, relation)) := by
  simp only [LowerState.instructions, ← optimizedRows_write]
  rfl

theorem acceptedOriginal (span : SourceSpan) (expected : Native.Expected) (program result : Json) :
    validateProduced span expected program = .ok result ↔
      result = program ∧ Native.validate expected program = .ok () :=
  validateProduced_ok span expected program result

end Noctium.Backend.Zkir

namespace Noctium.Compiler

open Lean

theorem nativeOperationsBody (plan : Backend.Impact.Plan) :
    nativeOperationsJson plan = toJson (plan.operations.zipIdx.map fun (op, index) =>
      nativeOperationJson (plan.activityGuards[index]?.getD none) op) := rfl

end Noctium.Compiler

namespace Noctium.Compiler

theorem bareDup :
    nativeOperationJson none .dup = Lean.Json.mkObj [("op", Lean.toJson ("dup" : String))] := rfl

end Noctium.Compiler
