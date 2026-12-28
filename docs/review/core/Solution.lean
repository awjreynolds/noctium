import Noctium.Compiler
import Noctium.Verification.ImpactOpcodeSchedule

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

private theorem operationOrder (op : Op) :
    op.fieldGroups.map List.head? = (instructionOpcodes op).map (fun n => some (Expr.native n)) := by
  cases op <;> try rfl
  case numberedInsert advance => cases advance <;> rfl
  case counterBound bound _ => cases bound <;> rfl
  case merkleTreeCheckRootAt history _ _ _ => cases history <;> rfl
  case merkleTreeInsertHashAt history _ _ => cases history <;> rfl
  case merkleTreeInsertHashIndexAt history _ _ _ => cases history <;> rfl
  case merkleTreeResetAt keys _ => cases keys <;> rfl
  case listReset keys => cases keys <;> rfl
  case mapRemove keys => cases keys <;> rfl
  case readTokenBalance query =>
    cases query with
    | exact => rfl
    | compare less _ => cases less <;> rfl
  case blockTimeCompare before _ => cases before <;> rfl

theorem instructionOrder (plan : Plan) :
    plan.fieldGroups.map List.head? =
      (plan.operations.flatMap instructionOpcodes).map (fun n => some (Expr.native n)) := by
  unfold Plan.fieldGroups
  induction plan.operations with
  | nil => rfl
  | cons op rest ih => simp only [List.flatMap_cons, List.map_append, operationOrder, ih]

theorem oversizedInsert (ctx : EvalContext) (env : EvalEnv) (large : 256 < ctx.modulus) :
    ∃ group ∈ (Op.insert 112).fieldGroups,
      ∃ n : Nat, group.mapM (fun field => field.eval ctx env) = .ok [n] ∧ 255 < n := by
  refine ⟨[.native 256], by exact List.mem_cons_self, 256, ?_, by decide⟩
  simp [Expr.eval, large]
  rfl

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
      emit "impact" [("guard", toJson (← lowerExpr guard)), ("inputs", toJson values)]) := rfl

theorem ledgerOperationsBody (plan : Impact.Plan) :
    lowerLedgerOperations plan =
      if plan.Aligned then do
        for (op, index) in plan.operations.zipIdx do
          let guard := ((plan.activityGuards[index]?).getD none).getD (.bool Bool.true)
          for fields in op.fieldGroups do
            bindPublicGuarded guard (← fields.mapM lowerExpr)
      else emit "noctium_invalid_lowering" [("message", toJson "native activity guard schedule length mismatch")] := rfl

theorem entrypointBodyStages (ep : Entrypoint) (plan : Impact.Plan) :
    lowerEntrypointBody ep plan = (do
      lowerEntrypointInputs ep
      lowerConstraints ep.circuit.constraints
      lowerEntrypointAliases ep
      lowerLedgerReads ep plan
      lowerConstraints plan.guards
      lowerLedgerOperations plan
      let returned ← lowerReturnFields ep.returns
      emit "output" [("vals", toJson returned)]) := rfl

theorem prunedEntrypointBody (state : List StateDecl) (ep : Entrypoint) (rewrites : Rewrites) :
    lowerPrunedEntrypoint state ep rewrites = (do
      let plan ← Impact.lower state ep
      let nested ← Impact.nestPlan state ep plan
      let (_, result) := (lowerEntrypointBody ep nested).run {}
      let program := ledgerCallProgram ep (optimizedInstructions rewrites result.instructions)
      let expected ← Native.expectedEntrypoint state ep
      let relation ← validateProduced ep.span (optimizedExpected rewrites expected) program
      pure (plan, relation)) := rfl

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
