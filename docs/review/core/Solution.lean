import Noctium.Compiler
import Noctium.CoreLines

namespace Noctium.Backend.Impact

theorem fieldsInOrder (op : Op) : op.fields = op.fieldGroups.flatten := rfl

theorem checkpointGroup : Op.checkpoint.fieldGroups = [[.native 0xff]] := rfl

theorem appendCheckpoint (state : List StateDecl) (plan : Plan) :
    appendEffect state .checkpoint plan =
      .ok {plan with operations := plan.operations ++ [.checkpoint]} := rfl

theorem checkedNames (state : List StateDecl) (ep : Entrypoint) (plan : Plan) (ends : List Nat)
    (ok : lowerWithEffectBoundaries state ep = .ok (plan, ends)) :
    (sourceNames ep).any (·.startsWith "_noctium_") = Bool.false :=
  lowerWithEffectBoundaries_sourceNamesChecked state ep plan ends ok

theorem logicalPlan (state : List StateDecl) (ep : Entrypoint) :
    lower state ep = (lowerWithEffectBoundaries state ep).map Prod.fst := rfl

theorem rootLayout (state : List StateDecl) (ep : Entrypoint) (plan : Plan) :
    nestPlan state ep plan =
      (plan.nestRoot state.length).mapError fun message => {span := ep.span, message} := rfl

end Noctium.Backend.Impact

namespace Noctium.Backend.Native

open Lean

theorem physicalExpectation (state : List StateDecl) (ep : Entrypoint) :
    expectedEntrypoint state ep = (do
      let plan ← Impact.lowerLedger state ep
      expectedEntrypointFromPlan plan ep) := rfl

theorem acceptedBounds (expected : Expected) (program : Json)
    (ok : validate expected program = .ok ()) :
    ∃ rows : Array Json, arrayField program "instructions" = .ok rows ∧
      rows.size ≤ maxInstructions ∧
      outputDefinitionsInInstructions rows.toList ≤ rows.size * maxVectorLength :=
  validate_instruction_and_output_bounds ok

end Noctium.Backend.Native

namespace Noctium.Backend.Zkir

open Lean

theorem guardedInputs (guard : Expr .bool) (values : List String) :
    bindPublicGuarded guard values = (do
      emit (.impact (← lowerExpr guard) values)) ∧
    ∀ wire : String, (Emitted.row (.impact wire values)).write =
      instruction "impact" [("guard", toJson wire), ("inputs", toJson values)] :=
  ⟨rfl, fun _ => rfl⟩

theorem orderedGroups (plan : Impact.Plan) :
    lowerLedgerOperations plan = (do
      for (op, index) in plan.operations.zipIdx do
        let guard := ((plan.activityGuards[index]?).getD none).getD (.bool Bool.true)
        for fields in op.fieldGroups do
          bindPublicGuarded guard (← fields.mapM lowerExpr)) := rfl

theorem publicReturnLast (ep : Entrypoint) (plan : Impact.Plan) :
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

theorem checkedRelation (state : List StateDecl) (ep : Entrypoint) (rewrites : Rewrites) :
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

theorem matchingGuards (plan : Backend.Impact.Plan) :
    nativeOperationsJson plan = toJson (plan.operations.zipIdx.map fun (op, index) =>
      nativeOperationJson (plan.activityGuards[index]?.getD none) op) := rfl

end Noctium.Compiler

namespace Noctium.Compiler

theorem bareDup :
    nativeOperationJson none .dup = Lean.Json.mkObj [("op", Lean.toJson ("dup" : String))] := rfl

end Noctium.Compiler

namespace CoreLines

theorem elaborateCompositePathWriteOrder : elaborateCompositePathWrite = [
    "let treeSchema ← treeStateSchema schema storage",
    "let (path, result) ← lowerTreePath state.env treeSchema keys",
    "let (.composite environment type) := result",
    "| throwErrorAt payload \"composite write must select a composite record\"",
    "let valueList ← elaborateLedgerFieldValues state payload fields fieldTypes",
    "| _ => throwErrorAt payload \"composite writes currently require a named structure\"",
    "let term ← `(Noctium.Effect.writeCompositePath",
    "pure {state with terms := state.terms.push term}"] := rfl

theorem pathWriteCompositeOpsOrder : pathWriteCompositeOps = [
    "let (parents, finalKey) ← splitPath keys",
    "let levels := keys.length + 1",
    "if levels >= 16 then throw \"nested map insertion exceeds native Ins depth\"",
    "pure ([.indexPath slot true parents, pushKey finalKey,",
    ".pushFields schema values true, .insert levels])"] := rfl

theorem compositeWritePathOpsOrder : compositeWritePathOps = [
    "let slot ← stateSlot state name",
    "unless foundType == type do throw \"nested composite write type mismatch\"",
    "unless foundType == type do throw \"nested composite write type mismatch\"",
    "unless fields.map Prod.snd == values.map LedgerFieldExpr.ty do",
    "throw \"nested composite write field type mismatch\"",
    "else pathWriteCompositeOps slot alignedKeys schema values"] := rfl

theorem nativePlanJsonCheckedOrder : nativePlanJsonChecked = [
    "checkContinuations ep",
    "| some value => discard (constructorJsonChecked value)",
    "let encoded ← stateJsonChecked declaration",
    "discard (returnViewsJsonChecked ep.returnViews)",
    "pure (nativePlanJson profile contractName state ctor ep plan standaloneFile inputViews)"] := rfl

theorem compileArtifactsOrder : compileArtifacts = [
    "checkRequiredTarget profile",
    "let moduleOutputs ← unsafe rebuildModuleOutputs",
    "let (circuits, contracts, migrations, hosted) ← unsafe inspectWithModules moduleOutputs rewrites"] := rfl

theorem execute_nextOrder : execute_next = [
    "let index = *stored_next_operation;",
    "let i = &plan.operations[index];",
    "*stored_next_operation += 1;",
    "*stored_next_operation += 1;",
    "Ok(PreparationStep::Operation { index, read: event })"] := rfl

theorem finishOrder : finish = [
    "ensure!(!self.poisoned, \"preparation cursor is poisoned\");",
    "ensure!(self.completed, \"preparation cursor is not complete\");",
    "let queried = context.query(&program, None, cost).map_err(|_| {",
    "})?;",
    "Ok(Execution {"] := rfl

theorem advanceOrder : advance = [
    "loop {",
    ".advance_accounted()",
    ".pending_ledger_call()",
    ".is_none()",
    "return Ok(result);",
    ".resume(session);",
    "if resumed.is_err() {",
    "return Err(Error::InvalidSource);"] := rfl

theorem verify_service_responseOrder : verify_service_response = [
    "if max_response_bytes == 0",
    "|| max_response_bytes > MAX_RESPONSE",
    "|| response.is_empty()",
    "|| response.len() > max_response_bytes",
    "return Err(Error::Limit);",
    "let ProofVersioned::V4(proof) = decode(response).map_err(|_| Error::InvalidResponse)? else {",
    "return Err(Error::InvalidResponse);",
    ".verify(&params.verifier, &proof, statement.iter().copied())",
    ".map_err(|_| Error::InvalidProof)?;",
    "Ok(proof)"] := rfl

end CoreLines
