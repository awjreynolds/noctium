import Noctium.Backend.Zkir.BindingCapacity
import Noctium.Backend.Zkir.Circuit

namespace Noctium.Backend.Zkir

open Lean
open Internal

def lowerEntrypointInputs (entry : Entrypoint) : LowerM Unit := do
  for input in entry.circuit.inputs do
    lowerByteInput input (entry.callInputs.contains input.name)

/-- Ledger call arguments are already provided by the call transcript. The
input loop still counts every emitted definition in their typed bridges. -/
theorem lowerEntrypointInputs_preservesOutputCapacityFrame (entry : Entrypoint) :
    PreservesOutputCapacityFrame (lowerEntrypointInputs entry) := by
  unfold lowerEntrypointInputs
  apply forIn_preservesOutputCapacityFrame
  intro input _
  apply bind_preservesOutputCapacityFrame _ _
    (lowerByteInput_preservesOutputCapacityFrame input (entry.callInputs.contains input.name))
  intro _
  exact pure_preservesOutputCapacityFrame _

def lowerEntrypointAliases (entry : Entrypoint) : LowerM Unit := do
  for output in entry.circuit.outputs do
    match output with
    | {name, ty := .bytes _, value, ..} =>
      let value ← lowerBytes value
      modify fun s => {s with byteAliases := (name, value) :: s.byteAliases}
    | {name, ty := .opaqueBytes, value, ..} =>
      let value ← lowerOpaqueBytes value
      modify fun s => {s with aliases := (name, value) :: s.aliases}
    | {name, ty := .opaqueString, value, ..} =>
      let value ← lowerOpaqueString value
      modify fun s => {s with aliases := (name, value) :: s.aliases}
    | {name, value, ..} =>
      let value ← lowerExpr value
      modify fun s => {s with aliases := (name, value) :: s.aliases}

/-- Compose the output-capacity frame across every typed alias path in the
entrypoint output loop. The expression lowerers supply their own frame proofs. -/
theorem lowerEntrypointAliases_preservesOutputCapacityFrame (entry : Entrypoint)
    (frames : ∀ output ∈ entry.circuit.outputs, match output with
      | {ty := .bytes _, value, ..} => PreservesOutputCapacityFrame (lowerBytes value)
      | {ty := .opaqueBytes, value, ..} => PreservesOutputCapacityFrame (lowerOpaqueBytes value)
      | {ty := .opaqueString, value, ..} => PreservesOutputCapacityFrame (lowerOpaqueString value)
      | {value, ..} => PreservesOutputCapacityFrame (lowerExpr value)) :
    PreservesOutputCapacityFrame (lowerEntrypointAliases entry) := by
  unfold lowerEntrypointAliases
  apply forIn_preservesOutputCapacityFrame_of_mem
  intro output member _
  have frame := frames output member
  cases output with
  | mk name ty value span =>
    cases ty <;>
      apply bind_preservesOutputCapacityFrame _ _ frame <;>
      intro lowered <;>
      exact modify_preservesOutputCapacityFrame _ (fun _ => rfl) (fun _ => rfl)

def lowerLedgerRead (read : Impact.Read) : LowerM Unit := do
  for scalarRead in Impact.Read.scalarReads read do
    let activity ← (match scalarRead.guard with
      | none => pure none
      | some guard => do pure (some (← lowerExpr guard)) : LowerM (Option String))
    let activityJson := (activity.map toJson).getD Json.null
    for (name, ty) in scalarRead.bindings do
      let output := "%input_" ++ name
      let bindRead : LowerM Unit := match ty with
        | .jubjubScalar => do
          emit "public_input" [
            ("guard", activityJson),
            ("type", nativeType), ("output", toJson output)]
          let scalar ← lowerJubjubScalarFromNative output
          let encoded ← lowerJubjubScalarToNative scalar
          emit "constrain_eq" [("a", toJson output), ("b", toJson encoded)]
          modify fun state => {state with aliases := (scalarRead.name, scalar) :: state.aliases}
        | .foreign kind =>
          emit "public_input" [
            ("guard", activityJson),
            ("type", toJson kind.nativeName), ("output", toJson output)]
        | _ => do
          emit "public_input" [
            ("guard", activityJson),
            ("type", nativeType), ("output", toJson output)]
          constrainType ty output
      bindRead
    let maskBytes : LowerM Unit := match scalarRead.ty with
      | .bytes _ => do
          let values ← scalarRead.bindings.mapM fun (name, ty) => do
            match scalarRead.guard, ty with
            | some guard, .uint maximum =>
              lowerExpr (.select guard (.ref name : Expr (.uint maximum)) (.uint maximum 0))
            | _, _ => pure ("%input_" ++ name)
          modify fun state => {state with byteAliases :=
            (scalarRead.name, {values := values.reverse, packed := true}) :: state.byteAliases}
      | _ => pure ()
    maskBytes
    if scalarRead.ty == .jubjubPoint then do
      let xName := scalarRead.bindings[0]!.1
      let yName := scalarRead.bindings[1]!.1
      let x := "%input_" ++ xName
      let y := "%input_" ++ yName
      let x ← (match scalarRead.guard with
        | none => pure x
        | some guard => lowerExpr (.select guard (.ref xName : Expr .native) (.native 0)) : LowerM String)
      let y ← (match scalarRead.guard with
        | none => pure y
        | some guard => lowerExpr (.select guard (.ref yName : Expr .native) (.native 1)) : LowerM String)
      let point ← lowerPointFromCoordinates x y
      modify fun state => {state with aliases := (scalarRead.name, point) :: state.aliases}
  lowerConstraints read.inactiveDefaultConstraints

theorem lowerLedgerRead_preservesOutputCapacityFrame (read : Impact.Read)
    (guards : ∀ scalarRead ∈ read.scalarReads, ∀ guard,
      scalarRead.guard = some guard → PreservesOutputCapacityFrame (lowerExpr guard))
    (defaults : ∀ condition ∈ read.inactiveDefaultConstraints,
      PreservesOutputCapacityFrame (lowerExpr condition)) :
    PreservesOutputCapacityFrame (lowerLedgerRead read) := by
  unfold lowerLedgerRead
  apply bind_preservesOutputCapacityFrame
  · apply forIn_preservesOutputCapacityFrame_of_mem
    intro scalarRead member _
    apply bind_preservesOutputCapacityFrame
    · cases selected : scalarRead.guard with
      | none => exact pure_preservesOutputCapacityFrame _
      | some guard =>
        apply bind_preservesOutputCapacityFrame _ _ (guards scalarRead member guard selected)
        intro _
        exact pure_preservesOutputCapacityFrame _
    · intro activity
      apply bind_preservesOutputCapacityFrame
      · apply forIn_preservesOutputCapacityFrame
        intro binding _
        obtain ⟨name, ty⟩ := binding
        apply bind_preservesOutputCapacityFrame
        · split
          · apply bind_preservesOutputCapacityFrame _ _ (emit_preservesOutputCapacityFrame _ _)
            intro _
            apply bind_preservesOutputCapacityFrame _ _
              (lowerJubjubScalarFromNative_preservesOutputCapacityFrame _)
            intro scalar
            apply bind_preservesOutputCapacityFrame _ _
              (lowerJubjubScalarToNative_preservesOutputCapacityFrame _)
            intro encoded
            apply bind_preservesOutputCapacityFrame _ _ (emit_preservesOutputCapacityFrame _ _)
            intro _
            exact modify_preservesOutputCapacityFrame _ (fun _ => rfl) (fun _ => rfl)
          · exact emit_preservesOutputCapacityFrame _ _
          · apply bind_preservesOutputCapacityFrame _ _ (emit_preservesOutputCapacityFrame _ _)
            intro _
            exact constrainType_preservesOutputCapacityFrame _ _
        · intro _
          exact pure_preservesOutputCapacityFrame _
      · intro _
        apply bind_preservesOutputCapacityFrame
        · split
          · apply bind_preservesOutputCapacityFrame
            · apply listMapM_preservesOutputCapacityFrame
              intro binding
              obtain ⟨name, ty⟩ := binding
              cases selected : scalarRead.guard <;> cases ty <;>
                try exact pure_preservesOutputCapacityFrame _
              rename_i guard maximum
              apply lowerExpr_select_preservesOutputCapacityFrame
              · exact guards scalarRead member guard selected
              · simp only [lowerExpr]
                apply bind_preservesOutputCapacityFrame (get : LowerM LowerState) _
                  (fun state => OutputCapacityFrame.refl state)
                intro _
                exact pure_preservesOutputCapacityFrame _
              · simpa only [lowerExpr] using pure_preservesOutputCapacityFrame (fieldImmediate 0)
            · intro values
              exact modify_preservesOutputCapacityFrame _ (fun _ => rfl) (fun _ => rfl)
          · exact pure_preservesOutputCapacityFrame _
        · intro _
          split
          · apply bind_preservesOutputCapacityFrame
            · cases selected : scalarRead.guard with
              | none => exact pure_preservesOutputCapacityFrame _
              | some guard =>
                apply lowerExpr_select_preservesOutputCapacityFrame
                · exact guards scalarRead member guard selected
                · simp only [lowerExpr]
                  apply bind_preservesOutputCapacityFrame (get : LowerM LowerState) _
                    (fun state => OutputCapacityFrame.refl state)
                  intro _
                  exact pure_preservesOutputCapacityFrame _
                · simpa only [lowerExpr] using pure_preservesOutputCapacityFrame (fieldImmediate 0)
            · intro x
              apply bind_preservesOutputCapacityFrame
              · cases selected : scalarRead.guard with
                | none => exact pure_preservesOutputCapacityFrame _
                | some guard =>
                  apply lowerExpr_select_preservesOutputCapacityFrame
                  · exact guards scalarRead member guard selected
                  · simp only [lowerExpr]
                    apply bind_preservesOutputCapacityFrame (get : LowerM LowerState) _
                      (fun state => OutputCapacityFrame.refl state)
                    intro _
                    exact pure_preservesOutputCapacityFrame _
                  · simpa only [lowerExpr] using pure_preservesOutputCapacityFrame (fieldImmediate 1)
              · intro y
                apply bind_preservesOutputCapacityFrame _ _
                  (lowerPointFromCoordinates_preservesOutputCapacityFrame x y)
                intro point
                apply bind_preservesOutputCapacityFrame
                · exact modify_preservesOutputCapacityFrame _ (fun _ => rfl) (fun _ => rfl)
                · intro _
                  exact pure_preservesOutputCapacityFrame _
          · exact pure_preservesOutputCapacityFrame _
  · intro _
    exact lowerConstraints_preservesOutputCapacityFrame _ defaults

def lowerLedgerReads (entry : Entrypoint) (plan : Impact.Plan) : LowerM Unit := do
  let publicCount := Impact.publicInputReadCount entry.circuit.inputs
  for read in plan.reads.drop publicCount do
    lowerLedgerRead read

theorem lowerLedgerReads_preservesOutputCapacityFrame (entry : Entrypoint)
    (plan : Impact.Plan)
    (guards : ∀ read ∈ plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs),
      ∀ scalarRead ∈ read.scalarReads, ∀ guard, scalarRead.guard = some guard →
        PreservesOutputCapacityFrame (lowerExpr guard))
    (defaults : ∀ read ∈ plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs),
      ∀ condition ∈ read.inactiveDefaultConstraints, PreservesOutputCapacityFrame (lowerExpr condition)) :
    PreservesOutputCapacityFrame (lowerLedgerReads entry plan) := by
  unfold lowerLedgerReads
  apply forIn_preservesOutputCapacityFrame_of_mem
  intro read member _
  apply bind_preservesOutputCapacityFrame _ _
    (lowerLedgerRead_preservesOutputCapacityFrame read (guards read member) (defaults read member))
  intro _
  exact pure_preservesOutputCapacityFrame _

/-- Reject an invalid operand or mismatched schedule, or bind each opcode group under its operation guard. -/
def lowerLedgerOperations (plan : Impact.Plan) : LowerM Unit :=
  if plan.Aligned then
    match plan.checkOperands with
    | .error message => rejectLowering message
    | .ok () => do
        for (operation, index) in plan.operations.zipIdx do
          let guard := ((plan.activityGuards[index]?).getD none).getD (.bool true)
          for fields in operation.fieldGroups do
            bindPublicGuarded guard (← fields.mapM lowerExpr)
  else rejectLowering "native activity guard schedule length mismatch"

theorem lowerLedgerOperations_preservesOutputCapacityFrame (plan : Impact.Plan)
    (fieldsFrame : ∀ item ∈ plan.operations.zipIdx, ∀ fields ∈ item.1.fieldGroups,
      ∀ field ∈ fields, PreservesOutputCapacityFrame (lowerExpr field))
    (guardsFrame : ∀ item ∈ plan.operations.zipIdx, PreservesOutputCapacityFrame
      (lowerExpr (((plan.activityGuards[item.2]?).getD none).getD (.bool true)))) :
    PreservesOutputCapacityFrame (lowerLedgerOperations plan) := by
  unfold lowerLedgerOperations
  split
  case isFalse => exact emit_preservesOutputCapacityFrame _ _
  split
  · exact emit_preservesOutputCapacityFrame _ _
  apply forIn_preservesOutputCapacityFrame_of_mem
  intro operationIndex member _
  obtain ⟨operation, index⟩ := operationIndex
  apply bind_preservesOutputCapacityFrame
  · apply forIn_preservesOutputCapacityFrame_of_mem
    intro fields group _
    apply bind_preservesOutputCapacityFrame
    · exact listMapM_preservesOutputCapacityFrame_of_mem fields lowerExpr
        (fieldsFrame (operation, index) member fields group)
    · intro values
      apply bind_preservesOutputCapacityFrame
      · unfold bindPublicGuarded
        apply bind_preservesOutputCapacityFrame _ _ (guardsFrame (operation, index) member)
        intro _
        exact emit_preservesOutputCapacityFrame _ _
      · intro _
        exact pure_preservesOutputCapacityFrame _
  · intro _
    exact pure_preservesOutputCapacityFrame _

/-- Emit the entry constraints and ledger transcript followed by the public return row. -/
def lowerEntrypointBody (entry : Entrypoint) (plan : Impact.Plan) : LowerM Unit := do
  lowerEntrypointInputs entry
  lowerConstraints entry.circuit.constraints
  lowerEntrypointAliases entry
  lowerLedgerReads entry plan
  lowerConstraints plan.guards
  lowerLedgerOperations plan
  let returned ← lowerReturnFields entry.returns
  emit "output" [("vals", toJson returned)]

/-- Compose allocation across the actual stages of an entrypoint, requiring
expression frames only at positions lowered by this source entry and plan. -/
theorem lowerEntrypointBody_preservesOutputCapacityFrame (entry : Entrypoint) (plan : Impact.Plan)
    (constraints : ∀ condition ∈ entry.circuit.constraints,
      PreservesOutputCapacityFrame (lowerExpr condition))
    (aliases : PreservesOutputCapacityFrame (lowerEntrypointAliases entry))
    (readGuards : ∀ read ∈ plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs),
      ∀ scalarRead ∈ read.scalarReads, ∀ guard, scalarRead.guard = some guard →
        PreservesOutputCapacityFrame (lowerExpr guard))
    (readDefaults : ∀ read ∈ plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs),
      ∀ condition ∈ read.inactiveDefaultConstraints, PreservesOutputCapacityFrame (lowerExpr condition))
    (planGuards : ∀ condition ∈ plan.guards, PreservesOutputCapacityFrame (lowerExpr condition))
    (operationFields : ∀ item ∈ plan.operations.zipIdx, ∀ group ∈ item.1.fieldGroups,
      ∀ field ∈ group, PreservesOutputCapacityFrame (lowerExpr field))
    (operationGuards : ∀ item ∈ plan.operations.zipIdx, PreservesOutputCapacityFrame
      (lowerExpr (((plan.activityGuards[item.2]?).getD none).getD (.bool true))))
    (preflight : ∀ output ∈ entry.returns, PreservesOutputCapacityFrame (lowerReturnPreflight output))
    (returns : ∀ output ∈ entry.returns, ∀ projections,
      output.nativeReturnFields = .ok projections → ∀ field ∈ projections,
        PreservesOutputCapacityFrame (lowerExpr field)) :
    PreservesOutputCapacityFrame (lowerEntrypointBody entry plan) := by
  unfold lowerEntrypointBody
  apply bind_preservesOutputCapacityFrame _ _ (lowerEntrypointInputs_preservesOutputCapacityFrame entry)
  intro _
  apply bind_preservesOutputCapacityFrame _ _
    (lowerConstraints_preservesOutputCapacityFrame _ constraints)
  intro _
  apply bind_preservesOutputCapacityFrame _ _ aliases
  intro _
  apply bind_preservesOutputCapacityFrame _ _
    (lowerLedgerReads_preservesOutputCapacityFrame entry plan readGuards readDefaults)
  intro _
  apply bind_preservesOutputCapacityFrame _ _
    (lowerConstraints_preservesOutputCapacityFrame _ planGuards)
  intro _
  apply bind_preservesOutputCapacityFrame _ _
    (lowerLedgerOperations_preservesOutputCapacityFrame plan operationFields operationGuards)
  intro _
  apply bind_preservesOutputCapacityFrame _ _
    (lowerReturnFields_preservesOutputCapacityFrame _ preflight returns)
  intro _
  exact emit_preservesOutputCapacityFrame _ _

end Noctium.Backend.Zkir
