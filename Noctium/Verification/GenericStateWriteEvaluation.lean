import Noctium.Verification.GenericStateOps
import Noctium.Verification.GenericStateVM
import Noctium.Verification.GenericStateEncoding
import Noctium.Verification.ScalarNormalization

namespace Noctium.Verification.GenericStateWriteEvaluation
open Backend ScalarNormalization

private theorem bind_ok {α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

theorem stateSlot_found (state : List StateDecl) (name : String)
    (slot : Nat)
    (accepted : (match state.findIdx? (·.name == name) with
      | some index => (pure index : Except String Nat)
      | none => throw s!"unknown ledger state '{name}'") = .ok slot) :
    state.findIdx? (·.name == name) = some slot := by
  cases located : state.findIdx? (·.name == name) with
  | none => simp [located] at accepted
  | some actual =>
    have same : actual = slot := by simpa [located, pure, Except.pure] using accepted
    simp [same]

/-- Canonicality implies support for the scalar fragment. -/
theorem scalarType_of_canonical {ty : Ty} {value : ty.Denote}
    (canonical : Canonical ty value) : Nonempty (ScalarType ty) := by
  cases ty with
  | native => exact ⟨.native⟩
  | bool => exact ⟨.bool⟩
  | uint maximum => exact ⟨.uint maximum⟩
  | bytes length => simp [Canonical, sourceNumber?] at canonical
  | opaqueBytes => simp [Canonical, sourceNumber?] at canonical
  | opaqueString => simp [Canonical, sourceNumber?] at canonical
  | jubjubScalar => simp [Canonical, sourceNumber?] at canonical
  | jubjubPoint => simp [Canonical, sourceNumber?] at canonical
  | foreign kind => simp [Canonical, sourceNumber?] at canonical

theorem widthAdmitted_of_canonical {ty : Ty} {value : ty.Denote}
    (canonical : Canonical ty value) : GenericStateOps.WidthAdmitted ty := by
  obtain ⟨support⟩ := scalarType_of_canonical canonical
  cases support with
  | native => exact GenericStateOps.widthAdmitted_native
  | bool => exact GenericStateOps.widthAdmitted_bool
  | uint maximum => exact GenericStateOps.widthAdmitted_uint canonical.2.1

/-- The ledger accepts the cell of a canonical source value. -/
theorem storedCell_fits {ty : Ty} {value : ty.Denote} (canonical : Canonical ty value) :
    (GenericStateEncoding.storedCell ty value).Fits := by
  obtain ⟨support⟩ := scalarType_of_canonical canonical
  cases support with
  | native => trivial
  | bool => cases value <;> decide
  | uint maximum =>
    obtain ⟨positive, narrow⟩ :=
      GenericStateOps.widthAdmitted_uint canonical.2.1 _ rfl
    exact ⟨positive, narrow, Nat.lt_of_le_of_lt (Nat.mod_le _ _)
      (GenericStateOps.unsignedByteWidth_fits canonical.2.2)⟩

/-- The native projection emitted by a scalar cell or map write. -/
def scalarProjection {ty : Ty} (support : ScalarType ty)
    (expression : Expr ty) : Expr .native :=
  match support with
  | .native => expression
  | .bool => .select expression (.native 1) (.native 0)
  | .uint _ => .cast .native expression

/-- The production projection evaluates to the source value's exact scalar
encoding. -/
theorem scalarProjection_eval {ty : Ty} (support : ScalarType ty)
    (ctx : EvalContext) (env : EvalEnv) (expression : Expr ty)
    (value : ty.Denote) (modulus : ctx.modulus = Field.modulus)
    (evaluated : expression.eval ctx env = .ok value)
    (canonical : Canonical ty value) :
    (scalarProjection support expression).eval ctx env =
      .ok (GenericStateEncoding.number ty value) := by
  cases support with
  | native => exact evaluated
  | bool =>
    cases value <;>
      simp [scalarProjection, Expr.eval, evaluated, modulus, Field.modulus,
        GenericStateEncoding.number, bind, Except.bind] <;> rfl
  | uint maximum =>
    have castEval := ScalarNormalization.eval_cast_scalar ctx env expression
      (.uint maximum) .native value evaluated
    have bound : value < ctx.modulus := by
      rw [modulus]
      exact canonical.1
    simpa [scalarProjection, ScalarNormalization.scalarCast,
      ScalarNormalization.number, GenericStateEncoding.number, bound] using castEval

/-- Empty-plan scalar cell writes retain the production slot and exact push
sequence. -/
theorem writeCell_scalar_chunk (state : List StateDecl) (name : String)
    (ty : Ty) (expression : Expr ty) (base : Impact.Plan)
    (support : ScalarType ty)
    (declaration : Impact.CellDeclaration state name ty)
    (accepted : Impact.appendEffect state (.writeCell name ty expression) {} = .ok base) :
    ∃ slot, state.findIdx? (·.name == name) = some slot ∧
      base.operations = [.push (Impact.slotKey slot),
        .push (Impact.storedAligned ty (scalarProjection support expression)) true, .insert 1] := by
  cases support with
  | native =>
    simp only [Impact.appendEffect, bind_ok] at accepted
    rcases accepted with ⟨slot, slotAccepted, stored, storedAccepted, resultAccepted⟩
    have located : state.findIdx? (·.name == name) = some slot := by
      apply stateSlot_found state name slot
      change (match state.findIdx? (·.name == name) with
        | some index => (pure index : Except String Nat)
        | none => throw s!"unknown ledger state '{name}'") = .ok slot at slotAccepted
      exact slotAccepted
    have storedShape : stored = .push (.field expression) true := by
      change (Except.ok (.push (.field expression) true) : Except String Impact.Op) =
        .ok stored at storedAccepted
      exact (Except.ok.inj storedAccepted).symm
    cases resultAccepted
    exact ⟨slot, located, by
      simp [storedShape, scalarProjection, Impact.storedAligned, Ty.storedWidth]⟩
  | bool =>
    simp only [Impact.appendEffect, bind_ok] at accepted
    rcases accepted with ⟨slot, slotAccepted, stored, storedAccepted, resultAccepted⟩
    have located : state.findIdx? (·.name == name) = some slot := by
      apply stateSlot_found state name slot
      change (match state.findIdx? (·.name == name) with
        | some index => (pure index : Except String Nat)
        | none => throw s!"unknown ledger state '{name}'") = .ok slot at slotAccepted
      exact slotAccepted
    have storedShape : stored = .push
        (.sized 1 (.select expression (.native 1) (.native 0))) true := by
      change (Except.ok (.push
        (.sized 1 (.select expression (.native 1) (.native 0))) true) :
        Except String Impact.Op) = .ok stored at storedAccepted
      exact (Except.ok.inj storedAccepted).symm
    cases resultAccepted
    exact ⟨slot, located, by
      simp [storedShape, scalarProjection, Impact.storedAligned, Ty.storedWidth]⟩
  | uint maximum =>
    have acceptedOriginal := accepted
    simp only [Impact.appendEffect, bind_ok] at accepted
    rcases accepted with ⟨slot, slotAccepted, stored, storedAccepted, resultAccepted⟩
    have located : state.findIdx? (·.name == name) = some slot := by
      apply stateSlot_found state name slot
      change (match state.findIdx? (·.name == name) with
        | some index => (pure index : Except String Nat)
        | none => throw s!"unknown ledger state '{name}'") = .ok slot at slotAccepted
      exact slotAccepted
    have planEq :
        ({ operations := [] ++
          [.push (Impact.slotKey slot), stored, .insert 1] } : Impact.Plan) = base := by
      change (Except.ok ({ operations := [] ++
        [.push (Impact.slotKey slot), stored, .insert 1] } : Impact.Plan)) =
          .ok base at resultAccepted
      exact Except.ok.inj resultAccepted
    have baseShape : base.operations =
        [.push (Impact.slotKey slot), stored, .insert 1] := by
      have fields := congrArg Impact.Plan.operations planEq
      simpa using fields.symm
    obtain ⟨shapeSlot, shape⟩ :=
      Impact.appendEffect_uintCell_write_shape state name maximum
        expression {} base acceptedOriginal
    have shapeExact : base.operations =
        [.push (Impact.slotKey shapeSlot),
          .push (Impact.storedAligned (.uint maximum)
            (scalarProjection (.uint maximum) expression)) true,
          .insert 1] := by
      simpa [scalarProjection] using shape
    have sameSlot : slot = shapeSlot := by
      have operations := baseShape.symm.trans shapeExact
      have first := (List.cons.inj operations).1
      exact Expr.native.inj
        (Impact.Aligned.sized.inj (Impact.Op.push.inj first).1).2
    exact ⟨shapeSlot, by simpa [sameSlot] using located, shapeExact⟩

/-- Empty-plan scalar map writes retain the selected slot and production
index/key/value/insert order. -/
theorem writeMap_scalar_chunk (state : List StateDecl) (name : String)
    (keyTy valueTy : Ty) (keyExpr : Expr keyTy) (valueExpr : Expr valueTy)
    (base : Impact.Plan) (keySupport : ScalarType keyTy)
    (valueSupport : ScalarType valueTy)
    (accepted : Impact.appendEffect state
      (.writeMap name keyTy valueTy keyExpr valueExpr) {} = .ok base) :
    ∃ slot, state.findIdx? (·.name == name) = some slot ∧
      base.operations = [.index slot true,
        .push (Impact.storedAligned keyTy (scalarProjection keySupport keyExpr)) false,
        .push (Impact.storedAligned valueTy (scalarProjection valueSupport valueExpr)) true,
        .insert 2] := by
  simp only [Impact.appendEffect, bind_ok] at accepted
  rcases accepted with
    ⟨slot, slotAccepted, alignedKey, keyAccepted, stored, storedAccepted, resultAccepted⟩
  have located : state.findIdx? (·.name == name) = some slot := by
    apply stateSlot_found state name slot
    change (match state.findIdx? (·.name == name) with
      | some index => (pure index : Except String Nat)
      | none => throw s!"unknown ledger state '{name}'") = .ok slot at slotAccepted
    exact slotAccepted
  have keyShape : alignedKey = Impact.storedAligned keyTy
      (scalarProjection keySupport keyExpr) := by
    cases keySupport with
    | native =>
      change (Except.ok (.field keyExpr) : Except String Impact.Aligned) =
        .ok alignedKey at keyAccepted
      exact (Except.ok.inj keyAccepted).symm
    | bool =>
      change (Except.ok (.sized 1 (.select keyExpr (.native 1) (.native 0))) :
        Except String Impact.Aligned) = .ok alignedKey at keyAccepted
      exact (Except.ok.inj keyAccepted).symm
    | uint maximum =>
      change (Except.ok (.sized (unsignedByteWidth maximum) (.cast .native keyExpr)) :
        Except String Impact.Aligned) = .ok alignedKey at keyAccepted
      exact (Except.ok.inj keyAccepted).symm
  have storedShape : stored = .push
      (Impact.storedAligned valueTy (scalarProjection valueSupport valueExpr)) true := by
    cases valueSupport with
    | native =>
      change (Except.ok (.push (.field valueExpr) true) : Except String Impact.Op) =
        .ok stored at storedAccepted
      exact (Except.ok.inj storedAccepted).symm
    | bool =>
      change (Except.ok (.push
        (.sized 1 (.select valueExpr (.native 1) (.native 0))) true) :
        Except String Impact.Op) = .ok stored at storedAccepted
      exact (Except.ok.inj storedAccepted).symm
    | uint maximum =>
      change (Except.ok (.push
        (.sized (unsignedByteWidth maximum) (.cast .native valueExpr)) true) :
        Except String Impact.Op) = .ok stored at storedAccepted
      exact (Except.ok.inj storedAccepted).symm
  rw [keyShape, storedShape] at resultAccepted
  refine ⟨slot, located, ?_⟩
  cases keySupport <;> cases resultAccepted <;> rfl

/-- The slot that a cell write pushes names a declared field. -/
theorem written_slot_lt {state : List StateDecl} {name : String} {ty : Ty}
    {expression : Expr ty} {before next : Impact.Plan} {slot : Nat}
    {value insert : Impact.Op}
    (accepted : Impact.appendEffect state (.writeCell name ty expression) before = .ok next)
    (shape : next.operations = before.operations ++ [.push (Impact.slotKey slot), value, insert]) :
    slot < state.length := by
  simp only [Impact.appendEffect, bind_ok] at accepted
  obtain ⟨found, located, stored, _, result⟩ := accepted
  have same := (congrArg Impact.Plan.operations (Except.ok.inj result)).trans shape
  simp only [List.append_cancel_left_eq, List.cons.injEq, Impact.Op.push.injEq,
    Impact.slotKey, Impact.Aligned.sized.injEq, Expr.native.injEq] at same
  have present := stateSlot_found state name found located
  exact same.1.1.2 ▸ (List.findIdx?_eq_some_iff_getElem.mp present).1

/-- A typed canonical cell write evaluates to the actual emitted slot and
value, with the slot bound derived from the admitted declaration count. -/
theorem writeCell_candidate_eval (state : List StateDecl) (name : String)
    (ty : Ty) (expression : Expr ty) (base : Impact.Plan)
    (ctx : EvalContext) (env : EvalEnv) (value : ty.Denote)
    (accepted : Impact.appendEffect state (.writeCell name ty expression) {} = .ok base)
    (cellDecl : Impact.CellDeclaration state name ty)
    (stateBound : state.length ≤ Backend.Impact.rootSegmentLength)
    (modulus : ctx.modulus = Field.modulus)
    (evaluated : expression.eval ctx env = .ok value)
    (canonical : Canonical ty value) :
    ∃ slot, state.findIdx? (·.name == name) = some slot ∧
      base.operations.mapM (GenericStateOps.evalOp ctx env) =
        .ok (GenericStateVM.writeCellOps slot
          (GenericStateEncoding.storedCell ty value)) := by
  obtain ⟨support⟩ := scalarType_of_canonical canonical
  obtain ⟨slot, located, shape⟩ := writeCell_scalar_chunk state name ty
    expression base support cellDecl accepted
  have inside := (List.findIdx?_eq_some_iff_getElem.mp located).1
  have slotBound : slot < 256 := Nat.lt_of_lt_of_le inside (Nat.le_trans stateBound (by decide))
  have nativeValue := scalarProjection_eval support ctx env expression value
    modulus evaluated canonical
  refine ⟨slot, located, ?_⟩
  rw [shape]
  have slotAligned := GenericStateOps.evalAligned_slotKey ctx env slot modulus slotBound
  simp [GenericStateVM.writeCellOps, GenericStateOps.evalOp, slotAligned,
    GenericStateOps.evalAligned_stored ctx env _ _ (storedCell_fits canonical)
      nativeValue] <;> rfl

/-- Map key and value projection preserve their canonical field encodings at
the exact slot selected by production state lookup. -/
theorem writeMap_candidate_eval (state : List StateDecl) (name : String)
    (keyTy valueTy : Ty) (keyExpr : Expr keyTy) (valueExpr : Expr valueTy)
    (base : Impact.Plan) (ctx : EvalContext) (env : EvalEnv)
    (key : keyTy.Denote) (value : valueTy.Denote)
    (accepted : Impact.appendEffect state
      (.writeMap name keyTy valueTy keyExpr valueExpr) {} = .ok base)
    (modulus : ctx.modulus = Field.modulus)
    (keyEval : keyExpr.eval ctx env = .ok key)
    (valueEval : valueExpr.eval ctx env = .ok value)
    (keyCanonical : Canonical keyTy key) (valueCanonical : Canonical valueTy value) :
    ∃ slot, state.findIdx? (·.name == name) = some slot ∧
      base.operations.mapM (GenericStateOps.evalOp ctx env) =
        .ok (GenericStateVM.writeMapOps slot
          (GenericStateEncoding.storedCell keyTy key)
          (GenericStateEncoding.storedCell valueTy value)) := by
  obtain ⟨keySupport⟩ := scalarType_of_canonical keyCanonical
  obtain ⟨valueSupport⟩ := scalarType_of_canonical valueCanonical
  obtain ⟨slot, located, shape⟩ := writeMap_scalar_chunk state name keyTy valueTy
    keyExpr valueExpr base keySupport valueSupport accepted
  have keyNative := scalarProjection_eval keySupport ctx env keyExpr key
    modulus keyEval keyCanonical
  have valueNative := scalarProjection_eval valueSupport ctx env valueExpr value
    modulus valueEval valueCanonical
  refine ⟨slot, located, ?_⟩
  rw [shape]
  simp [GenericStateVM.writeMapOps, GenericStateOps.evalOp,
    GenericStateOps.evalAligned_stored ctx env _ _ (storedCell_fits keyCanonical)
      keyNative,
    GenericStateOps.evalAligned_stored ctx env _ _ (storedCell_fits valueCanonical)
      valueNative] <;> rfl

end Noctium.Verification.GenericStateWriteEvaluation
