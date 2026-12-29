import Noctium.Backend.PlanJson
import Noctium.Verification.ImpactWireDecoder

namespace Noctium.Verification.ImpactWireSoundness
open Lean Backend ImpactWireDecoder

/-- The alignment and expression JSON of a scalar operand. -/
inductive ProjectsAligned : Impact.Aligned → String → Json → Prop where
  | field (value : Expr .native) :
      ProjectsAligned (.field value) "field" (NativeExpression.toJson value)
  | sized (width : Nat) (value : Expr .native) (fits : 0 < width ∧ width ≤ 32) :
      ProjectsAligned (.sized width value) s!"bytes:{width}" (NativeExpression.toJson value)
  | bit (value : _root_.Bool) :
      ProjectsAligned (.bit value) "bit" (NativeExpression.toJson (.bool value))
  | bitExpr (value : Expr .bool) :
      ProjectsAligned (.bitExpr value) "bit" (NativeExpression.toJson value)

/-- The scalar schedule fields independently recovered from an Impact plan.
Guard and operand terms retain the runtime expression JSON. -/
inductive Projects : Impact.Op → Operation → Prop where
  | dup : Projects .dup .dup
  | index (slot : Nat) (path : _root_.Bool) (fits : slot < 2 ^ 32) :
      Projects (.index slot path) (.index slot path none)
  | mapIndex (slot : Nat) {key : Impact.Aligned} {alignment : String} {raw : Json}
      (fits : slot < 2 ^ 32) (aligned : ProjectsAligned key alignment raw)
      (nonNull : raw.isNull = Bool.false) :
      Projects (.mapIndex slot key) (.index slot Bool.false (some (alignment, raw)))
  | push (storage : _root_.Bool) {value : Impact.Aligned} {alignment : String} {raw : Json}
      (aligned : ProjectsAligned value alignment raw) :
      Projects (.push value storage) (.push storage alignment raw)
  | popeq {value : Impact.Aligned} {alignment : String} {raw : Json}
      (aligned : ProjectsAligned value alignment raw) :
      Projects (.popeq value) (.popeq alignment raw)
  | member : Projects .member .member
  | insert (levels : Nat) (fits : levels < 2 ^ 8) :
      Projects (.insert levels) (.insert levels)

def projectAligned? : Impact.Aligned → Option (String × Json)
  | .field value => some ("field", NativeExpression.toJson value)
  | .sized width value =>
      if 0 < width ∧ width ≤ 32 then some (s!"bytes:{width}", NativeExpression.toJson value)
      else none
  | .bit value => some ("bit", NativeExpression.toJson (.bool value))
  | .bitExpr value => some ("bit", NativeExpression.toJson value)
  | _ => none

/-- Project the scalar Impact operations supported by the wire decoder.
Operations outside this subset, and values outside the decoder's integer
bounds, are rejected. -/
def project? : Impact.Op → Option Operation
  | .dup => some .dup
  | .index slot path =>
      if slot < 2 ^ 32 then some (.index slot path none) else none
  | .mapIndex slot key =>
      match projectAligned? key with
      | some (alignment, raw) =>
          if slot < 2 ^ 32 ∧ raw.isNull = Bool.false then
            some (.index slot Bool.false (some (alignment, raw)))
          else none
      | none => none
  | .push value storage => (projectAligned? value).map fun (alignment, raw) =>
      .push storage alignment raw
  | .popeq value => (projectAligned? value).map fun (alignment, raw) => .popeq alignment raw
  | .member => some .member
  | .insert levels => if levels < 2 ^ 8 then some (.insert levels) else none
  | _ => none

theorem projectAligned?_sound {value : Impact.Aligned} {alignment : String} {raw : Json}
    (accepted : projectAligned? value = some (alignment, raw)) :
    ProjectsAligned value alignment raw := by
  cases value with
  | field value => cases accepted; exact .field value
  | bit value => cases accepted; exact .bit value
  | bitExpr value => cases accepted; exact .bitExpr value
  | sized width value =>
      by_cases fits : 0 < width ∧ width ≤ 32
      · rw [projectAligned?, ite_eq_left fits] at accepted
        cases accepted
        exact .sized width value fits
      · rw [projectAligned?, ite_eq_right fits] at accepted; cases accepted
  | _ => simp [projectAligned?] at accepted

/-- Every successful projection is justified by the existing relation. -/
theorem project?_sound {op : Impact.Op} {projected : Operation}
    (accepted : project? op = some projected) : Projects op projected := by
  cases op with
  | dup =>
      simp [project?] at accepted
      cases accepted
      exact .dup
  | index slot path =>
      by_cases fits : slot < 2 ^ 32
      · simp [project?, fits] at accepted
        cases accepted
        exact .index slot path fits
      · simp [project?, fits] at accepted
  | mapIndex slot key =>
      cases aligned : projectAligned? key with
      | none => simp [project?, aligned] at accepted
      | some operand =>
          obtain ⟨alignment, raw⟩ := operand
          simp only [project?, aligned] at accepted
          split at accepted
          · next bounds =>
              cases accepted
              exact .mapIndex slot bounds.1 (projectAligned?_sound aligned) bounds.2
          · simp at accepted
  | push value storage =>
      simp only [project?, Option.map_eq_some_iff] at accepted
      obtain ⟨⟨alignment, raw⟩, aligned, same⟩ := accepted
      cases same
      exact .push storage (projectAligned?_sound aligned)
  | popeq value =>
      simp only [project?, Option.map_eq_some_iff] at accepted
      obtain ⟨⟨alignment, raw⟩, aligned, same⟩ := accepted
      cases same
      exact .popeq (projectAligned?_sound aligned)
  | «member» =>
      simp [project?] at accepted
      cases accepted
      exact .member
  | «insert» levels =>
      by_cases fits : levels < 2 ^ 8
      · simp [project?, fits] at accepted
        cases accepted
        exact .insert levels fits
      · simp [project?, fits] at accepted
  | _ => simp [project?] at accepted

/-- Totalize indexed projection for callers that build a schedule. The
fallback applies only when the requested index is absent or unsupported. -/
def projectedOperation (plan : Impact.Plan) (index : Nat) : Operation :=
  (plan.operations[index]?.bind project?).getD .dup

/-- A successful projection check for every plan operation proves that each
indexed schedule entry belongs to `Projects`. -/
theorem projects_of_check (plan : Impact.Plan)
    (checked : plan.operations.all (fun op => (project? op).isSome) = Bool.true) :
    ∀ op index, (op, index) ∈ plan.operations.zipIdx →
      Projects op (projectedOperation plan index) := by
  intro op index inside
  have getOperation : plan.operations[index]? = some op :=
    List.mk_mem_zipIdx_iff_getElem?.mp inside
  have supported : (project? op).isSome = Bool.true :=
    (List.all_eq_true.mp checked) op (List.mem_of_getElem? getOperation)
  cases projectedEq : project? op with
  | none => simp [projectedEq] at supported
  | some projected =>
      have fallbackEq : projectedOperation plan index = projected := by
        simp [projectedOperation, getOperation, projectedEq]
      rw [fallbackEq]
      exact project?_sound projectedEq

private theorem alignmentSupported_of_projects {value : Impact.Aligned} {alignment : String}
    {raw : Json} (aligned : ProjectsAligned value alignment raw) :
    alignmentSupported alignment = Bool.true := by
  cases aligned with
  | sized width value fits =>
      unfold alignmentSupported
      rw [byteAlignmentWidth_render fits]
      simp
  | _ => simp [alignmentSupported]

private theorem decode_bare {operation : Impact.Op} {projected : Operation}
    (projects : Projects operation projected) :
    decodeBareOperation (Compiler.nativeOperationJson none operation) = .ok projected := by
  cases projects with
  | index slot path fits => exact decode_index_positional slot path fits
  | mapIndex slot fits aligned nonNull =>
      have supported := alignmentSupported_of_projects aligned
      cases aligned <;> exact decode_index_key slot _ _ fits supported nonNull
  | push storage aligned =>
      have supported := alignmentSupported_of_projects aligned
      cases aligned <;> exact decode_push storage _ _ supported
  | popeq aligned =>
      have supported := alignmentSupported_of_projects aligned
      cases aligned <;> exact decode_popeq _ _ supported
  | «insert» levels fits => exact decode_insert levels fits
  | dup => rfl
  | «member» => rfl

private def operationTag : Operation → String
  | .dup => "dup"
  | .index .. => "index"
  | .push .. => "push"
  | .popeq .. => "popeq"
  | .member => "member"
  | .insert .. => "insert"

theorem decode_operation {operation : Impact.Op} {projected : Operation}
    (projects : Projects operation projected) (guard : Option (Expr .bool))
    (guardValid : ∀ g, guard = some g → (NativeExpression.toJson g).isNull = Bool.false) :
    decodeOperation (Compiler.nativeOperationJson guard operation) =
      .ok ⟨guard.map NativeExpression.toJson, projected⟩ := by
  cases guard with
  | none =>
    have tag : ((Compiler.nativeOperationJson none operation).getObjVal? "op" >>=
        Json.getStr?) = .ok (operationTag projected) := by
      cases projects with
      | mapIndex _ _ aligned _ | push _ aligned | popeq aligned => cases aligned <;> rfl
      | _ => rfl
    have plain : operationTag projected ≠ "guarded" := by cases projected <;> simp [operationTag]
    exact decode_unguarded tag plain (decode_bare projects)
  | some guard =>
    exact decode_guarded (NativeExpression.toJson guard)
      (Compiler.nativeOperationJson none operation) (guardValid guard rfl)
      (decode_bare projects)

private def guardAt (plan : Impact.Plan) (index : Nat) : Option (Expr .bool) :=
  plan.activityGuards[index]?.getD none

def projectedSchedule (plan : Impact.Plan) (projected : Nat → Operation) :
    List ScheduledOperation :=
  plan.operations.zipIdx.map fun (_, index) =>
    ⟨(guardAt plan index).map NativeExpression.toJson, projected index⟩

private theorem decode_list {α : Type}
    (items : List α) (encode : α → Json) (project : α → ScheduledOperation)
    (pointwise : ∀ item ∈ items, decodeOperation (encode item) = .ok (project item)) :
    (items.map encode).mapM decodeOperation = .ok (items.map project) := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, List.mapM_cons,
      pointwise head (by simp),
      ih (fun item inside => pointwise item (List.mem_cons_of_mem _ inside))]
    rfl

/-- Recover the ordered operation and guard fields of the production Impact
tree. This result leaves expression interpretation to the runtime semantics. -/
theorem decode_nativePlanJson_operations
    (profile : TargetProfile) (contractName : Name) (state : List StateDecl)
    (ctor : Option Constructor) (ep : Entrypoint) (plan : Impact.Plan)
    (standaloneFile : _root_.Bool) {file : Lean.Name} (projected : Nat → Operation)
    (supported : ∀ op index, (op, index) ∈ plan.operations.zipIdx →
      Projects op (projected index))
    (guardValid : ∀ op index, (op, index) ∈ plan.operations.zipIdx →
      ∀ g, guardAt plan index = some g → (NativeExpression.toJson g).isNull = Bool.false) :
    decodePlanOperations
        (Compiler.nativePlanJson profile contractName state ctor ep plan
          standaloneFile (declaration := file)) =
      .ok (projectedSchedule plan projected) := by
  unfold decodePlanOperations
  rw [Compiler.nativePlanJson_operations]
  change ((plan.operations.zipIdx.map _).toArray.map (id : Json → Json)).toList.mapM
    decodeOperation = .ok _
  simp only [Array.map_id, List.toList_toArray]
  apply decode_list
  rintro ⟨op, index⟩ inside
  exact decode_operation (supported op index inside) (guardAt plan index)
    (guardValid op index inside)

end Noctium.Verification.ImpactWireSoundness
