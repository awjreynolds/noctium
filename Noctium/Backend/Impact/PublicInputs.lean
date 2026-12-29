import Noctium.Backend.Impact.Plan

namespace Noctium.Backend.Impact

private def publicInputStep (input : Input) (plan : Plan) : Except String Plan := do
  if input.visibility != .«public» then return plan
  match input.ty with
  | .bytes 32 =>
    let bytes : Expr (.bytes 32) := .ref input.name
    let value := Aligned.bytes32 bytes
    pure {plan with
      operations := plan.operations ++ [.push value, .popeq value]
      reads := plan.reads ++ [{name := input.name, ty := .bytes 32}]}
  | .bytes 0 => pure plan
  | .bytes length =>
    let bytes : Expr (.bytes length) := .ref input.name
    let value := Aligned.bytes length bytes
    pure {plan with
      operations := plan.operations ++ [.push value, .popeq value]
      reads := plan.reads ++ [{name := input.name, ty := .bytes length}]}
  | .jubjubScalar => do
    let scalar : Expr .jubjubScalar := .ref input.name
    let value := Aligned.field (.jubjubScalarToNative scalar)
    let name := input.publicProjectionIdentifiers[0]!
    pure {plan with
      operations := plan.operations ++ [.push value, .popeq value]
      reads := plan.reads ++ [{name, ty := .native}]}
  | .jubjubPoint => do
    let point : Expr .jubjubPoint := .ref input.name
    let mut result := plan
    for index in [0, 1] do
      let value := Aligned.field (.jubjubCoordinate point index)
      let name := input.publicProjectionIdentifiers[index]!
      result := {result with
        operations := result.operations ++ [.push value, .popeq value]
        reads := result.reads ++ [{name, ty := .native}]}
    pure result
  | .foreign kind => do
    let value : Expr (.foreign kind) := .ref input.name
    let mut result := plan
    for index in List.range kind.encodedFieldCount do
      let aligned := Aligned.field (.foreignEncodedField value index)
      let name := input.publicProjectionIdentifiers[index]!
      result := {result with
        operations := result.operations ++ [.push aligned, .popeq aligned]
        reads := result.reads ++ [{name, ty := .native}]}
    pure result
  | .opaqueBytes => do
    let value := Aligned.compress (.ref input.name)
    pure {plan with
      operations := plan.operations ++ [.push value, .popeq value]
      reads := plan.reads ++ [{name := input.name, ty := .opaqueBytes}]}
  | .opaqueString => do
    let value := Aligned.compressString (.ref input.name)
    pure {plan with
      operations := plan.operations ++ [.push value, .popeq value]
      reads := plan.reads ++ [{name := input.name, ty := .opaqueString}]}
  | .native | .bool | .uint _ => do
    let value := Aligned.field (← nativeRead input.ty input.name)
    pure { plan with
      operations := plan.operations ++ [.push value, .popeq value]
      reads := plan.reads ++ [{name := input.name, ty := input.ty}] }

private def appendPublicInput := publicInputStep

/-- The exact public-input prefix used before source effects. -/
def publicInputPlan (inputs : List Input) (initial : Plan := {}) : Except String Plan :=
  inputs.foldlM (fun plan input => appendPublicInput input plan) initial

/-- Reads introduced by one public circuit input, in the order used by the
public transcript. Compound curve and foreign values contribute their native
projections in projection order. -/
def publicInputReads (input : Input) : List Read :=
  if input.visibility != .«public» then [] else
  match input.ty with
  | .bytes 0 => []
  | .bytes length => [{name := input.name, ty := .bytes length}]
  | .jubjubScalar =>
    [{name := input.publicProjectionIdentifiers[0]!, ty := .native}]
  | .jubjubPoint =>
    [{name := input.publicProjectionIdentifiers[0]!, ty := .native},
      {name := input.publicProjectionIdentifiers[1]!, ty := .native}]
  | .foreign kind =>
    (List.range kind.encodedFieldCount).map fun index =>
      {name := input.publicProjectionIdentifiers[index]!, ty := .native}
  | .opaqueBytes => [{name := input.name, ty := .opaqueBytes}]
  | .opaqueString => [{name := input.name, ty := .opaqueString}]
  | .native | .bool | .uint _ => [{name := input.name, ty := input.ty}]

private theorem visibilityNePublic (visibility : Visibility) :
    (visibility != .public) = (visibility == .private) := by
  cases visibility <;> decide

private theorem visibilityEqPrivate (visibility : Visibility) :
    (visibility == .private) = (if visibility = .private then true else false) := by
  cases visibility <;> decide

private theorem foldl_planReads_append {α} (items : List α) (initial : Plan)
    (step : Plan → α → Plan) (read : α → Read)
    (stepReads : ∀ plan item, (step plan item).reads = plan.reads ++ [read item]) :
    (items.foldl step initial).reads = initial.reads ++ items.map read := by
  induction items generalizing initial with
  | nil => simp
  | cons item rest ih =>
    simp only [List.foldl_cons]
    rw [ih, stepReads]
    simp [List.map, List.append_assoc]

private theorem publicInputStep_reads (input : Input) (initial result : Plan)
    (accepted : publicInputStep input initial = .ok result) :
    result.reads = initial.reads ++ publicInputReads input := by
  cases input with
  | mk name ty visibility span =>
    cases visibility <;> cases ty
    case public.bytes length =>
      by_cases is32 : length = 32
      · subst length
        simp [publicInputStep, publicInputReads, visibilityNePublic, visibilityEqPrivate]
          at accepted ⊢ <;> cases accepted <;> rfl
      · by_cases isZero : length = 0
        · subst length
          simp [publicInputStep, publicInputReads, visibilityNePublic, visibilityEqPrivate]
            at accepted ⊢ <;> cases accepted <;> rfl
        · simp [publicInputStep, publicInputReads, visibilityNePublic,
            visibilityEqPrivate] at accepted ⊢ <;> cases accepted <;> rfl
    case public.foreign kind =>
      simp [publicInputStep, publicInputReads, Input.publicProjectionIdentifiers,
        visibilityNePublic, visibilityEqPrivate] at accepted ⊢
      cases accepted
      apply foldl_planReads_append
      intro plan index
      rfl
    all_goals
      simp [publicInputStep, publicInputReads, Input.publicProjectionIdentifiers,
        nativeRead, visibilityNePublic, visibilityEqPrivate] at accepted ⊢ <;>
        cases accepted <;> rfl

private theorem folded_plan_projection {α β : Type} (items : List α) (initial : Plan)
    (step : Plan → α → Plan) (projection : Plan → β)
    (preserves : ∀ plan item, projection (step plan item) = projection plan) :
    projection (items.foldl step initial) = projection initial := by
  induction items generalizing initial with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldl_cons, ih, preserves]

private theorem publicInputStep_guard_frames (input : Input) (before after : Plan)
    (accepted : publicInputStep input before = .ok after) :
    after.guards = before.guards ∧ after.activityGuards = before.activityGuards := by
  cases input with
  | mk name ty visibility span =>
    cases visibility <;> cases ty
    case public.bytes length =>
      by_cases is32 : length = 32
      · subst length
        simp [publicInputStep, visibilityNePublic, visibilityEqPrivate] at accepted
        cases accepted
        exact ⟨rfl, rfl⟩
      · by_cases isZero : length = 0
        · subst length
          simp [publicInputStep, visibilityNePublic, visibilityEqPrivate] at accepted
          cases accepted
          exact ⟨rfl, rfl⟩
        · simp [publicInputStep, visibilityNePublic, visibilityEqPrivate] at accepted
          cases accepted
          exact ⟨rfl, rfl⟩
    case public.foreign kind =>
      simp [publicInputStep, Input.publicProjectionIdentifiers, visibilityNePublic,
        visibilityEqPrivate] at accepted
      cases accepted
      constructor
      · apply folded_plan_projection
        intro plan index
        rfl
      · apply folded_plan_projection
        intro plan index
        rfl
    all_goals
      simp [publicInputStep, nativeRead, visibilityNePublic, visibilityEqPrivate] at accepted <;>
        cases accepted <;> exact ⟨rfl, rfl⟩

private theorem publicInputStep_activity_guards (input : Input) (before after : Plan)
    (accepted : publicInputStep input before = .ok after) :
    after.activityGuards = before.activityGuards :=
  (publicInputStep_guard_frames input before after accepted).2

private theorem publicInputPlan_guard_frames (inputs : List Input) (before after : Plan)
    (accepted : publicInputPlan inputs before = .ok after) :
    after.guards = before.guards ∧ after.activityGuards = before.activityGuards := by
  induction inputs generalizing before with
  | nil =>
    simp [publicInputPlan] at accepted
    cases accepted
    exact ⟨rfl, rfl⟩
  | cons input rest ih =>
    change (publicInputStep input before >>= fun next => publicInputPlan rest next) = .ok after
      at accepted
    rw [exceptBindOk] at accepted
    obtain ⟨next, step, tail⟩ := accepted
    exact ⟨(ih next tail).1.trans (publicInputStep_guard_frames input before next step).1,
      (ih next tail).2.trans (publicInputStep_guard_frames input before next step).2⟩

/-- Public input lowering leaves the source assertion list unchanged. -/
theorem publicInputPlan_guards (inputs : List Input) (before after : Plan)
    (accepted : publicInputPlan inputs before = .ok after) :
    after.guards = before.guards :=
  (publicInputPlan_guard_frames inputs before after accepted).1

/-- Public input lowering leaves the stored activity guard list unchanged. An
empty initial plan therefore starts the source effect trace unconditionally. -/
theorem publicInputPlan_activity_guards (inputs : List Input) (before after : Plan)
    (accepted : publicInputPlan inputs before = .ok after) :
    after.activityGuards = before.activityGuards :=
  (publicInputPlan_guard_frames inputs before after accepted).2

/-- A successful public-input fold records its generated reads in source
input order. Compound curve and foreign values follow their projection order. -/
theorem publicInputPlan_reads_order (inputs : List Input) (initial result : Plan)
    (accepted : publicInputPlan inputs initial = .ok result) :
    result.reads = initial.reads ++ inputs.flatMap publicInputReads := by
  induction inputs generalizing initial with
  | nil =>
    simp [publicInputPlan] at accepted
    cases accepted
    simp
  | cons input rest ih =>
    change (publicInputStep input initial >>= fun next =>
      publicInputPlan rest next) = .ok result at accepted
    simp only [exceptBindOk] at accepted
    rcases accepted with ⟨next, firstAccepted, restAccepted⟩
    have first := publicInputStep_reads input initial next firstAccepted
    have remaining := ih next restAccepted
    rw [remaining, first]
    simp [List.flatMap_cons, List.append_assoc]

/-- Inputs accepted by the scalar transcript prefix: private values are
omitted, while public values use the scalar Native alignment. -/
def publicInputScalarCompatible (input : Input) : Prop :=
  input.visibility = .«private» ∨ input.ty = .native ∨ input.ty = .bool ∨
    ∃ maximum, input.ty = .uint maximum

/-- Exact operation pairs contributed by one public Native, Bool, or UInt
input. The list order matches the source input order. -/
def publicInputScalarOperations (input : Input) : List Op :=
  match input.visibility, input.ty with
  | .«public», .native =>
    let value := Aligned.field (.ref input.name : Expr .native)
    [.push value, .popeq value]
  | .«public», .bool =>
    let value := Aligned.field (.cast .native (.ref input.name : Expr .bool))
    [.push value, .popeq value]
  | .«public», .uint maximum =>
    let value := Aligned.field (.cast .native (.ref input.name : Expr (.uint maximum)))
    [.push value, .popeq value]
  | _, _ => []

private theorem publicInputStep_scalar_operations (input : Input)
    (initial result : Plan)
    (compatible : publicInputScalarCompatible input)
    (accepted : publicInputStep input initial = .ok result) :
    result.operations = initial.operations ++ publicInputScalarOperations input := by
  cases input with
  | mk name ty visibility span =>
    cases visibility with
    | «private» =>
      simp [publicInputStep, publicInputScalarOperations,
        visibilityNePublic, visibilityEqPrivate] at accepted ⊢ <;>
        cases accepted <;> rfl
    | «public» =>
      cases ty with
      | native | bool | uint _ =>
        simp [publicInputStep, publicInputScalarOperations, nativeRead,
          visibilityNePublic, visibilityEqPrivate] at accepted ⊢ <;>
          cases accepted <;> rfl
      | bytes length | opaqueBytes | opaqueString | jubjubScalar | jubjubPoint | foreign _ =>
        simp [publicInputScalarCompatible] at compatible

/-- For scalar-qualified circuit inputs, the fallible public-input fold emits
exactly the ordered scalar push/popeq pairs used by the VM prefix. -/
theorem publicInputPlan_scalar_operations (inputs : List Input) (initial plan : Plan)
    (accepted : publicInputPlan inputs initial = .ok plan)
    (compatible : ∀ input ∈ inputs, publicInputScalarCompatible input) :
    plan.operations = initial.operations ++
      inputs.flatMap publicInputScalarOperations := by
  induction inputs generalizing initial plan with
  | nil =>
    simp [publicInputPlan] at accepted
    cases accepted
    simp
  | cons input rest ih =>
    change (publicInputStep input initial >>= fun next =>
      publicInputPlan rest next) = .ok plan at accepted
    simp only [exceptBindOk] at accepted
    rcases accepted with ⟨next, firstAccepted, restAccepted⟩
    have firstShape := publicInputStep_scalar_operations input initial next
      (compatible input (by simp)) firstAccepted
    have restCompatible : ∀ item ∈ rest, publicInputScalarCompatible item := by
      intro item member
      exact compatible item (by simp [member])
    have restShape := ih next plan restAccepted restCompatible
    rw [restShape, firstShape]
    simp [List.flatMap_cons, List.append_assoc]

end Noctium.Backend.Impact
