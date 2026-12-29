import Noctium.Backend.Impact.Plan
import Noctium.Types.ValueSchema

namespace Noctium.Backend.Impact

private def expressionCapabilities : Capabilities := Capabilities.crypto

private def Plan.validateBeforeGuards (plan : Plan) (entry : Entrypoint) : Except String Unit := do
  plan.checkSizes
  unless (entry.returns.map Output.nativeReturnFieldCount).sum ≤ maxEntrypointReturnFields do
    throw "entrypoint return field limit exceeded"
  unless entry.returnViews.length ≤ maxEntrypointReturnFields do
    throw "entrypoint logical return view limit exceeded"
  for view in entry.returnViews do
    let compiled ← (Types.compileType view.environment view.type Types.defaultLimits).mapError (·.message)
    unless view.physicalFieldCount compiled.checked.expandedLeaves ≤ maxEntrypointReturnFields do
      throw "entrypoint return field limit exceeded"
    unless view.fields.length == view.physicalFieldCount compiled.checked.expandedLeaves do
      throw s!"logical return '{view.name}' field count does not match its type"
    discard (Types.schemaJson compiled)

private def Plan.validateGuardConstraintsWithCapabilities (plan : Plan) (entry : Entrypoint)
    (env : TypeEnv) (caps : Capabilities) : Except String Unit :=
  (validateConstraints caps env entry.span plan.guards)
    |>.mapError (·.message)

private def Plan.validateGuardConstraints (plan : Plan) (entry : Entrypoint)
    (env : TypeEnv) : Except String Unit :=
  (validateConstraints Capabilities.crypto env entry.span plan.guards)
    |>.mapError (·.message)

private def Plan.validateActivitySchedule (plan : Plan) : Except String Unit :=
  if plan.Aligned then
    .ok ()
  else
    .error "native activity guard schedule length mismatch"

private def validateActivityGuardWithCapabilities (caps : Capabilities) (env : TypeEnv) :
    Option (Expr .bool) → Except String Unit
  | none => .ok ()
  | some guard => guard.validate caps env

private def validateActivityGuard (env : TypeEnv) : Option (Expr .bool) → Except String Unit
  | none => .ok ()
  | some guard => guard.validate expressionCapabilities env

private def Plan.validateAfterGuardsWithCapabilities (plan : Plan) (env : TypeEnv)
    (caps : Capabilities) : Except String Unit := do
  Plan.validateActivitySchedule plan
  for guard in plan.activityGuards do validateActivityGuardWithCapabilities caps env guard
  for read in plan.reads do
    if read.components.isEmpty != read.schema.isNone then
      throw "native composite read schema/component metadata mismatch"
    if !read.components.isEmpty then
      unless uniqueNames (read.components.map Prod.fst) do
        throw "duplicate native composite read field binding"
      unless read.components.all (fun component =>
          component.2 == .native || component.2 == .bool ||
            (match component.2 with | .uint _ => true | _ => false) ||
            (match component.2 with | .bytes _ => true | _ => false) ||
            component.2 == .jubjubPoint) do
        throw "native composite reads require supported scalar fields"
      for (_, ty) in read.components do ty.validate caps
    if let some guard := read.guard then guard.validate caps env

private def Plan.validateAfterGuards (plan : Plan) (env : TypeEnv) : Except String Unit :=
  do
    Plan.validateActivitySchedule plan
    for guard in plan.activityGuards do validateActivityGuard env guard
    for read in plan.reads do
      if read.components.isEmpty != read.schema.isNone then
        throw "native composite read schema/component metadata mismatch"
      if !read.components.isEmpty then
        unless uniqueNames (read.components.map Prod.fst) do
          throw "duplicate native composite read field binding"
        unless read.components.all (fun component =>
            component.2 == .native || component.2 == .bool ||
              (match component.2 with | .uint _ => true | _ => false) ||
              (match component.2 with | .bytes _ => true | _ => false) ||
              component.2 == .jubjubPoint) do
          throw "native composite reads require supported scalar fields"
        for (_, ty) in read.components do ty.validate expressionCapabilities
      if let some guard := read.guard then guard.validate expressionCapabilities env

/-- Generated field expressions must retain the source/read types even though
their native representation is uniformly a field. -/
def Plan.validateWithCapabilities (plan : Plan) (entry : Entrypoint) (caps : Capabilities) :
    Except String Unit := do
  plan.validateBeforeGuards entry
  let env := plan.typeEnvironment entry
  for field in plan.fields do field.validate caps env
  plan.validateGuardConstraintsWithCapabilities entry env caps
  plan.validateAfterGuardsWithCapabilities env caps
  plan.checkOperands

def Plan.validate (plan : Plan) (entry : Entrypoint) : Except String Unit :=
  do
    plan.validateBeforeGuards entry
    let env := plan.typeEnvironment entry
    for field in plan.fields do field.validate expressionCapabilities env
    plan.validateGuardConstraints entry env
    plan.validateAfterGuards env
    plan.checkOperands

private theorem forIn_validate_success {α : Type} (items : List α)
    (validate : α → Except String Unit)
    (accepted : forIn items PUnit.unit (fun item (_ : PUnit) => do
      validate item
      pure (.yield PUnit.unit)) = .ok PUnit.unit) :
    ∀ item ∈ items, validate item = .ok () := by
  have step (item : α) :
      (do validate item; pure (.yield PUnit.unit) : Except String (ForInStep PUnit)) =
        (fun _ : Unit => ForInStep.yield PUnit.unit) <$> validate item := by
    cases validate item <;> rfl
  change forIn items PUnit.unit (fun item (_ : PUnit) => do
      validate item
      pure (.yield PUnit.unit)) = .ok PUnit.unit at accepted
  simp only [step, List.forIn_yield_eq_foldlM] at accepted
  have folded : items.foldlM (fun (_ : Unit) item => validate item) () = .ok () := by
    cases h : items.foldlM (fun (_ : Unit) item => validate item) () with
    | error reason =>
      have stepEq : (fun (_ : PUnit) item => (fun _ : Unit => PUnit.unit) <$> validate item) =
          fun (_ : PUnit) item => validate item := by
        funext _ item
        cases validate item <;> rfl
      rw [stepEq, h] at accepted
      cases accepted
    | ok result => cases result; rfl
  clear accepted
  induction items with
  | nil => simp
  | cons head tail ih =>
    rw [List.foldlM_cons] at folded
    cases first : validate head with
    | error reason => simp [first, Bind.bind, Except.bind] at folded
    | ok result =>
      cases result
      have tailCheck : tail.foldlM (fun (_ : Unit) item => validate item) () = .ok () := by
        simpa [first, Bind.bind, Except.bind] using folded
      intro item member
      rw [List.mem_cons] at member
      rcases member with rfl | member
      · exact first
      · exact ih tailCheck item member

theorem Plan.validate_guardConstraints_success (plan : Plan) (entry : Entrypoint)
    (accepted : plan.validate entry = .ok ()) :
    validateConstraints Capabilities.crypto (plan.typeEnvironment entry) entry.span plan.guards =
      .ok () := by
  unfold Plan.validate at accepted
  simp only [exceptBindOk] at accepted
  obtain ⟨_, _, accepted⟩ := accepted
  obtain ⟨_, _, accepted⟩ := accepted
  obtain ⟨_, guardAccepted, _⟩ := accepted
  cases guardResult : validateConstraints Capabilities.crypto
      (plan.typeEnvironment entry) entry.span plan.guards with
  | error diagnostic =>
      unfold Plan.validateGuardConstraints at guardAccepted
      rw [guardResult] at guardAccepted
      simp only [Except.mapError] at guardAccepted
      cases guardAccepted
  | ok result =>
      cases result
      rfl

/-- Successful plan validation checks every native field expression with the
same expression capabilities as the crypto runtime. -/
theorem Plan.validate_fields_success (plan : Plan) (entry : Entrypoint)
    (valid : plan.validate entry = .ok ()) :
    ∀ field ∈ plan.fields,
      field.validate Capabilities.crypto (plan.typeEnvironment entry) = .ok () := by
  unfold Plan.validate at valid
  simp only [exceptBindOk] at valid
  obtain ⟨_, _, valid⟩ := valid
  obtain ⟨fieldsResult, fieldsAccepted, _⟩ := valid
  cases fieldsResult
  have fieldsValid := forIn_validate_success plan.fields
    (fun field => field.validate expressionCapabilities (plan.typeEnvironment entry))
    fieldsAccepted
  intro field member
  change field.validate Capabilities.crypto (plan.typeEnvironment entry) = .ok ()
  exact fieldsValid field member

private theorem Plan.validateAfterGuards_activity_success (plan : Plan) (env : TypeEnv)
    (valid : plan.validateAfterGuards env = .ok ()) :
    (plan.activityGuards.isEmpty = true ∨
      plan.activityGuards.length = plan.operations.length) ∧
    ∀ guard, some guard ∈ plan.activityGuards →
      guard.validate expressionCapabilities env = .ok () := by
  unfold Plan.validateAfterGuards at valid
  simp only [exceptBindOk] at valid
  obtain ⟨_, scheduleAccepted, guardResult, guardsAccepted, _⟩ := valid
  cases guardResult
  have schedule : plan.Aligned := by
    unfold Plan.validateActivitySchedule at scheduleAccepted
    split at scheduleAccepted
    · assumption
    · cases scheduleAccepted
  have guardsValid := forIn_validate_success plan.activityGuards
    (validateActivityGuard env) guardsAccepted
  constructor
  · exact schedule
  · intro guard inside
    simpa [validateActivityGuard] using guardsValid (some guard) inside

/-- Successful plan validation checks activity schedule alignment and every
present activity guard in the same environment used by runtime admission. -/
theorem Plan.validate_activity_success (plan : Plan) (entry : Entrypoint)
    (valid : plan.validate entry = .ok ()) :
    (plan.activityGuards.isEmpty = Bool.true ∨
      plan.activityGuards.length = plan.operations.length) ∧
    ∀ guard, some guard ∈ plan.activityGuards →
      guard.validate Capabilities.crypto (plan.typeEnvironment entry) = .ok () := by
  unfold Plan.validate at valid
  simp only [exceptBindOk] at valid
  obtain ⟨_, _, valid⟩ := valid
  obtain ⟨_, _, valid⟩ := valid
  obtain ⟨_, _, _, afterAccepted, _⟩ := valid
  exact Plan.validateAfterGuards_activity_success plan (plan.typeEnvironment entry)
    afterAccepted

theorem Plan.validate_operands {plan : Plan} {entry : Entrypoint}
    (valid : plan.validate entry = .ok ()) : plan.checkOperands = .ok () := by
  unfold Plan.validate at valid
  simp only [exceptBindOk] at valid
  obtain ⟨_, _, _, _, _, _, _, _, checked⟩ := valid
  exact checked

end Noctium.Backend.Impact
