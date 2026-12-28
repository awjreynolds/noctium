import Noctium.Backend.Impact.EffectBoundaries
import Noctium.Backend.Impact.PublicInputs
import Noctium.Backend.Impact.RootNesting
import Noctium.Backend.Impact.Validation
import Noctium.Disclosure

namespace Noctium.Backend.Impact

private def ledgerCapabilities : Capabilities :=
  {Capabilities.crypto with stateMaps := true}

/-- Final production gate for a symbolic native plan. -/
def finishPlan (entry : Entrypoint) (result : Except String Plan) : Except Diagnostic Plan :=
  match result with
  | .ok plan =>
    match plan.validate entry with
    | .ok _ => pure plan
    | .error message => throw {span := entry.span, message}
  | .error message => throw {span := entry.span, message}

/-- Final production gate using the capability set selected for the target. -/
def finishPlanWithCapabilities (caps : Capabilities) (entry : Entrypoint)
    (result : Except String Plan) : Except Diagnostic Plan :=
  match result with
  | .ok plan =>
    match plan.validateWithCapabilities entry caps with
    | .ok _ => pure plan
    | .error message => throw {span := entry.span, message}
  | .error message => throw {span := entry.span, message}

private theorem finishPlanWithCapabilities_success_valid (caps : Capabilities)
    (entry : Entrypoint) (result : Except String Plan) (plan : Plan)
    (accepted : finishPlanWithCapabilities caps entry result = .ok plan) :
    plan.validateWithCapabilities entry caps = .ok () := by
  cases result with
  | error message => simp [finishPlanWithCapabilities] at accepted
  | ok rawPlan =>
    cases validation : rawPlan.validateWithCapabilities entry caps with
    | error message => simp [finishPlanWithCapabilities, validation] at accepted
    | ok valid =>
      simp [finishPlanWithCapabilities, validation] at accepted
      simp only [Pure.pure, Except.pure] at accepted
      cases accepted
      cases valid
      exact validation

/-- Source names checked against the prefix reserved for transcript bindings. -/
def sourceNames (entry : Entrypoint) : List String :=
  entry.circuit.inputs.map (·.name) ++ entry.circuit.outputs.map (·.name) ++
  entry.effects.flatMap (fun effect => match effect with
    | .readCell _ destination _ | .readMap _ destination .. |
        .readMember _ destination .. | .readPath _ destination .. |
        .memberPath _ destination .. | .counterRead _ destination .. |
        .counterLessThan _ destination .. |
        .mapSize _ destination .. |
        .readContractAddress destination | .readTokenBalance destination .. |
        .mapIsEmpty _ destination .. | .listLength _ destination .. |
        .merkleTreeIsFull _ destination | .merkleTreeCheckRoot _ _ destination |
        .merkleTreeIsFullAt _ _ destination | .merkleTreeCheckRootAt _ _ _ destination |
        .blockTimeCompare destination .. | .readRecordMap _ destination .. |
        .memberRecordMap _ destination .. | .memberRecordSet _ destination .. => [destination]
    | .readCaller destinations => destinations.types.map Prod.fst
    | .readCompositePath _ _ _ _ destinations => destinations.map Prod.fst
    | .readRecordMapComposite _ destination _ _ destinations _ =>
      destination :: destinations.map Prod.fst
    | .listHead _ _ _ _ destinations => destinations.map Prod.fst
    | .require .. | .requireAbsent .. | .requireContractCaller .. | .checkpoint |
        .writeCell .. | .writeMap .. | .writeRecordMap .. | .writeRecordMapComposite .. |
        .removeRecordMap .. | .insertPath .. | .writePath .. | .writeCompositePath .. |
        .emptyMapPath .. | .removePath .. | .setInsert .. | .setInsertRecord .. |
        .removeRecordSet .. | .numberedInsert .. | .counterBound .. | .counterAdjust .. |
        .counterReset .. | .listPushFront .. | .listPopFront .. | .listReset .. |
        .merkleTreeInsertHash .. | .merkleTreeInsertHashIndex .. | .merkleTreeReset .. |
        .merkleTreeResetHistory .. | .merkleTreeInsertHashAt .. |
        .merkleTreeInsertHashIndexAt .. | .merkleTreeResetAt .. |
        .merkleTreeResetHistoryAt .. | .claimContractCall .. | .claimShielded .. |
        .mintShielded .. | .mintUnshielded .. | .incUnshieldedInputs .. |
        .incUnshieldedOutputs .. | .claimUnshieldedCoinSpend .. | .emitEvent .. |
        .shielded .. => [])

/-- Return a checked plan with the exclusive operation end for each effect or reject the entry. -/
def lowerWithEffectBoundaries (state : List StateDecl) (entry : Entrypoint) :
    Except Diagnostic (Plan × List Nat) := do
  entry.validate ledgerCapabilities state
  Disclosure.entrypoint entry
  let result : Except String (Plan × List Nat) := do
    let mut plan : Plan := {}
    if (sourceNames entry).any (·.startsWith "_noctium_") then
      throw "source names beginning '_noctium_' are reserved by the native transcript producer"
    -- Public parameters must appear among Popeq reads consumed by public_input.
    plan ← publicInputPlan entry.circuit.inputs plan
    appendEffectsGuardedWithBoundaries state entry.effects entry.effectGuards plan
  let (plan, boundaries) ← result.mapError fun message => {span := entry.span, message}
  pure ((← finishPlan entry (.ok plan)), boundaries)

/-- Lower with target-selected expression capabilities and retain the source
effect boundaries used by host callback compilation. -/
def lowerWithEffectBoundariesWithCapabilities (caps : Capabilities)
    (state : List StateDecl) (entry : Entrypoint) :
    Except Diagnostic (Plan × List Nat) := do
  entry.validate {caps with stateMaps := true} state
  Disclosure.entrypoint entry
  let result : Except String (Plan × List Nat) := do
    let mut plan : Plan := {}
    if (sourceNames entry).any (·.startsWith "_noctium_") then
      throw "source names beginning '_noctium_' are reserved by the native transcript producer"
    plan ← publicInputPlan entry.circuit.inputs plan
    appendEffectsGuardedWithBoundaries state entry.effects entry.effectGuards plan
  let (plan, boundaries) ← result.mapError fun message => {span := entry.span, message}
  pure ((← finishPlanWithCapabilities caps entry (.ok plan)), boundaries)

/-- Successful target-aware lowering proves the plan passed validation under
the same capabilities selected for that target. -/
theorem lowerWithEffectBoundariesWithCapabilities_validated (caps : Capabilities)
    (state : List StateDecl) (entry : Entrypoint) (plan : Plan) (boundaries : List Nat)
    (lowered : lowerWithEffectBoundariesWithCapabilities caps state entry =
      .ok (plan, boundaries)) :
    plan.validateWithCapabilities entry caps = .ok () := by
  unfold lowerWithEffectBoundariesWithCapabilities at lowered
  simp only [exceptBindOk] at lowered
  rcases lowered with ⟨_, _, ⟨_, _, ⟨result, _, ⟨finished, finishAccepted, outputAccepted⟩⟩⟩⟩
  rcases result with ⟨rawPlan, rawBoundaries⟩
  have outputPair : (finished, rawBoundaries) = (plan, boundaries) := by
    change Except.ok (finished, rawBoundaries) = Except.ok (plan, boundaries) at outputAccepted
    exact Except.ok.inj outputAccepted
  have finishedEq : finished = plan := congrArg Prod.fst outputPair
  rw [← finishedEq]
  exact finishPlanWithCapabilities_success_valid caps entry (.ok rawPlan) finished finishAccepted

private theorem exceptMapErrorOk {α ε δ : Type} (mapError : ε → δ)
    (source : Except ε α) (value : α) :
    source.mapError mapError = .ok value ↔ source = .ok value := by
  cases source <;> simp [Except.mapError]

/-- Successful lowering excludes user names with the generated transcript
prefix before it appends any public-input or effect operation. -/
theorem lowerWithEffectBoundaries_sourceNamesChecked (state : List StateDecl)
    (entry : Entrypoint) (plan : Plan) (boundaries : List Nat)
    (accepted : lowerWithEffectBoundaries state entry = .ok (plan, boundaries)) :
    (sourceNames entry).any (·.startsWith "_noctium_") = false := by
  unfold lowerWithEffectBoundaries at accepted
  simp only [exceptBindOk] at accepted
  obtain ⟨_, _, _, _, result, raw, _⟩ := accepted
  rw [exceptMapErrorOk] at raw
  cases reserved : (sourceNames entry).any (·.startsWith "_noctium_") with
  | false => rfl
  | true =>
    simp only [reserved, ite_true] at raw
    cases raw

theorem lowerWithEffectBoundaries_inputPrefix (state : List StateDecl)
    (entry : Entrypoint) (plan : Plan) (boundaries : List Nat)
    (accepted : lowerWithEffectBoundaries state entry = .ok (plan, boundaries)) :
    ∃ inputPlan,
      publicInputPlan entry.circuit.inputs {} = .ok inputPlan ∧
      appendEffectsGuardedWithBoundaries state entry.effects entry.effectGuards inputPlan =
        .ok (plan, boundaries) := by
  unfold lowerWithEffectBoundaries at accepted
  simp only [exceptBindOk] at accepted
  rcases accepted with ⟨_, _, ⟨_, _, ⟨result, resultAccepted,
    ⟨finished, finishAccepted, outputAccepted⟩⟩⟩⟩
  rcases result with ⟨rawPlan, rawBoundaries⟩
  have outputPair : (finished, rawBoundaries) = (plan, boundaries) := by
    change Except.ok (finished, rawBoundaries) = Except.ok (plan, boundaries) at outputAccepted
    exact (Except.ok.inj outputAccepted)
  rcases Prod.mk.inj outputPair with ⟨finishedEq, boundariesEq⟩
  have finishIdentity : finished = rawPlan := by
    cases validation : rawPlan.validate entry with
    | error message =>
      simp [finishPlan, validation] at finishAccepted
    | ok valid =>
      simp [finishPlan, validation] at finishAccepted
      have pureResult : (pure rawPlan : Except Diagnostic Plan) = .ok rawPlan := rfl
      rw [pureResult] at finishAccepted
      exact (Except.ok.inj finishAccepted).symm
  have rawPlanEq : rawPlan = plan := finishIdentity.symm.trans finishedEq
  simp only [exceptMapErrorOk] at resultAccepted
  split at resultAccepted
  · change (Except.error
      "source names beginning '_noctium_' are reserved by the native transcript producer" :
        Except String (Plan × List Nat)) = Except.ok (rawPlan, rawBoundaries) at resultAccepted
    cases resultAccepted
  · simp only [exceptBindOk] at resultAccepted
    rcases resultAccepted with ⟨inputPlan, inputAccepted, effectsAccepted⟩
    rw [rawPlanEq, boundariesEq] at effectsAccepted
    exact ⟨inputPlan, inputAccepted, effectsAccepted⟩

/-- Return the validated logical plan for an entry or its diagnostic. -/
def lower (state : List StateDecl) (entry : Entrypoint) : Except Diagnostic Plan :=
  (lowerWithEffectBoundaries state entry).map Prod.fst

/-- Lower with a target-specific expression capability set. State capabilities
are enabled for entrypoint checking because the native ledger executor still
owns the state operations. The legacy `lower` path keeps its pinned defaults. -/
def lowerWithCapabilities (caps : Capabilities) (state : List StateDecl)
    (entry : Entrypoint) : Except Diagnostic Plan :=
  (lowerWithEffectBoundariesWithCapabilities caps state entry).map Prod.fst

/-- A successful capability-selected lowering result passed the same final
plan validation used by the target-aware entrypoint. -/
theorem lowerWithCapabilities_validated (caps : Capabilities) (state : List StateDecl)
    (entry : Entrypoint) (plan : Plan)
    (lowered : lowerWithCapabilities caps state entry = .ok plan) :
    plan.validateWithCapabilities entry caps = .ok () := by
  unfold lowerWithCapabilities at lowered
  cases boundaryResult : lowerWithEffectBoundariesWithCapabilities caps state entry with
  | error failure => simp [boundaryResult, Except.map] at lowered
  | ok pair =>
    cases pair with
    | mk completed boundaries =>
      have completedEq : completed = plan := by
        simpa [boundaryResult, Except.map] using lowered
      subst plan
      exact lowerWithEffectBoundariesWithCapabilities_validated caps state entry
        completed boundaries boundaryResult

private theorem finishPlan_success_valid (entry : Entrypoint) (result : Except String Plan)
    (plan : Plan) (accepted : finishPlan entry result = .ok plan) :
    plan.validate entry = .ok () := by
  cases result with
  | error message => simp [finishPlan] at accepted
  | ok rawPlan =>
    cases validation : rawPlan.validate entry with
    | error message => simp [finishPlan, validation] at accepted
    | ok valid =>
      simp [finishPlan, validation] at accepted
      simp only [Pure.pure, Except.pure] at accepted
      cases accepted
      cases valid
      exact validation

/-- A successful lowering result passed production plan validation. -/
theorem lower_validated (state : List StateDecl) (entry : Entrypoint)
    (plan : Plan) (lowered : lower state entry = .ok plan) :
    plan.validate entry = .ok () := by
  unfold lower at lowered
  cases lowerResult : lowerWithEffectBoundaries state entry with
  | error failure =>
    have impossible : False := by simp [lowerResult, Except.map] at lowered
    exact impossible.elim
  | ok pair =>
    cases pair with
    | mk completed boundaries =>
      have completedEq : completed = plan := by
        simpa [lowerResult, Except.map] using lowered
      subst plan
      have accepted : lowerWithEffectBoundaries state entry =
          .ok (completed, boundaries) := lowerResult
      unfold lowerWithEffectBoundaries at accepted
      simp only [exceptBindOk] at accepted
      rcases accepted with ⟨_, _, ⟨_, _, ⟨result, _,
        ⟨finished, finishAccepted, outputAccepted⟩⟩⟩⟩
      rcases result with ⟨rawPlan, rawBoundaries⟩
      have outputPair : (finished, rawBoundaries) = (completed, boundaries) := by
        change Except.ok (finished, rawBoundaries) =
          Except.ok (completed, boundaries) at outputAccepted
        exact Except.ok.inj outputAccepted
      have finishedEq : finished = completed := congrArg Prod.fst outputPair
      rw [← finishedEq]
      exact finishPlan_success_valid entry (.ok rawPlan) finished finishAccepted

/-- Every plan returned by lowering has its symbolic guards validated against
the same expression environment used by `Plan.validate`. -/
theorem lower_guards_validate (state : List StateDecl) (entry : Entrypoint)
    (plan : Plan) (lowered : lower state entry = .ok plan) :
    validateConstraints Capabilities.crypto (plan.typeEnvironment entry) entry.span plan.guards =
      .ok () := by
  exact Plan.validate_guardConstraints_success plan entry (lower_validated state entry plan lowered)

/-- Place logical operations in the contract root or report a layout error. -/
def nestPlan (state : List StateDecl) (entry : Entrypoint) (plan : Plan) : Except Diagnostic Plan :=
  (plan.nestRoot state.length).mapError fun message => {span := entry.span, message}

/-- The operations that the ledger runs for an entrypoint. -/
def lowerLedger (state : List StateDecl) (entry : Entrypoint) : Except Diagnostic Plan := do
  nestPlan state entry (← lower state entry)

def lowerLedgerWithCapabilities (caps : Capabilities) (state : List StateDecl)
    (entry : Entrypoint) : Except Diagnostic Plan := do
  nestPlan state entry (← lowerWithCapabilities caps state entry)

theorem lowerLedger_ok (state : List StateDecl) (entry : Entrypoint) (nested : Plan) :
    lowerLedger state entry = .ok nested ↔
      ∃ plan, lower state entry = .ok plan ∧ nestPlan state entry plan = .ok nested := by
  unfold lowerLedger
  cases lower state entry with
  | error _ => simp [bind, Except.bind]
  | ok plan => simp [bind, Except.bind]

theorem lowerLedgerWithCapabilities_ok (caps : Capabilities) (state : List StateDecl)
    (entry : Entrypoint) (nested : Plan) :
    lowerLedgerWithCapabilities caps state entry = .ok nested ↔
      ∃ plan, lowerWithCapabilities caps state entry = .ok plan ∧
        nestPlan state entry plan = .ok nested := by
  unfold lowerLedgerWithCapabilities
  cases lowerWithCapabilities caps state entry with
  | error _ => simp [bind, Except.bind]
  | ok plan => simp [bind, Except.bind]

/-- A plan with at most fifteen root fields is the sequence that the ledger runs. -/
theorem nestPlan_flat {state : List StateDecl} (small : state.length ≤ rootSegmentLength)
    (entry : Entrypoint) (plan : Plan) (aligned : plan.Aligned)
    (checked : plan.checkOperands = .ok ()) :
    nestPlan state entry plan = .ok plan := by
  rw [nestPlan, Plan.nestRoot_flat small plan aligned checked]
  rfl

theorem lower_aligned {state : List StateDecl} {entry : Entrypoint} {plan : Plan}
    (ok : lower state entry = .ok plan) : plan.Aligned :=
  (plan.validate_activity_success entry (lower_validated state entry plan ok)).1

theorem lowerLedger_operands {state : List StateDecl} {entry : Entrypoint} {nested : Plan}
    (ok : lowerLedger state entry = .ok nested) : nested.checkOperands = .ok () := by
  obtain ⟨plan, _, accepted⟩ := (lowerLedger_ok _ _ _).mp ok
  unfold nestPlan at accepted
  cases h : plan.nestRoot state.length with
  | error => simp [h, Except.mapError] at accepted
  | ok result =>
    rw [h] at accepted
    cases accepted
    exact (Plan.nestRoot_checked h).2

theorem lowerLedger_aligned {state : List StateDecl} {entry : Entrypoint} {nested : Plan}
    (ok : lowerLedger state entry = .ok nested) : nested.Aligned := by
  obtain ⟨plan, _, accepted⟩ := (lowerLedger_ok _ _ _).mp ok
  unfold nestPlan at accepted
  cases h : plan.nestRoot state.length with
  | error message => simp [h, Except.mapError] at accepted
  | ok result =>
    rw [h] at accepted
    cases accepted
    exact Plan.nestRoot_aligned h

theorem lowerLedger_flat {state : List StateDecl} (small : state.length ≤ rootSegmentLength)
    (entry : Entrypoint) : lowerLedger state entry = lower state entry := by
  unfold lowerLedger
  cases h : lower state entry with
  | error _ => rfl
  | ok plan =>
    exact nestPlan_flat small entry plan (lower_aligned h)
      (Plan.validate_operands (lower_validated state entry plan h))

end Noctium.Backend.Impact
