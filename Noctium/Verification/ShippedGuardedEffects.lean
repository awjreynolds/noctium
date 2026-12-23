import Noctium.Verification.GenericStateConverseNativeTrace
import Noctium.Verification.GuardedPlanTrace
import Noctium.Verification.GuardedReturnTypeFrame
import Noctium.Verification.ScalarLedgerPlanValidation
import Noctium.Verification.ShippedGuardedSemantics
import Noctium.Verification.ShippedReturns

/-! Facts about the compiled plan of a successful guarded source run. Every
operation of the plan evaluates, whether or not its guard holds, and every
assertion the plan emits is true. -/

namespace Noctium.Verification.ShippedGuardedEffects

open Backend ScalarNormalization
open GenericStateCellAdmission GenericStateCheckedReadTrace GenericStateEffectValidation
open GenericStateOps (evalOp)
open GenericStatePrefixEnvironment (AgreesOnTypes eval_scoped)
open GuardedEffectEvaluation (GuardedEffectOperationChunks)
open NativeRelation (HashAgreement Hash)
open ScalarGuardedPlanAdmission (ScalarEffect)
open ShippedGuardedSemantics

private def scalarType {ty : Ty} : ScalarCellType ty → ScalarType ty
  | .native => .native
  | .bool => .bool
  | .uint maximum _ => .uint maximum

/-- Whether the scalar VM model gives an operation a meaning. -/
private def Evaluates (ctx : EvalContext) (env : EvalEnv) (operation : Impact.Op) : Prop :=
  ∃ native, evalOp ctx env operation = .ok native

private theorem native_cast (ctx : EvalContext) (env : EvalEnv)
    (modulus : ctx.modulus = Field.modulus) {ty : Ty} (kind : ScalarCellType ty)
    {expression : Expr ty} {value : ty.Denote}
    (evaluated : expression.eval ctx env = .ok value) (canonical : Canonical ty value) :
    ∃ result, (Expr.cast .native expression).eval ctx env = .ok result := by
  have bound := scalar_number_canonical (scalarType kind) value canonical
  cases kind <;> exact ⟨_, by
    simp only [Expr.eval, evaluated, Bind.bind, Except.bind]
    exact ite_eq_left (modulus ▸ bound)⟩

private theorem stored_operand (ctx : EvalContext) (env : EvalEnv)
    (modulus : ctx.modulus = Field.modulus) {ty : Ty} (kind : ScalarCellType ty)
    {expression : Expr ty} (admitted : ScalarExpression expression)
    (evaluated : ∃ value, expression.eval ctx env = .ok value) :
    ∃ value, (scalarCellWriteExpression kind expression).eval ctx env = .ok value := by
  obtain ⟨value, evaluated⟩ := evaluated
  have canonical := GenericStateEvaluationCanonical.expression_eval_canonical ctx env expression
    admitted value modulus evaluated
  cases kind with
  | native => exact ⟨value, evaluated⟩
  | bool => exact ⟨_, by
      simp only [scalarCellWriteExpression, Expr.eval, evaluated, modulus]
      rfl⟩
  | uint maximum bound =>
    exact native_cast ctx env modulus (.uint maximum bound) evaluated canonical

private theorem read_operand (ctx : EvalContext) (env : EvalEnv)
    (modulus : ctx.modulus = Field.modulus) {ty : Ty} (kind : ScalarCellType ty)
    {types : TypeEnv} (covers : Covers types env) {destination : String}
    (declared : types.lookup destination = some ty) :
    ∃ value, (scalarCellReadExpression kind destination).eval ctx env = .ok value := by
  obtain ⟨value, lookup, canonical⟩ := covers [destination] destination (by simp) ty declared
    ⟨scalarType kind⟩
  have evaluated := GenericStateReadCellEvaluation.canonical_ref_eval ctx env destination ty value
    lookup modulus canonical
  cases kind with
  | native => exact ⟨value, evaluated⟩
  | bool => exact native_cast ctx env modulus .bool evaluated canonical
  | uint maximum bound =>
    exact native_cast ctx env modulus (.uint maximum bound) evaluated canonical

private theorem evaluates_push {ctx : EvalContext} {env : EvalEnv} {expression : Expr .native}
    (storage : _root_.Bool) (evaluated : ∃ value, expression.eval ctx env = .ok value) :
    Evaluates ctx env (.push (.field expression) storage) := by
  obtain ⟨_, evaluated⟩ := evaluated
  exact ⟨_, by simp only [evalOp, GenericStateOps.evalAligned, evaluated]; rfl⟩

private theorem evaluates_popeq {ctx : EvalContext} {env : EvalEnv} {expression : Expr .native}
    (evaluated : ∃ value, expression.eval ctx env = .ok value) :
    Evaluates ctx env (.popeq (.field expression)) := by
  obtain ⟨_, evaluated⟩ := evaluated
  exact ⟨_, by simp only [evalOp, GenericStateOps.evalAligned, evaluated]; rfl⟩

private theorem evaluates_mapIndex {ctx : EvalContext} {env : EvalEnv} {expression : Expr .native}
    (slot : Nat) (evaluated : ∃ value, expression.eval ctx env = .ok value) :
    Evaluates ctx env (.mapIndex slot (.field expression)) := by
  obtain ⟨_, evaluated⟩ := evaluated
  exact ⟨_, by simp only [evalOp, GenericStateOps.evalAligned, evaluated]; rfl⟩

/-- The operations that a guarded effect appends still evaluate when its guard
is false. `covers` says that every declared name holds a canonical value. -/
private theorem skipped_chunk (state : List StateDecl) (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash) (env : EvalEnv) (types next : TypeEnv)
    (effect : Effect) (guard : Expr .bool) (before after : Impact.Plan) (chunk : List Impact.Op)
    (slotBound : ∀ slot, Impact.Op.push (.field (.native slot)) ∈ after.operations →
      slot < Field.modulus)
    (admitted : ScalarEffect state effect) (guardAdmitted : ScalarExpression guard)
    (scope : GuardedScalarReadEffect (some guard) effect)
    (validated : EffectValidation state types effect next)
    (coversTypes : Covers types env) (coversNext : Covers next env)
    (inactive : guard.eval ctx env = .ok _root_.Bool.false) (noBindings : before.pagedBindings = [])
    (supported : ∀ operation ∈ before.operations, GenericStateOps.ScalarOperation operation)
    (appended : Impact.appendEffectWithActivity state effect (some guard) before = .ok after)
    (shape : after.operations = before.operations ++ chunk) :
    ∀ operation ∈ chunk, Evaluates ctx env operation := by
  have modulus := implementation.modulus
  have operand {ty : Ty} {expression : Expr ty} (kind : ScalarCellType ty)
      (scalar : ScalarExpression expression)
      (valid : expression.validate stateEffectCaps types = .ok ())
      {binder : String} (fresh : binder ∉ Impact.expressionNames expression) :
      ∃ value, (scalarCellWriteExpression kind (.letE binder guard
        (GuardedExpression.totalize (.ref binder) expression))).eval ctx env = .ok value :=
    stored_operand ctx env modulus kind
      (.letE binder guard _ .bool guardAdmitted
        (GuardedScalarExpressionAdmission.totalize_scalarExpression (.ref binder)
          (.ref binder .bool) expression scalar))
      (eval_skipped_operand scalar ctx hash implementation coversTypes valid inactive fresh)
  cases validated with
  | @readCell name destination ty declared fresh =>
    cases admitted with
    | «cell» _ source _ => cases source with
      | readCell _ _ _ kind declaration =>
        obtain ⟨raw, accepted, same⟩ :=
          ScalarGuardedCellOperationAdmission.appendEffectWithActivity_readCell_raw state name
            destination ty guard before after appended
        obtain ⟨slot, rawShape, _⟩ := append_read_cell_scalar_supported state before raw name
          destination ty kind declaration accepted supported
        rw [same, rawShape] at shape
        rw [← List.append_cancel_left shape]
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, evaluates_popeq (read_operand ctx env modulus kind coversNext
          (by simp [List.lookup_append, fresh]))⟩
  | @readMap name destination keyTy valueTy key declared keyValid fresh =>
    cases admitted with
    | «cell» _ source _ => cases source
    | readMap _ _ _ _ _ keyCell valueCell keyScalar =>
      obtain ⟨binder, unused, raw, accepted, same⟩ :=
        Impact.appendEffectWithActivity_readMap_key state name destination keyTy valueTy key guard
          before after (by cases keyCell <;> simp) appended
      obtain ⟨slot, rawShape, _⟩ := GenericStateMapOperations.append_read_map_scalar_supported
        state before raw name destination keyTy valueTy _ keyCell valueCell accepted supported
      rw [same, rawShape] at shape
      rw [← List.append_cancel_left shape]
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨⟨_, rfl⟩, evaluates_mapIndex slot (operand keyCell keyScalar keyValid unused),
        evaluates_popeq (read_operand ctx env modulus valueCell coversNext
          (by simp [List.lookup_append, fresh]))⟩
  | @«require» required valid =>
    rw [Impact.appendEffectWithActivity_require] at appended
    cases appended
    have empty : chunk = [] := by simpa using shape
    simp [empty]
  | @writeCell name ty value declared valueValid =>
    cases admitted with
    | «cell» _ source scalar => cases source with
      | writeCell _ _ _ kind declaration =>
        obtain ⟨binder, unused, raw, accepted, same⟩ :=
          Impact.appendEffectWithActivity_writeCell_value state name ty value guard before after
            appended
        obtain ⟨slot, rawShape, _⟩ := append_write_cell_scalar_supported state before raw name ty
          _ kind declaration accepted supported
        have bound := slotBound slot (by rw [same, rawShape]; simp)
        rw [same, rawShape] at shape
        rw [← List.append_cancel_left shape]
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        exact ⟨evaluates_push _ ⟨slot, by
            simp only [Expr.eval, modulus]; exact ite_eq_left bound⟩,
          evaluates_push _ (operand kind scalar valueValid unused), ⟨_, rfl⟩⟩
  | @writeMap name keyTy valueTy key value declared keyValid valueValid =>
    cases admitted with
    | «cell» _ source _ => cases source
    | writeMap _ _ _ _ _ keyCell valueCell keyScalar valueScalar =>
      obtain ⟨keyBinder, keyUnused, valueBinder, valueUnused, raw, accepted, same⟩ :=
        Impact.appendEffectWithActivity_writeMap_key_value state name keyTy valueTy key value guard
          before after (by cases keyCell <;> simp) appended
      obtain ⟨slot, rawShape, _⟩ := GenericStateMapOperations.append_write_map_scalar_supported
        state before raw name keyTy valueTy _ _ keyCell valueCell (by simp [noBindings]) accepted
        supported
      rw [same, rawShape] at shape
      rw [← List.append_cancel_left shape]
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨⟨_, rfl⟩, evaluates_push _ (operand keyCell keyScalar keyValid keyUnused),
        evaluates_push _ (operand valueCell valueScalar valueValid valueUnused), ⟨_, rfl⟩⟩
  | requireAbsent => cases scope

private theorem mapM_member {α β : Type} {evaluate : α → Except String β}
    {items : List α} {results : List β} (accepted : items.mapM evaluate = .ok results) :
    ∀ item ∈ items, ∃ result, evaluate item = .ok result := by
  induction items generalizing results with
  | nil => simp
  | cons first rest ih =>
    rw [List.mapM_cons] at accepted
    cases head : evaluate first with
    | error message => simp [head, Bind.bind, Except.bind] at accepted
    | ok value =>
      cases tail : rest.mapM evaluate with
      | error message => simp [head, tail, Bind.bind, Except.bind] at accepted
      | ok later => simpa [head] using ih tail

private theorem lookup_next {state : List StateDecl} {types next : TypeEnv} {effect : Effect}
    (validated : EffectValidation state types effect next) {name : String} {ty : Ty}
    (found : types.lookup name = some ty) : next.lookup name = some ty := by
  cases validated <;> simp [List.lookup_append, found]

private theorem lookup_final {state : List StateDecl} {ep : Entrypoint} {types final : TypeEnv}
    {items : List (Effect × Nat)} (validated : GuardValidatedEffects state ep types items final)
    {name : String} {ty : Ty} (found : types.lookup name = some ty) :
    final.lookup name = some ty := by
  induction validated with
  | nil => exact found
  | cons head _ _ ih => exact ih (lookup_next head found)

private theorem Covers.of_lookup {small large : TypeEnv} {env : EvalEnv}
    (covers : Covers large env)
    (included : ∀ name ty, small.lookup name = some ty → large.lookup name = some ty) :
    Covers small env :=
  fun names name inside ty found => covers names name inside ty (included name ty found)

/-- Every operation in the effect chunks of a plan evaluates once the active
chunks do. -/
private theorem chunk_operations (state : List StateDecl) (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash) (env : EvalEnv) (ep : Entrypoint)
    (items : List (Effect × Nat)) (types final : TypeEnv) (before after : Impact.Plan)
    (offsets : List Nat) (chunks : List (List Impact.Op))
    (groups : List (Option _root_.Bool × List NativeState.Op))
    (compiled : GuardedEffectOperationChunks state ep.effectGuards items before after offsets
      chunks)
    (validated : GuardValidatedEffects state ep types items final)
    (covers : Covers final env)
    (admitted : ∀ item ∈ items, ScalarEffect state item.1)
    (guardScope : ∀ condition, some condition ∈ ep.effectGuards → ScalarExpression condition)
    (scope : GuardedScalarReadEffects ep.effectGuards items)
    (noBindings : before.pagedBindings = [])
    (supported : ∀ operation ∈ after.operations, GenericStateOps.ScalarOperation operation)
    (slotBound : ∀ slot, Impact.Op.push (.field (.native slot)) ∈ after.operations →
      slot < Field.modulus)
    (evaluated : (items.zip chunks).mapM (fun (item, chunk) =>
      GuardedPlanExecution.evalChunk ctx env (ep.effectGuardAt item.2) chunk) = .ok groups) :
    ∀ operation ∈ chunks.flatten, Evaluates ctx env operation := by
  induction compiled generalizing types final groups with
  | nil => simp
  | @cons item rest start middle result offsets chunk chunks step shape tail ih =>
    cases validated with
    | cons head guardValid later =>
      have included := GuardedEffectEvaluation.guarded_chunks_plan_operations tail
      rw [List.zip_cons_cons, List.mapM_cons] at evaluated
      cases first : GuardedPlanExecution.evalChunk ctx env (ep.effectGuardAt item.2) chunk with
      | error message => simp [first, Bind.bind, Except.bind] at evaluated
      | ok group =>
        cases remaining : (rest.zip chunks).mapM (fun (item, chunk) =>
            GuardedPlanExecution.evalChunk ctx env (ep.effectGuardAt item.2) chunk) with
        | error message => simp [first, remaining, Bind.bind, Except.bind] at evaluated
        | ok groups =>
          have headScope := scope item (by simp)
          have middleBindings : middle.pagedBindings = [] := by
            rw [GuardedEffectPrefix.appendEffectWithActivity_pagedBindings state item.1 _ start
              middle (guardedScalarReadEffect_prefixScope headScope)
              (by cases item.1 <;>
                simp [GuardedEffectPrefix.ReadTraceNoPagedMapWrite, noBindings]) step, noBindings]
          rw [List.flatten_cons]
          intro operation inside
          rcases List.mem_append.mp inside with here | after
          · obtain ⟨activity, operations⟩ := group
            obtain ⟨guardEval, chunkEval⟩ :=
              GuardedPlanExecution.evalChunk_success ctx env _ chunk activity operations first
            cases active : activity.getD _root_.Bool.true with
            | «true» =>
              simp only [active, ite_true] at chunkEval
              exact mapM_member chunkEval operation here
            | «false» =>
              cases selected : ep.effectGuardAt item.2 with
              | none =>
                rw [selected] at guardEval
                cases Except.ok.inj guardEval
                simp at active
              | some guard =>
                have inactive : guard.eval ctx env = .ok _root_.Bool.false := by
                  rw [selected] at guardEval
                  cases value : guard.eval ctx env with
                  | error message =>
                    simp only [Option.mapM_some, value] at guardEval
                    cases guardEval
                  | ok held =>
                    simp only [Option.mapM_some, value] at guardEval
                    cases guardEval
                    exact congrArg _ active
                have stored : ep.effectGuards[item.2]?.getD none = some guard := selected
                rw [stored] at headScope step
                have present : some guard ∈ ep.effectGuards := by
                  cases indexed : ep.effectGuards[item.2]? with
                  | none => simp [indexed] at stored
                  | some found =>
                    simp only [indexed, Option.getD_some] at stored
                    exact stored ▸ List.mem_of_getElem? indexed
                have coversNext := Covers.of_lookup covers
                  (fun _ _ found => lookup_final later found)
                exact skipped_chunk state ctx hash implementation env types _ item.1 guard start
                  middle chunk
                  (fun slot pushed => slotBound slot (by
                    rw [included]; exact List.mem_append_left _ pushed))
                  (admitted item (by simp)) (guardScope guard present) headScope head
                  (Covers.of_lookup coversNext (fun _ _ found => lookup_next head found))
                  coversNext inactive noBindings
                  (fun operation old => supported operation (by
                    rw [included, shape]
                    exact List.mem_append_left _ (List.mem_append_left _ old)))
                  step shape operation here
          · exact ih _ _ groups later covers
              (fun item present => admitted item (List.mem_cons_of_mem _ present))
              (fun item present => scope item (List.mem_cons_of_mem _ present))
              middleBindings supported slotBound remaining operation after

/-- The assertion chunk of one successful source step holds. An active
requirement holds because the source checked it. A skipped one holds because
the compiler makes it total. -/
private theorem assertion_chunk (state : List StateDecl) (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash) (env : EvalEnv) (types next : TypeEnv)
    (effect : Effect) (guard : Option (Expr .bool)) (ordinal : Nat)
    (before after : SourceEffects.Frame) (activity : Option _root_.Bool)
    (validated : EffectValidation state types effect next)
    (admitted : ScalarEffect state effect) (covers : Covers types env)
    (agrees : AgreesOnTypes types before.1 env)
    (guardValid : ∀ condition, guard = some condition →
      condition.validate stateEffectCaps types = .ok ())
    (guardEval : guard.mapM (fun condition => condition.eval ctx env) = .ok activity)
    (notFound : ∀ name keyTy key, effect = .requireAbsent name keyTy key →
      env.lookup ("_noctium_absence_" ++ toString ordinal) =
        some (Value.pack .bool _root_.Bool.false))
    (scope : GuardedScalarReadEffect guard effect)
    (stepped : GuardedSourceEffects.step ctx guard effect before = .ok after) :
    ∀ assertion ∈ GuardedPlanAssertions.guardedEffectAssertionChunk guard effect ordinal,
      assertion.eval ctx env = .ok _root_.Bool.true := by
  intro assertion inside
  cases validated with
  | readCell | readMap | writeCell | writeMap =>
    cases guard <;> exact absurd inside List.not_mem_nil
  | requireAbsent =>
    cases guard with
    | some condition => cases scope
    | none =>
      cases List.mem_singleton.mp inside
      have found := notFound _ _ _ rfl
      generalize "_noctium_absence_" ++ toString ordinal = name at found ⊢
      simp [Expr.eval, found, canonical_eq]
      rfl
  | @«require» required valid =>
    have scalar : ScalarExpression required := by
      cases admitted with
      | «cell» _ source _ => cases source
      | «require» _ admitted => exact admitted
    have holds (success : SourceEffects.step ctx (.require required) before = .ok after) :
        required.eval ctx env = .ok _root_.Bool.true := by
      rw [← eval_scoped types before.1 env agrees ctx stateEffectCaps required valid]
      exact (GenericStateConverseRequire.source_require_true ctx _ _ required after success).1
    cases guard with
    | none =>
      cases List.mem_singleton.mp inside
      exact holds (GuardedSourceEffects.step_unguarded ctx _ _ ▸ stepped)
    | some condition =>
      cases List.mem_singleton.mp inside
      cases value : condition.eval ctx env with
      | error message =>
        simp only [Option.mapM_some, value] at guardEval
        cases guardEval
      | ok active =>
        cases active with
        | «false» =>
          exact eval_skipped_requirement scalar ctx hash implementation covers valid value
        | «true» =>
          rw [GuardedRequireSemantics.totalizeActivityCondition_active_eval ctx env condition
            required scalar implementation.modulus value]
          apply holds
          have source := (eval_scoped types before.1 env agrees ctx stateEffectCaps condition
            (guardValid condition rfl)).trans value
          exact (GuardedRequireSemantics.run_guarded_require ctx before.1 before.2 condition
            required _root_.Bool.true source).symm.trans stepped

private theorem no_paged_markers (effect : Effect) (ordinal : Nat) :
    ScalarSourceReadTape.effectReadChunkWithPagedMarkers [] effect ordinal =
      effectReadChunk effect ordinal := by
  cases effect <;> simp [ScalarSourceReadTape.effectReadChunkWithPagedMarkers,
    GenericStateGuardTape.effectReadChunkWithPagedMarkers,
    GenericStateGuardTape.boundPagedMarkerReadChunk, effectReadChunk, readMetadata]

/-- What a successful source run says about the guard of one effect: it
validates in the final type environment and evaluates on the recorded reads.
When it is false, the run recorded zero for every read in `bindings`. -/
def GuardMeaning (ctx : EvalContext) (env : EvalEnv) (caps : Capabilities) (types : TypeEnv)
    (entries : List (Impact.Read × NativeRelation.Scalar)) (guard : Option (Expr .bool))
    (bindings : List ReadMetadata) : Prop :=
  ∀ condition, guard = some condition → condition.validate caps types = .ok () ∧
    ∃ active, condition.eval ctx env = .ok active ∧
      (active = _root_.Bool.false → ∀ binding ∈ bindings,
        ∃ record ∈ entries, readMetadata record.1 = binding ∧ record.2 = NativeRelation.zero)

private theorem GuardMeaning.later {ctx : EvalContext} {env : EvalEnv} {caps : Capabilities}
    {types : TypeEnv} {small large : List (Impact.Read × NativeRelation.Scalar)}
    {guard : Option (Expr .bool)} {bindings : List ReadMetadata}
    (meaning : GuardMeaning ctx env caps types small guard bindings)
    (included : ∀ record ∈ small, record ∈ large) :
    GuardMeaning ctx env caps types large guard bindings := by
  intro condition selected
  obtain ⟨valid, active, evaluated, skipped⟩ := meaning condition selected
  refine ⟨valid, active, evaluated, fun inactive binding inside => ?_⟩
  obtain ⟨record, listed, found⟩ := skipped inactive binding inside
  exact ⟨record, included record listed, found⟩

private theorem effect_guard_listed {ep : Entrypoint} {index : Nat} {condition : Expr .bool}
    (selected : ep.effectGuardAt index = some condition) : some condition ∈ ep.effectGuards := by
  unfold Entrypoint.effectGuardAt at selected
  cases found : ep.effectGuards[index]? with
  | none => simp [found] at selected
  | some guard =>
    simp only [found, Option.getD_some] at selected
    exact selected ▸ List.mem_of_getElem? found

private theorem bindings_in_chunk (effect : Effect) (ordinal : Nat) :
    ∀ binding ∈ effectTypeBindings effect, binding ∈ effectReadChunk effect ordinal := by
  cases effect <;> simp [effectTypeBindings, effectReadChunk]

/-- A skipped effect records zero for the value it would have read. -/
private theorem skipped_head_zero {ctx : EvalContext} {effect : Effect} {condition : Expr .bool}
    {before middle : SourceEffects.Frame} {ordinal : Nat}
    {head : List (Impact.Read × NativeRelation.Scalar)}
    (scope : GuardedScalarReadEffect (some condition) effect)
    (stepped : GuardedSourceEffects.step ctx (some condition) effect before = .ok middle)
    (inactive : condition.eval ctx before.1 = .ok _root_.Bool.false)
    (metadata : (head.map Prod.fst).map readMetadata = effectReadChunk effect ordinal)
    (values : ScalarSourceReadTape.SourceReadHeadValue effect middle head) :
    ∀ record ∈ head, record.2 = NativeRelation.zero := by
  have defaulted {ty : Ty} (support : ScalarType ty) {value : ty.Denote} {destination : String}
      (lookup : middle.1.lookup destination = some (Value.pack ty value))
      (found : middle = ((destination, Value.pack ty (GenericStateInputValues.sourceValue support
        NativeRelation.zero)) :: before.1, before.2)) :
      NativeRelation.scalar (GenericStateEncoding.number ty value) = NativeRelation.zero := by
    subst found
    rw [List.lookup_cons_self] at lookup
    have same := Option.some.inj lookup
    cases support <;> simp only [Value.pack] at same <;> cases same <;> rfl
  cases scope with
  | readCell _ name destination ty =>
    obtain ⟨value, lookup, canonical, _, shape⟩ := values
    have support := ScalarWitnessConstruction.scalarTypeOfCanonicalInput canonical
    have found := Except.ok.inj (stepped.symm.trans
      (GuardedScalarInput.run_inactive_scalarCell_read ctx before.1 before.2 name destination
        support condition inactive))
    rw [shape]
    simpa using defaulted support lookup found
  | readMap _ name destination keyTy valueTy key =>
    obtain ⟨value, lookup, canonical, _, shape⟩ := values
    have support := ScalarWitnessConstruction.scalarTypeOfCanonicalInput canonical
    have found := Except.ok.inj (stepped.symm.trans
      (GuardedScalarInput.run_inactive_scalarMap_read ctx before.1 before.2 name destination key
        support condition inactive))
    rw [shape]
    simpa using defaulted support lookup found
  | _ =>
    have empty : head = [] := by simpa [effectReadChunk] using metadata
    simp [empty]

/-- Every assertion that the effects of a successful source run add to the
plan is true, and every guard has the meaning the run gave it, both on the
effect and on the read that the effect declares. -/
private theorem effect_facts (state : List StateDecl) (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash) (env : EvalEnv) (ep : Entrypoint)
    (items : List (Effect × Nat)) (types final : TypeEnv) (before after : SourceEffects.Frame)
    (ordinal : Nat) (entries : List (Impact.Read × NativeRelation.Scalar))
    (slots : List NativeState.Slot) (beforePlan afterPlan : Impact.Plan)
    (offsets : List Nat) (chunks : List (List Impact.Op))
    (compiled : GuardedEffectOperationChunks state ep.effectGuards items beforePlan afterPlan
      offsets chunks)
    (validated : GuardValidatedEffects state ep types items final)
    (covers : Covers final env)
    (admitted : ∀ item ∈ items, ScalarEffect state item.1)
    (guardScope : ∀ condition, some condition ∈ ep.effectGuards → ScalarExpression condition)
    (scope : GuardedScalarReadEffects ep.effectGuards items)
    (contextBindings : ctx.pagedBindings = []) (noBindings : beforePlan.pagedBindings = [])
    (ordinalMatches : ordinal = beforePlan.reads.length)
    (recorded : ScalarSourceReadTape.sourceReadInputsWithPagedMarkers ctx ep.effectGuards []
      items ordinal before = .ok (entries, after))
    (candidates : ScalarCellEffectEvaluation.ReadCandidates env entries)
    (agrees : AgreesOnTypes types before.1 env)
    (encoded : GenericStateEncoding.encodeState state before.2 = some slots)
    (distinct : state.Pairwise (fun left right => left.name ≠ right.name))
    (stateBound : state.length < Field.modulus)
    (assertions : ∀ assertion ∈ beforePlan.guards,
      assertion.eval ctx env = .ok _root_.Bool.true) :
    (∀ assertion ∈ afterPlan.guards, assertion.eval ctx env = .ok _root_.Bool.true) ∧
    (∀ item ∈ items, GuardMeaning ctx env stateEffectCaps final entries
      (ep.effectGuardAt item.2) (effectTypeBindings item.1)) ∧
    ∃ added, afterPlan.reads = beforePlan.reads ++ added ∧ ∀ descriptor ∈ added,
      GuardMeaning ctx env stateEffectCaps final entries descriptor.guard
        [readMetadata descriptor] := by
  induction compiled generalizing types final before ordinal entries slots with
  | nil => exact ⟨assertions, by simp, [], by simp⟩
  | @cons item rest start middlePlan result offsets chunk chunks step shape tail ih =>
    cases validated with
    | cons head guardValid later =>
      obtain ⟨middle, headEntries, remainder, _, stepped, count, recordedTail, entryShape,
        headMetadata, _, headValue⟩ :=
        ScalarSourceReadTape.sourceReadInputsWithPagedMarkers_cons_inversion ctx ep.effectGuards
          [] item rest ordinal before after entries recorded
      have matched := GenericStateConverseSource.source_head_candidate_agreement item.1 middle
        headEntries env headValue fun pair inside =>
          candidates pair (entryShape ▸ List.mem_append_left _ inside)
      have headScope := scope item (by simp)
      have middleBindings : middlePlan.pagedBindings = [] := by
        rw [GuardedEffectPrefix.appendEffectWithActivity_pagedBindings state item.1 _ start
          middlePlan (guardedScalarReadEffect_prefixScope headScope)
          (by cases item.1 <;>
            simp [GuardedEffectPrefix.ReadTraceNoPagedMapWrite, noBindings]) step, noBindings]
      obtain ⟨activity, segment, nextSlots, _, evaluated, _, nextEncoded, nextAgrees⟩ :=
        GenericStateConverseEffectStep.source_effect_native ctx state types _ item.1 _ before.1
          env before.2 middle slots [] start middlePlan head guardValid
          (admitted item (by simp)) headScope stepped agrees matched step
          (noBindings.trans contextBindings.symm)
          (by rw [contextBindings]; cases item.1 <;>
            simp [GenericStateConverseEffectStep.PagedMarkerAgrees])
          encoded distinct stateBound implementation.modulus
      obtain ⟨guardEval, _⟩ :=
        GuardedPlanExecution.evalChunk_success ctx env _ _ activity segment evaluated
      have disjoint : MapWriteTargetDisjoint start.pagedBindings item.1 := by
        cases item.1 <;> simp [MapWriteTargetDisjoint,
          GuardedEffectPrefix.ReadTraceNoPagedMapWrite, noBindings]
      have readCount := congrArg List.length (appendEffectWithActivity_guarded_read_chunk state
        item.1 _ headScope start middlePlan disjoint step)
      have chunkMetadata : (headEntries.map Prod.fst).map readMetadata =
          effectReadChunk item.1 start.reads.length := by
        rw [headMetadata, no_paged_markers, ordinalMatches]
      have headMeaning : GuardMeaning ctx env stateEffectCaps final entries
          (ep.effectGuardAt item.2) (effectReadChunk item.1 start.reads.length) := by
        intro condition selected
        have selected' : ep.effectGuards[item.2]?.getD none = some condition := selected
        have here := eval_scoped _ _ _ agrees ctx _ condition (guardValid condition selected)
        rw [selected] at guardEval
        rw [selected'] at headScope stepped
        cases value : condition.eval ctx env with
        | error message =>
          simp only [Option.mapM_some, value] at guardEval
          cases guardEval
        | ok active =>
          refine ⟨ShippedReturns.validate_mono _ (guardScope condition
              (effect_guard_listed selected))
            (fun _ _ found => lookup_final later (lookup_next head found))
            (guardValid condition selected), active, rfl, fun inactive binding inside => ?_⟩
          subst inactive
          rw [← chunkMetadata, List.map_map] at inside
          obtain ⟨record, listed, same⟩ := List.mem_map.mp inside
          exact ⟨record, entryShape ▸ List.mem_append_left _ listed, same,
            skipped_head_zero headScope stepped (here.trans value) chunkMetadata headValue
              record listed⟩
      obtain ⟨added, addedReads, addedFacts⟩ :=
        GuardedReadDescriptorTrace.appendEffectWithActivity_guarded_reads_append state item.1 _
          headScope start middlePlan disjoint step
      have addedMetadata : added.map readMetadata = effectReadChunk item.1 start.reads.length := by
        have chunk := appendEffectWithActivity_guarded_read_chunk state item.1 _ headScope start
          middlePlan disjoint step
        rw [planReadMetadata, addedReads, List.map_append] at chunk
        exact List.append_cancel_left chunk
      have inRemainder : ∀ record ∈ remainder, record ∈ entries :=
        fun record inside => entryShape ▸ List.mem_append_right _ inside
      suffices middleAssertions : ∀ assertion ∈ middlePlan.guards,
          assertion.eval ctx env = .ok _root_.Bool.true by
        obtain ⟨restAssertions, restGuards, restAdded, restReads, restFacts⟩ :=
          ih _ _ middle _ remainder nextSlots later covers
            (fun item present => admitted item (List.mem_cons_of_mem _ present))
            (fun item present => scope item (List.mem_cons_of_mem _ present)) middleBindings
            (by
              have headCount := congrArg List.length headMetadata
              simp only [planReadMetadata, List.length_append, List.length_map] at readCount
              rw [no_paged_markers] at headCount
              simp only [List.length_map] at headCount
              rw [ordinalMatches] at headCount count
              omega)
            recordedTail
            (fun pair inside => candidates pair (entryShape ▸ List.mem_append_right _ inside))
            nextAgrees nextEncoded middleAssertions
        refine ⟨restAssertions, ?_, added ++ restAdded, by rw [restReads, addedReads,
          List.append_assoc], ?_⟩
        · intro candidate inside
          rcases List.mem_cons.mp inside with rfl | inside
          · intro condition selected
            obtain ⟨valid, active, evaluated, skipped⟩ := headMeaning condition selected
            exact ⟨valid, active, evaluated, fun inactive binding listed =>
              skipped inactive binding (bindings_in_chunk _ _ binding listed)⟩
          · exact (restGuards candidate inside).later inRemainder
        · intro descriptor inside
          rcases List.mem_append.mp inside with inside | inside
          · intro condition selected
            obtain ⟨valid, active, evaluated, skipped⟩ :=
              headMeaning condition ((addedFacts descriptor inside).2.symm.trans selected)
            refine ⟨valid, active, evaluated, fun inactive binding listed =>
              skipped inactive binding ?_⟩
            rw [List.mem_singleton.mp listed, ← addedMetadata]
            exact List.mem_map_of_mem inside
          · exact (restFacts descriptor inside).later inRemainder
      rw [GuardedPlanAssertions.appendEffectWithActivity_guarded_assertion_chunk state item.1 _
        headScope start middlePlan disjoint step]
      intro assertion inside
      rcases List.mem_append.mp inside with old | added
      · exact assertions assertion old
      · refine assertion_chunk state ctx hash implementation env types _ item.1 _ _ before middle
          activity head (admitted item (by simp))
          (Covers.of_lookup covers
            (fun _ _ found => lookup_final later (lookup_next head found)))
          agrees guardValid guardEval (fun name keyTy key same => ?_) headScope stepped
          assertion added
        obtain ⟨effect, index⟩ := item
        cases same
        have unguarded : ep.effectGuards[index]?.getD none = none := by
          generalize ep.effectGuards[index]?.getD none = guard at headScope
          cases headScope
          rfl
        obtain ⟨support, lookup⟩ := candidates _
          (ScalarSourceReadTape.sourceReadInputsWithPagedMarkers_cons_absence ctx ep.effectGuards
            [] name keyTy key index ordinal rest before after entries unguarded recorded)
        rw [← ordinalMatches]
        cases support
        simpa [GenericStateInputValues.sourceValue, NativeRelation.zero] using lookup

private theorem outputs_lookup (ctx : EvalContext) (values : EvalEnv) (outputs : List Output)
    (results : EvalEnv) (evaluated : outputs.mapM (evalOutput ctx values) = .ok results)
    (distinct : (outputs.map (·.name)).Nodup) :
    ∀ item ∈ outputs, ∃ value, item.value.eval ctx values = .ok value ∧
      results.lookup item.name = some (Value.pack item.ty value) := by
  induction outputs generalizing results with
  | nil => simp
  | cons first rest ih =>
    rw [List.mapM_cons] at evaluated
    cases head : first.value.eval ctx values with
    | error message => simp [evalOutput, head, Bind.bind, Except.bind] at evaluated
    | ok value =>
      cases tail : rest.mapM (evalOutput ctx values) with
      | error message =>
        simp [evalOutput, head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] at evaluated
      | ok later =>
        have shape : results = (first.name, Value.pack first.ty value) :: later := by
          simpa [evalOutput, head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure]
            using evaluated.symm
        subst results
        simp only [List.map_cons, List.nodup_cons] at distinct
        intro item inside
        rcases List.mem_cons.mp inside with rfl | inside
        · exact ⟨value, head, by simp⟩
        · obtain ⟨result, same, found⟩ := ih later tail distinct.2 item inside
          have different : (item.name == first.name) = _root_.Bool.false :=
            beq_eq_false_iff_ne.mpr fun equal =>
              distinct.1 (equal ▸ List.mem_map_of_mem (f := (·.name)) inside)
          exact ⟨result, same, by simpa only [List.lookup_cons, different] using found⟩

private theorem encoded_number {ty : Ty} (support : ScalarType ty) (value : ty.Denote) :
    GenericStateEncoding.number ty value = number support value := by
  cases support <;> rfl

/-- Every name that a validated guarded entrypoint has in scope after its
effects holds a canonical value: inputs by admission, outputs by evaluation,
and reads by the recorded tape. -/
private theorem covers_final (state : List StateDecl) (ctx : EvalContext) (ep : Entrypoint)
    (plan : Impact.Plan) (final : TypeEnv) (values outputs complete : EvalEnv)
    (inputs : NativeRelation.Assignment) (records : List (Impact.Read × NativeRelation.Scalar))
    (modulus : ctx.modulus = Field.modulus)
    (planAccepted : Impact.lower state ep = .ok plan)
    (scope : GuardedScalarReadEffects ep.effectGuards ep.effects.zipIdx)
    (circuitScope : ScalarCircuitAdmission ep.circuit)
    (admittedInputs : CanonicalInputs ep.circuit values inputs)
    (circuitValid : ep.circuit.validate Capabilities.crypto = .ok ())
    (circuit : ep.circuit.run ctx values = .ok outputs)
    (validated : GuardValidatedEffects state ep (initialEffectTypeEnv ep) ep.effects.zipIdx final)
    (metadata : (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)).map
      readMetadata = (records.map Prod.fst).map readMetadata)
    (canonical : ∀ record ∈ records, ScalarCellSourceReads.CanonicalReadRecord record)
    (agrees : AgreesOnTypes (initialEffectTypeEnv ep) (outputs ++ values) complete)
    (inputLookups : ∀ input ∈ ep.circuit.inputs,
      complete.lookup input.name = values.lookup input.name)
    (candidates : ScalarCellEffectEvaluation.ReadCandidates complete records) :
    Covers final complete := by
  intro _ name _ ty found _
  have shape : final = initialEffectTypeEnv ep ++ ep.effects.flatMap effectTypeBindings :=
    ValidatedEffects.type_environment_shape
      (by simpa only [List.zipIdx_map_fst] using validated.effects)
  have included : ∀ {items : TypeEnv}, items.lookup name = some ty → (name, ty) ∈ items := by
    intro items found
    obtain ⟨_, _, equal, _⟩ := List.lookup_eq_some_iff.mp found
    simp [equal]
  rw [shape, List.lookup_append] at found
  cases initial : (initialEffectTypeEnv ep).lookup name with
  | some declared =>
    rw [initial] at found
    cases found
    have present := included initial
    rcases List.mem_append.mp present with input | carried
    · obtain ⟨item, inside, same⟩ := List.mem_map.mp input
      cases same
      obtain ⟨value, lookup, canonical⟩ := admittedInputs.complete item inside
      exact ⟨value, (inputLookups item inside).trans lookup, canonical⟩
    · obtain ⟨item, inside, same⟩ := List.mem_map.mp carried
      cases same
      obtain ⟨value, evaluated, lookup⟩ := outputs_lookup ctx values ep.circuit.outputs outputs
        (circuit_run_steps ctx ep.circuit values outputs circuit).2
        (GenericStateAliases.validated_output_scope Capabilities.crypto ep.circuit
          circuitValid).1 item inside
      obtain ⟨_, scalar⟩ := circuitScope.outputs item inside
      exact ⟨value, (agrees item.name item.ty initial).symm.trans
          (by simp [List.lookup_append, lookup]),
        GenericStateEvaluationCanonical.expression_eval_canonical ctx values item.value scalar
          value modulus evaluated⟩
  | none =>
    rw [initial] at found
    have listed := GuardedReturnTypeFrame.effect_type_binding_mem_post_public_metadata state ep
      plan planAccepted scope (name, ty) (included found)
    rw [metadata, List.map_map] at listed
    obtain ⟨record, inside, same⟩ := List.mem_map.mp listed
    cases same
    obtain ⟨support, lookup⟩ := candidates record inside
    obtain ⟨value, canonical, recorded⟩ := canonical record inside
    refine ⟨value, lookup.trans ?_, canonical⟩
    rw [recorded, encoded_number support value,
      ScalarWitnessConstruction.round_trip_scalar_read support value canonical]

private theorem mapM_total {α β : Type} {evaluate : α → Except String β} {items : List α}
    (each : ∀ item ∈ items, ∃ result, evaluate item = .ok result) :
    ∃ results, items.mapM evaluate = .ok results := by
  induction items with
  | nil => exact ⟨[], rfl⟩
  | cons first rest ih =>
    obtain ⟨head, first⟩ := each _ List.mem_cons_self
    obtain ⟨tail, rest⟩ := ih fun item inside => each item (List.mem_cons_of_mem _ inside)
    exact ⟨head :: tail, by rw [List.mapM_cons, first, rest]; rfl⟩

/-- A cell slot that a compiled plan pushes as a literal is a field element. -/
private theorem slot_bound (state : List StateDecl) (ep : Entrypoint) (plan : Impact.Plan)
    (planAccepted : Impact.lower state ep = .ok plan) (slot : Nat)
    (pushed : Impact.Op.push (.field (.native slot)) ∈ plan.operations) :
    slot < Field.modulus := by
  have literal : (Expr.native slot : Impact.Scalar) ∈
      (Impact.Op.push (.field (.native slot))).fields := by
    simp [Impact.Op.fields, Impact.Aligned.fields]
  rw [← ScalarWitnessConstruction.Op.fieldGroups_flatten_eq_fields] at literal
  obtain ⟨group, listed, inside⟩ := List.mem_flatten.mp literal
  have checked := ScalarWitnessConstruction.lower_operation_group_members_validated state ep plan
    planAccepted _ pushed group listed _ inside
  simp only [Expr.validate] at checked
  change (if slot < Field.modulus then Except.ok () else
    Except.error "noncanonical native constant") = (Except.ok () : Except String Unit) at checked
  by_cases fits : slot < Field.modulus
  · exact fits
  · simp [fits] at checked

/-- The compiled plan of a successful source run is total on the recorded read
values: every assertion it emits is true, and every operation evaluates,
including the operations of effects that the run skipped. -/
theorem guarded_plan_total (state : List StateDecl) (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash) (ep : Entrypoint) (plan : Impact.Plan)
    (values outputs readValues : EvalEnv) (inputs : NativeRelation.Assignment)
    (records : List (Impact.Read × NativeRelation.Scalar))
    (initial : LedgerState) (after : SourceEffects.Frame) (slots : List NativeState.Slot)
    (operations : List NativeState.Op) (final : NativeState.Machine)
    (planAccepted : Impact.lower state ep = .ok plan)
    (effects : ∀ effect ∈ ep.effects, ScalarEffect state effect)
    (guardScope : ∀ condition, some condition ∈ ep.effectGuards → ScalarExpression condition)
    (circuitScope : ScalarCircuitAdmission ep.circuit)
    (contextBindings : ctx.pagedBindings = [])
    (admittedInputs : CanonicalInputs ep.circuit values inputs)
    (admittedState : GenericStateEncoding.AdmittedState state initial slots)
    (circuit : ep.circuit.run ctx values = .ok outputs)
    (recorded : ScalarSourceReadTape.sourceReadInputsWithPagedMarkers ctx ep.effectGuards []
      ep.effects.zipIdx (Impact.publicInputReadCount ep.circuit.inputs)
      (outputs ++ values, initial) = .ok (records, after))
    (metadata : (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs)).map
      readMetadata = (records.map Prod.fst).map readMetadata)
    (decoded : GenericStateInputValues.decodeReads
      (plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs))
      (ScalarCellWitnessReadSeed.seedReadValues inputs records) = .ok readValues)
    (evaluated : GuardedPlanExecution.evalPlan ctx ((outputs ++ values) ++ readValues) plan =
      .ok operations)
    (checked : NativeState.run operations ⟨[.vector slots], []⟩ = some final) :
    (∀ guard ∈ plan.guards,
      guard.eval ctx ((outputs ++ values) ++ readValues) = .ok _root_.Bool.true) ∧
    (∃ total, GenericStateOps.evalPlan ctx ((outputs ++ values) ++ readValues) plan =
      .ok total) ∧
    (∀ item ∈ ep.effects.zipIdx, GuardMeaning ctx ((outputs ++ values) ++ readValues)
      Capabilities.crypto (plan.typeEnvironment ep) records (ep.effectGuardAt item.2)
      (effectTypeBindings item.1)) ∧
    ∀ descriptor ∈ plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs),
      GuardMeaning ctx ((outputs ++ values) ++ readValues) Capabilities.crypto
        (plan.typeEnvironment ep) records descriptor.guard [readMetadata descriptor] := by
  let env := (outputs ++ values) ++ readValues
  have noBindings := GenericStateAcceptedSoundness.lower_no_paged_bindings state ep plan
    planAccepted
  have scope := ScalarGuardedActivityAdmission.lower_guarded_scalar_read_scope state ep plan
    planAccepted effects
  have compatible := ScalarCellPublicFields.canonical_inputs_scalar_compatible ep.circuit values
    inputs admittedInputs
  have disjoint : MapWriteItemsDisjoint ep.pagedBindings ep.effects.zipIdx := by
    rw [noBindings]
    intro effect _
    cases effect <;> simp [MapWriteTargetDisjoint, GuardedEffectPrefix.ReadTraceNoPagedMapWrite]
  have canonical := (ScalarSourceReadTape.sourceReadInputsWithPagedMarkers_sound ctx
    ep.effectGuards [] ep.effects.zipIdx _ _ after records recorded).2.2
  have circuitValid := lower_circuit_validated_source state ep plan planAccepted
  rw [GenericStateCaps.circuit_validate_source_crypto] at circuitValid
  obtain ⟨planNames, fresh⟩ := GenericStateNativeReadNames.lower_native_read_names state ep plan
    planAccepted compatible effects
  obtain ⟨agrees, inputLookups, candidates⟩ := ScalarCellEffectEvaluation.call_candidate_scope
    ctx ep values outputs readValues inputs _ records admittedInputs circuitValid circuit metadata
    canonical (by rw [List.map_drop]; exact planNames.sublist (List.drop_sublist _ _))
    (by simpa only [initialEffectTypeEnv, List.map_append, List.map_map, Function.comp_def]
      using fresh) decoded
  obtain ⟨final, validated, _⟩ := lower_validated_guarded_effects_and_returns state ep plan
    planAccepted (ScalarGuardedActivityAdmission.scalar_state_effects_of_admitted state ep.effects
      effects)
  have covers := covers_final state ctx ep plan final values outputs env inputs records
    implementation.modulus planAccepted scope circuitScope admittedInputs circuitValid circuit
    validated metadata canonical agrees inputLookups candidates
  have admittedItems : ∀ item ∈ ep.effects.zipIdx, ScalarEffect state item.1 := by
    intro item present
    apply effects
    rw [← List.zipIdx_map_fst 0 ep.effects]
    exact List.mem_map_of_mem present
  obtain ⟨_, inputPlan, chunks, _, inputAccepted, compiled, _⟩ :=
    GuardedPlanActivity.lower_field_guards state ep plan planAccepted scope
  have inputBindings : inputPlan.pagedBindings = [] :=
    (Impact.publicInputPlan_pagedBindings ep.circuit.inputs _ inputPlan inputAccepted).trans
      noBindings
  obtain ⟨assertions, effectMeanings, added, addedReads, readMeanings⟩ :=
    effect_facts state ctx hash implementation env ep ep.effects.zipIdx _
    final _ after _ records slots inputPlan plan _ chunks compiled validated covers admittedItems
    guardScope scope contextBindings inputBindings
    (GenericStateAdmissionPrefix.publicInputPlan_readCount_from ep.circuit.inputs _ inputPlan rfl
      inputAccepted).symm recorded candidates agrees admittedState.encoded
    admittedState.distinctDeclarations admittedState.slotBound
    (by simp [Impact.publicInputPlan_guards ep.circuit.inputs _ inputPlan inputAccepted])
  have inPlan {guard : Option (Expr .bool)} {bindings : List ReadMetadata}
      (listed : ∀ condition, guard = some condition → some condition ∈ ep.effectGuards)
      (meaning : GuardMeaning ctx env stateEffectCaps final records guard bindings) :
      GuardMeaning ctx env Capabilities.crypto (plan.typeEnvironment ep) records guard
        bindings := by
    intro condition selected
    obtain ⟨valid, evaluated⟩ := meaning condition selected
    refine ⟨ShippedReturns.validate_mono _ (guardScope condition (listed condition selected))
      (GuardedReturnTypeFrame.final_types_in_plan state ep plan final planAccepted effects scope
        validated) ?_, evaluated⟩
    rw [← GenericStateCaps.expr_validate_source_crypto]
    exact valid
  refine ⟨assertions, mapM_total ?_, fun item inside => inPlan
    (fun _ selected => effect_guard_listed selected) (effectMeanings item inside), ?_⟩
  rotate_left
  · intro descriptor inside
    refine inPlan (GuardedReadDescriptorTrace.lower_post_public_read_guard_mem state ep plan
      planAccepted scope (fun candidate accepted => ?_) descriptor inside)
      (readMeanings descriptor ?_)
    · rw [(Impact.publicInputPlan_pagedBindings ep.circuit.inputs _ candidate accepted).trans
        noBindings]
      intro effect _
      cases effect <;> simp [MapWriteTargetDisjoint, GuardedEffectPrefix.ReadTraceNoPagedMapWrite]
    · rwa [addedReads, ← GenericStateAdmissionPrefix.publicInputPlan_readCount_from
        ep.circuit.inputs _ inputPlan rfl inputAccepted, List.drop_left] at inside
  obtain ⟨_, inputPlan', chunks', publicNative, groups, _, _, inputAccepted', _, compiled',
    publicEvaluated, effectsEvaluated, _⟩ :=
    GuardedPlanTrace.lower_checked_effect_chunks state ep plan ctx env operations slots _
      planAccepted scope disjoint compatible evaluated assertions checked
  cases Except.ok.inj (inputAccepted'.symm.trans inputAccepted)
  have total := chunk_operations state ctx hash implementation env ep ep.effects.zipIdx _ final
    inputPlan plan _ chunks' groups compiled' validated covers admittedItems guardScope scope
    inputBindings
    (fun operation inside => (ScalarGuardedPlanAdmission.lower_admitted_ops state ep plan
      planAccepted compatible effects guardScope operation inside).1)
    (slot_bound state ep plan planAccepted) effectsEvaluated
  intro operation inside
  rw [GuardedEffectEvaluation.guarded_chunks_plan_operations compiled'] at inside
  rcases List.mem_append.mp inside with public_ | effect
  · exact mapM_member publicEvaluated operation public_
  · exact total operation effect

end Noctium.Verification.ShippedGuardedEffects
