import Noctium.Verification.GenericStateOps
import Noctium.Verification.GenericStateVM

namespace Noctium.Verification.GenericStateAdmissionPrefix
open Backend

private theorem bind_ok {α β : Type} {first : Except ε α} {next : α → Except ε β}
    {result : β} : (first >>= next) = .ok result ↔
    ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private def ledgerAdmissionCaps : Capabilities :=
  {poseidon2 := true, persistentHash32 := true, persistentHashVector32 := true,
    persistentHashNative := true, bytes32Conversions := true, sha512 := true,
    keccak256 := true, typedBoolean := true, hashToCurve := true,
    foreignValues := true, foreignArithmetic := true,
    foreignByteConversions := true, jubjub := true,
    stateCells := true, stateMaps := true}

private theorem validate_prechecks_no_paged_bindings (state : List StateDecl)
    (entry : Entrypoint)
    (accepted : Entrypoint.validateEffectPrechecks ledgerAdmissionCaps state entry = .ok ()) :
    entry.pagedBindings = [] := by
  unfold Entrypoint.validateEffectPrechecks at accepted
  simp only [bind_ok] at accepted
  rcases accepted with ⟨_, _, accepted⟩
  rcases accepted with ⟨_, _, accepted⟩
  rcases accepted with ⟨_, _, accepted⟩
  cases views : (decide (entry.callInputViews.length ≤ 256) &&
      uniqueNames (entry.callInputViews.map (·.name))) with
  | false => simp [views, Bind.bind, Except.bind] at accepted
  | true =>
    simp only [views, ite_true] at accepted
    simp only [bind_ok] at accepted
    rcases accepted with ⟨_, _, accepted⟩
    cases metadata : (entry.effectGuards.isEmpty ||
        entry.effectGuards.length == entry.effects.length) with
    | false => simp [metadata, Bind.bind, Except.bind] at accepted
    | true =>
      simp only [metadata, ite_true] at accepted
      cases bindings : entry.pagedBindings with
      | nil => rfl
      | cons binding rest =>
        have impossible : False := by
          simp [bindings, ledgerAdmissionCaps, Bind.bind, Except.bind] at accepted
        exact False.elim impossible

private theorem validate_prechecks_no_paged_bindings_v2 (state : List StateDecl)
    (entry : Entrypoint)
    (accepted : Entrypoint.validateEffectPrechecks ledgerAdmissionCaps state entry = .ok ()) :
    entry.pagedBindingsV2 = [] := by
  have noV1 := validate_prechecks_no_paged_bindings state entry accepted
  unfold Entrypoint.validateEffectPrechecks at accepted
  simp only [bind_ok] at accepted
  rcases accepted with ⟨_, _, accepted⟩
  rcases accepted with ⟨_, _, accepted⟩
  rcases accepted with ⟨_, _, accepted⟩
  cases views : (decide (entry.callInputViews.length ≤ 256) &&
      uniqueNames (entry.callInputViews.map (·.name))) with
  | false => simp [views, Bind.bind, Except.bind] at accepted
  | true =>
    simp only [views, ite_true] at accepted
    simp only [bind_ok] at accepted
    rcases accepted with ⟨_, _, accepted⟩
    cases metadata : (entry.effectGuards.isEmpty ||
        entry.effectGuards.length == entry.effects.length) with
    | false => simp [metadata, Bind.bind, Except.bind] at accepted
    | true =>
      simp only [metadata, ite_true] at accepted
      cases bindings : entry.pagedBindingsV2 with
      | nil => rfl
      | cons binding rest =>
        have impossible : False := by
          simp [noV1, bindings, ledgerAdmissionCaps, uniqueNames,
            Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
            Pure.pure, Except.pure] at accepted
        exact False.elim impossible

private theorem lower_no_paged_bindings_v2 (state : List StateDecl)
    (entry : Entrypoint) (plan : Impact.Plan)
    (accepted : Impact.lower state entry = .ok plan) : entry.pagedBindingsV2 = [] := by
  unfold Impact.lower at accepted
  cases detailed : Impact.lowerWithEffectBoundaries state entry with
  | error message => simp [detailed, Except.map] at accepted
  | ok output =>
    cases output with
    | mk candidate boundaries =>
      simp only [detailed, Except.map] at accepted
      have candidateEq : candidate = plan := Except.ok.inj accepted
      subst plan
      unfold Impact.lowerWithEffectBoundaries at detailed
      simp only [bind_ok] at detailed
      rcases detailed with ⟨_, validated, _, _, _⟩
      unfold Entrypoint.validate at validated
      rcases bind_ok.mp validated with ⟨_, prefixAccepted, _⟩
      unfold Entrypoint.validateEffectPrefix at prefixAccepted
      rcases bind_ok.mp prefixAccepted with ⟨_, prechecksAccepted, _⟩
      exact validate_prechecks_no_paged_bindings_v2 state entry prechecksAccepted

private def publicInputScalarValues (inputs : List Input) : List Impact.Aligned :=
  inputs.flatMap fun input =>
    match input.visibility, input.ty with
    | .public, .native =>
      [.field (.ref input.name : Expr .native)]
    | .public, .bool =>
      [.field (.cast .native (.ref input.name : Expr .bool))]
    | .public, .uint maximum =>
      [.field (.cast .native (.ref input.name : Expr (.uint maximum)))]
    | _, _ => []

private theorem publicInputScalarOperations_pairs (inputs : List Input) :
    inputs.flatMap Impact.publicInputScalarOperations =
      (publicInputScalarValues inputs).flatMap (fun value =>
        [Impact.Op.push value, .popeq value]) := by
  induction inputs with
  | nil => rfl
  | cons input rest ih =>
    cases input with
    | mk name ty visibility span =>
      cases visibility <;> cases ty <;>
        simp [publicInputScalarValues, Impact.publicInputScalarOperations,
          List.flatMap_cons, ih]

/-- A successful scalar-compatible public-input fold emits ordered pairs over
an initial plan with no operations. -/
theorem publicInputPlan_pairs_from (inputs : List Input) (initial plan : Impact.Plan)
    (initialOperations : initial.operations = [])
    (accepted : Impact.publicInputPlan inputs initial = .ok plan)
    (compatible : ∀ input ∈ inputs, Impact.publicInputScalarCompatible input) :
    ∃ values : List Impact.Aligned,
      plan.operations = values.flatMap (fun value =>
        [Impact.Op.push value, .popeq value]) := by
  have scalarShape := Impact.publicInputPlan_scalar_operations inputs initial plan
    accepted compatible
  rw [publicInputScalarOperations_pairs] at scalarShape
  exact ⟨publicInputScalarValues inputs, by simpa [initialOperations] using scalarShape⟩

/-- A successful, scalar-compatible public-input fold emits ordered
push/popeq pairs, with the exact accepted plan as its source. -/
theorem publicInputPlan_pairs (inputs : List Input) (plan : Impact.Plan)
    (accepted : Impact.publicInputPlan inputs {} = .ok plan)
    (compatible : ∀ input ∈ inputs, Impact.publicInputScalarCompatible input) :
    ∃ values : List Impact.Aligned,
      plan.operations = values.flatMap (fun value =>
        [Impact.Op.push value, .popeq value]) := by
  exact publicInputPlan_pairs_from inputs {} plan rfl accepted compatible

private theorem publicInputReadCount_length (inputs : List Input) :
    Impact.publicInputReadCount inputs = (inputs.flatMap Impact.publicInputReads).length := by
  have step (count : Nat) (input : Input) :
      (if input.visibility != .«public» then count else
        count + match input.ty with
          | .bytes 0 => 0
          | .bytes _ => 1
          | .jubjubPoint => 2
          | .foreign kind => kind.encodedFieldCount
          | _ => 1) = count + (Impact.publicInputReads input).length := by
    cases input with
    | mk name ty visibility span =>
      cases visibility <;> cases ty <;> try rfl
      case public.bytes length => cases length <;> rfl
      case public.foreign kind =>
        change count + kind.encodedFieldCount = count + (List.map _
          (List.range kind.encodedFieldCount)).length
        simp
  have fold (count : Nat) :
      inputs.foldl (fun total input => total + (Impact.publicInputReads input).length)
        count = count + (inputs.flatMap Impact.publicInputReads).length := by
    induction inputs generalizing count with
    | nil => simp
    | cons input rest ih => simp [List.flatMap_cons, ih, Nat.add_assoc]
  unfold Impact.publicInputReadCount
  calc
    _ = inputs.foldl (fun total input => total + (Impact.publicInputReads input).length) 0 := by
      congr 1
      exact funext fun count => funext fun input => step count input
    _ = _ := by simpa only [Nat.zero_add] using fold 0

/-- The decoder's public-input cutoff is the actual number of reads emitted
by the successful prefix, including projected inputs and zero-width bytes. -/
theorem publicInputPlan_readCount (inputs : List Input) (plan : Impact.Plan)
    (accepted : Impact.publicInputPlan inputs {} = .ok plan) :
    plan.reads.length = Impact.publicInputReadCount inputs := by
  rw [Impact.publicInputPlan_reads_order inputs {} plan accepted, publicInputReadCount_length]
  rfl

/-- The successful public-input fold has the exact read count when its
initial plan contributes no reads. -/
theorem publicInputPlan_readCount_from (inputs : List Input)
    (initial plan : Impact.Plan) (initialReads : initial.reads = [])
    (accepted : Impact.publicInputPlan inputs initial = .ok plan) :
    plan.reads.length = Impact.publicInputReadCount inputs := by
  rw [Impact.publicInputPlan_reads_order inputs initial plan accepted,
    initialReads, publicInputReadCount_length]
  rfl

/-- Successful production lowering retains the exact public-input fold as
the plan prefix before guarded source effects are appended. -/
theorem lower_input_prefix (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (lowered : Impact.lower state entry = .ok plan) :
    ∃ boundaries inputPlan,
      Impact.lowerWithEffectBoundaries state entry = .ok (plan, boundaries) ∧
      Impact.publicInputPlan entry.circuit.inputs
        {pagedBindings := entry.pagedBindings} = .ok inputPlan ∧
      Impact.appendEffectsGuardedWithBoundaries state entry.effects
        entry.effectGuards inputPlan = .ok (plan, boundaries) := by
  unfold Impact.lower at lowered
  cases result : Impact.lowerWithEffectBoundaries state entry with
  | error message =>
    rw [result] at lowered
    cases lowered
  | ok output =>
    cases output with
    | mk candidate boundaries =>
      rw [result] at lowered
      simp only [Functor.map, Except.map] at lowered
      have candidateEq : candidate = plan := Except.ok.inj lowered
      subst plan
      have lowerCandidate : Impact.lower state entry = .ok candidate := by
        unfold Impact.lower
        rw [result]
        rfl
      have prefixResult := Impact.lowerWithEffectBoundaries_inputPrefix state entry
        candidate boundaries result
      obtain ⟨inputPlan, inputAccepted, effectsAccepted⟩ := prefixResult
      have noV2 := lower_no_paged_bindings_v2 state entry candidate
        lowerCandidate
      have inputAcceptedV1 : Impact.publicInputPlan entry.circuit.inputs
          {pagedBindings := entry.pagedBindings} = .ok inputPlan := by
        simpa [noV2] using inputAccepted
      exact ⟨boundaries, inputPlan, rfl, inputAcceptedV1, effectsAccepted⟩

/-- The checked ledger lowerer yields the actual guarded effect trace after
the accepted public-input prefix. Intermediate plans reflect the source guard. -/
theorem lower_guarded_effect_trace (state : List StateDecl) (entry : Entrypoint)
    (plan : Impact.Plan) (lowered : Impact.lower state entry = .ok plan) :
    ∃ boundaries inputPlan,
      Impact.lowerWithEffectBoundaries state entry = .ok (plan, boundaries) ∧
      Impact.publicInputPlan entry.circuit.inputs
        {pagedBindings := entry.pagedBindings} = .ok inputPlan ∧
      Impact.GuardedEffectTrace state entry.effectGuards entry.effects.zipIdx
        inputPlan plan boundaries := by
  obtain ⟨boundaries, inputPlan, accepted, inputAccepted, effects⟩ :=
    lower_input_prefix state entry plan lowered
  exact ⟨boundaries, inputPlan, accepted, inputAccepted,
    Impact.appendEffectsGuardedWithBoundaries_trace state entry.effects
      entry.effectGuards inputPlan plan boundaries effects⟩

private theorem eval_public_pair (ctx : EvalContext) (env : EvalEnv)
    (value : Impact.Aligned) (ops : List NativeState.Op)
    (accepted : [Impact.Op.push value, .popeq value].mapM
      (GenericStateOps.evalOp ctx env) = .ok ops) :
    ∃ cell, ops = [.push cell false, .popeq cell] := by
  cases evaluated : GenericStateOps.evalAligned ctx env value with
  | error message =>
    simp [List.mapM_cons, GenericStateOps.evalOp, evaluated,
      Except.bind, Except.map, Functor.map] at accepted
    change (Except.error message : Except String (List NativeState.Op)) =
      .ok ops at accepted
    cases accepted
  | ok cell =>
    simp [List.mapM_cons, GenericStateOps.evalOp, evaluated,
      Except.bind, Except.map, Functor.map] at accepted
    change (Except.ok [.push cell false, .popeq cell] :
      Except String (List NativeState.Op)) = .ok ops at accepted
    exact ⟨cell, (Except.ok.inj accepted).symm⟩

private theorem eval_public_pairs (ctx : EvalContext) (env : EvalEnv)
    (values : List Impact.Aligned) (ops : List NativeState.Op)
    (evaluated : (values.flatMap (fun value =>
      [Impact.Op.push value, .popeq value])).mapM
      (GenericStateOps.evalOp ctx env) = .ok ops) :
    ∃ cells : List NativeState.Cell,
      ops = cells.flatMap (fun cell =>
        [NativeState.Op.push cell false, .popeq cell]) := by
  induction values generalizing ops with
  | nil =>
    simp at evaluated
    cases evaluated
    exact ⟨[], rfl⟩
  | cons value rest ih =>
    simp only [List.flatMap_cons, List.mapM_append, bind_ok] at evaluated
    rcases evaluated with ⟨first, pairAccepted, remaining, restAccepted, result⟩
    obtain ⟨cell, pairShape⟩ := eval_public_pair ctx env value first pairAccepted
    obtain ⟨cells, restShape⟩ := ih remaining restAccepted
    cases result
    exact ⟨cell :: cells, by simp [pairShape, restShape]⟩

/-- Execute the public prefix over an initial plan carrying metadata but no
operation prefix. -/
theorem public_prefix_run_from (inputs : List Input) (initial plan : Impact.Plan)
    (initialOperations : initial.operations = [])
    (ctx : EvalContext) (env : EvalEnv) (ops : List NativeState.Op)
    (stack : List NativeState.Node) (reads : List NativeState.Cell)
    (accepted : Impact.publicInputPlan inputs initial = .ok plan)
    (compatible : ∀ input ∈ inputs, Impact.publicInputScalarCompatible input)
    (evaluated : plan.operations.mapM
      (GenericStateOps.evalOp ctx env) = .ok ops) :
    ∃ cells : List NativeState.Cell,
      ops = cells.flatMap (fun cell =>
        [NativeState.Op.push cell false, .popeq cell]) ∧
      NativeState.run ops ⟨stack, reads⟩ =
        some ⟨stack, reads ++ cells⟩ := by
  obtain ⟨aligned, shape⟩ := publicInputPlan_pairs_from inputs initial plan
    initialOperations accepted compatible
  rw [shape] at evaluated
  obtain ⟨cells, nativeShape⟩ := eval_public_pairs ctx env aligned ops evaluated
  refine ⟨cells, nativeShape, ?_⟩
  rw [nativeShape]
  exact GenericStateVM.run_input_pairs cells stack reads

/-- The accepted production public-input prefix records each consumed public
value in the read tape and leaves the native root and stack intact. -/
theorem public_prefix_run (inputs : List Input) (plan : Impact.Plan)
    (ctx : EvalContext) (env : EvalEnv) (ops : List NativeState.Op)
    (stack : List NativeState.Node) (reads : List NativeState.Cell)
    (accepted : Impact.publicInputPlan inputs {} = .ok plan)
    (compatible : ∀ input ∈ inputs, Impact.publicInputScalarCompatible input)
    (evaluated : plan.operations.mapM
      (GenericStateOps.evalOp ctx env) = .ok ops) :
    ∃ cells : List NativeState.Cell,
      ops = cells.flatMap (fun cell =>
        [NativeState.Op.push cell false, .popeq cell]) ∧
      NativeState.run ops ⟨stack, reads⟩ =
        some ⟨stack, reads ++ cells⟩ := by
  exact public_prefix_run_from inputs {} plan rfl ctx env ops stack reads
    accepted compatible evaluated

/-- The public prefix selected by production lowering is the accepted prefix
plan consumed by the VM. -/
theorem lower_prefix_run (state : List StateDecl) (entry : Entrypoint)
    (plan prefixPlan : Impact.Plan) (ctx : EvalContext) (env : EvalEnv)
    (ops : List NativeState.Op) (stack : List NativeState.Node)
    (reads : List NativeState.Cell)
    (lowered : Impact.lower state entry = .ok plan)
    (prefixAccepted : Impact.publicInputPlan entry.circuit.inputs
      {pagedBindings := entry.pagedBindings} =
      .ok prefixPlan)
    (compatible : ∀ input ∈ entry.circuit.inputs,
      Impact.publicInputScalarCompatible input)
    (evaluated : prefixPlan.operations.mapM
      (GenericStateOps.evalOp ctx env) = .ok ops) :
    ∃ cells : List NativeState.Cell,
      ops = cells.flatMap (fun cell =>
        [NativeState.Op.push cell false, .popeq cell]) ∧
      NativeState.run ops ⟨stack, reads⟩ =
        some ⟨stack, reads ++ cells⟩ := by
  obtain ⟨_, sourcePrefix, _, sourceAccepted, _⟩ :=
    lower_input_prefix state entry plan lowered
  have samePrefix : sourcePrefix = prefixPlan :=
    Except.ok.inj (sourceAccepted.symm.trans prefixAccepted)
  subst prefixPlan
  exact public_prefix_run_from entry.circuit.inputs
    {pagedBindings := entry.pagedBindings} sourcePrefix rfl ctx env ops stack reads
    sourceAccepted compatible evaluated

end Noctium.Verification.GenericStateAdmissionPrefix
