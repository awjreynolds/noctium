import Noctium.Witness.Semantics.HostBoundary
import Noctium.Witness.Semantics.NativeAdmission

namespace Noctium.Witness.Semantics.Internal
open Helpers

private def resultLeafCount (program : Program) (result : ResultType) :
    Except String Nat := do
  match result with
  | .unit => pure 0
  | .scalar _ => pure 1
  | .composite type => do
      let compiled ← (Types.compileType program.composites type).mapError (·.message)
      pure compiled.checked.expandedLeaves

def validateCallTape (program : Program) (context : EvalContext)
    (calls : List WitnessCallBinding) (tape : List WitnessInvocation)
    (requireComplete : Bool) : Except String Unit := do
  if tape.length > calls.length then .error "witness tape has excess invocations"
  if requireComplete && tape.length != calls.length then
    .error "successful source execution did not consume every native witness binding"
  for (event, ordinal) in tape.zipIdx do
    let some call := calls[ordinal]? | .error "witness tape has no compiler call binding"
    unless call.ordinal == ordinal && sameInvocation ordinal call.path call.site
        (← (Helpers.witnessSignature program call.name).mapError (·.message)) event.arguments event do
      .error "witness tape does not match the compiler call binding"
    let signature ← (Helpers.witnessSignature program call.name).mapError (·.message)
    unless call.name == signature.name && call.result == signature.result &&
        event.resultType == signature.result do
      .error "witness tape result signature changed"
    unless validateWitnessArguments program context signature event.arguments do
      .error "witness tape arguments do not match the declared signature"
    let expectedLeaves ← resultLeafCount program signature.result
    unless call.inputs.length == expectedLeaves do
      .error "compiler witness leaves do not match the checked result layout"
    match event.reply with
    | .value value =>
        unless runtimeMatches program context signature.result value do
          .error "witness tape contains an invalid typed result"
    | .failure _ =>
        if requireComplete then .error "successful witness tape contains a provider failure"

private def callLeaves (call : WitnessCallBinding) (value : RuntimeValue) :
    Except String (List (String × RuntimeValue)) := do
  let leaves := match value with
    | .unit => []
    | .scalar scalar => [RuntimeValue.scalar scalar]
    | .aggregate _ _ values => values.map fun leaf => RuntimeValue.scalar (.native leaf)
  unless leaves.length == call.inputs.length do
    .error "typed witness result leaves do not bijectively bind compiler inputs"
  pure (call.inputs.zip leaves)

def bindTape (program : Program) (context : EvalContext)
    (calls : List WitnessCallBinding) (tape : List WitnessInvocation) :
    Except String (List (String × RuntimeValue)) := do
  validateCallTape program context calls tape true
  let mut result := []
  for (call, event) in calls.zip tape do
    let .value value := event.reply | .error "failed provider call has no circuit result"
    let fresh ← callLeaves call value
    unless uniqueNames (result.map Prod.fst ++ fresh.map Prod.fst) do
      .error "typed witness result leaf name was reused"
    result := result ++ fresh
  pure result

private def guardEnvironment (bindings : List (String × RuntimeValue)) :
    Except String EvalEnv :=
  bindings.mapM fun (name, value) => do
    pure (name, ← runtimeScalar value)

private def inactiveResult (program : Program) (result : ResultType) :
    Except String RuntimeValue := do
  match result with
  | .unit => pure .unit
  | .scalar ty => pure (.scalar (← Noctium.defaultValue ty))
  | .composite type =>
      makeAggregateRuntime program type (List.replicate (← resultLeafCount program result) 0)

/-- Guards use external inputs and only the leaves of earlier static rows.
Inactive rows supply the compiler's defaults without consuming a provider.
A failed execution only constrains the prefix through its last recorded call. -/
def selectGuardedCalls (program : Program) (context : EvalContext)
    (original : List (String × RuntimeValue)) (calls : List WitnessCallBinding)
    (tape : List WitnessInvocation) (requireComplete : Bool) :
    Except String (List WitnessCallBinding × List (String × RuntimeValue)) := do
  unless calls.any (·.guarded) do return (calls, [])
  let mut env ← guardEnvironment original
  let mut remaining := tape
  let mut selected : List WitnessCallBinding := []
  let mut defaults := []
  for call in calls do
    if !requireComplete && remaining.isEmpty then break
    let active ← call.guard.eval context env
    let signature ← (Helpers.witnessSignature program call.name).mapError (·.message)
    unless call.result == signature.result &&
        call.inputs.length == (← resultLeafCount program call.result) do
      .error "guarded witness result layout differs from its declaration"
    let mut fresh := []
    if active then
      let event :: rest := remaining | .error "guarded witness tape is missing an active call"
      unless sameInvocation selected.length call.path call.site signature event.arguments event &&
          validateWitnessArguments program context signature event.arguments do
        .error "guarded witness tape does not match the next active call"
      selected := selected ++ [{call with ordinal := selected.length}]
      remaining := rest
      match event.reply with
      | .failure _ =>
          if requireComplete || !rest.isEmpty then
            .error "provider failure must terminate a failed witness tape"
      | .value value =>
          unless runtimeMatches program context call.result value do
            .error "guarded witness tape contains an invalid typed result"
          fresh ← callLeaves call value
    else
      let value ← inactiveResult program call.result
      unless runtimeMatches program context call.result value do
        .error "guarded witness result has no admitted inactive default"
      fresh ← callLeaves call value
      defaults := defaults ++ fresh
    env := env ++ (← guardEnvironment fresh)
  pure (selected, defaults)

def replayTapeInputs (program : Program) (context : EvalContext)
    (original : List (String × RuntimeValue)) (calls : List WitnessCallBinding)
    (tape : List WitnessInvocation) (requireComplete : Bool) :
    Except String (List (String × RuntimeValue)) := do
  let (active, defaults) ← selectGuardedCalls program context original calls tape requireComplete
  if requireComplete then
    let fresh ← bindTape program context active tape
    pure (fresh ++ defaults)
  else
    validateCallTape program context active tape false
    pure []

def sameRuntimeBindings (left right : List (String × RuntimeValue)) : Bool :=
  left.length == right.length && (left.zip right).all fun (a, b) =>
    a.1 == b.1 && a.2 == b.2

def normalizeExternalInputs (context : EvalContext) (schema : List Input)
    (supplied : List (String × RuntimeValue)) : Except String (List (String × RuntimeValue)) := do
  unless uniqueNames (supplied.map Prod.fst) do .error "duplicate original circuit input"
  unless supplied.length == schema.length do .error "original circuit input map is incomplete"
  let mut ordered := []
  for input in schema do
    let some value := supplied.lookup input.name
      | .error s!"missing original circuit input '{input.name}'"
    unless runtimeMatches {composites := {}} context (.scalar input.ty) value do
      .error s!"original circuit input '{input.name}' has an invalid value"
    ordered := ordered ++ [(input.name, value)]
  unless supplied.all (fun binding => schema.any (·.name == binding.1)) do
    .error "original circuit input map contains an unknown name"
  pure ordered

def validateCompleteInputMap (context : EvalContext) (admission : NativeAdmission)
    (original : List (String × RuntimeValue)) (fresh : List (String × RuntimeValue)) :
    Except String (List (String × RuntimeValue)) := do
  unless uniqueNames (original.map Prod.fst ++ fresh.map Prod.fst) do
    .error "original and fresh witness inputs overlap"
  let allValues := original ++ fresh
  unless allValues.length == admission.host.circuit.inputs.length do
    .error "complete native input map has the wrong number of leaves"
  let mut canonical := []
  for input in admission.host.circuit.inputs do
    let some value := allValues.lookup input.name
      | .error s!"complete native input map is missing '{input.name}'"
    unless runtimeMatches {composites := {}} context (.scalar input.ty) value do
      .error s!"complete native input '{input.name}' has an invalid canonical value"
    canonical := canonical ++ [(input.name, value)]
  unless allValues.all (fun binding => admission.host.circuit.inputs.any (·.name == binding.1)) do
    .error "complete native input map contains an unknown leaf"
  pure canonical

private theorem input_bind_ok {α β : Type} {first : Except String α}
    {next : α → Except String β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private def InputBindingRows (context : EvalContext)
    (allValues : List (String × RuntimeValue)) :
    List Input → List (String × RuntimeValue) → Prop
  | [], [] => True
  | input :: inputs, binding :: bindings =>
      binding.1 = input.name ∧
      allValues.lookup input.name = some binding.2 ∧
      runtimeMatches {composites := {}} context (.scalar input.ty) binding.2 = true ∧
      InputBindingRows context allValues inputs bindings
  | _, _ => False

private def inputBindingStep (context : EvalContext)
    (allValues : List (String × RuntimeValue)) (input : Input)
    (before : List (String × RuntimeValue)) :
    Except String (ForInStep (List (String × RuntimeValue))) := do
  let some value := allValues.lookup input.name
    | .error s!"complete native input map is missing '{input.name}'"
  unless runtimeMatches {composites := {}} context (.scalar input.ty) value do
    .error s!"complete native input '{input.name}' has an invalid canonical value"
  pure (.yield (before ++ [(input.name, value)]))

private theorem inputBindingLoop_spec (context : EvalContext)
    (allValues : List (String × RuntimeValue)) (inputs : List Input)
    (before after : List (String × RuntimeValue))
    (success : forIn inputs before (inputBindingStep context allValues) = .ok after) :
    ∃ added, after = before ++ added ∧ InputBindingRows context allValues inputs added := by
  induction inputs generalizing before with
  | nil =>
      change Except.ok before = .ok after at success
      cases success
      exact ⟨[], by simp, trivial⟩
  | cons input inputs ih =>
      rw [List.forIn_cons] at success
      cases found : allValues.lookup input.name with
      | none => simp [inputBindingStep, found, bind, Except.bind] at success
      | some value =>
          cases typed : runtimeMatches {composites := {}} context (.scalar input.ty) value with
          | false => simp [inputBindingStep, found, typed, bind, Except.bind] at success
          | true =>
              simp only [inputBindingStep, found, typed, ↓reduceIte,
                bind, Except.bind, pure, Except.pure] at success
              obtain ⟨added, exactResult, rows⟩ := ih _ success
              refine ⟨(input.name, value) :: added, ?_, rfl, found, typed, rows⟩
              simpa only [List.append_assoc, List.singleton_append] using exactResult

private theorem validateCompleteInputMap_spec (context : EvalContext)
    (admission : NativeAdmission) (original fresh canonical : List (String × RuntimeValue))
    (success : validateCompleteInputMap context admission original fresh = .ok canonical) :
    uniqueNames ((original ++ fresh).map Prod.fst) = true ∧
    (original ++ fresh).length = admission.host.circuit.inputs.length ∧
    (original ++ fresh).all (fun binding =>
      admission.host.circuit.inputs.any (·.name == binding.1)) = true ∧
    InputBindingRows context (original ++ fresh) admission.host.circuit.inputs canonical := by
  unfold validateCompleteInputMap at success
  by_cases distinct : uniqueNames (original.map Prod.fst ++ fresh.map Prod.fst) = true
  · simp only [distinct, ↓reduceIte] at success
    by_cases sameLength : ((original ++ fresh).length == admission.host.circuit.inputs.length) = true
    · simp only [sameLength, ↓reduceIte] at success
      change (do
        let values ← forIn admission.host.circuit.inputs []
          (inputBindingStep context (original ++ fresh))
        if (original ++ fresh).all (fun binding =>
            admission.host.circuit.inputs.any (·.name == binding.1)) then
          pure values
        else do
          Except.error "complete native input map contains an unknown leaf"
          pure values) = .ok canonical at success
      obtain ⟨values, loop, finish⟩ := input_bind_ok.mp success
      by_cases allowed : (original ++ fresh).all (fun binding =>
          admission.host.circuit.inputs.any (·.name == binding.1)) = true
      · simp only [allowed, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at finish
        subst values
        obtain ⟨added, exactResult, rows⟩ := inputBindingLoop_spec context
          (original ++ fresh) admission.host.circuit.inputs [] canonical loop
        simp only [List.nil_append] at exactResult
        subst added
        exact ⟨by simpa only [List.map_append] using distinct,
          by simpa only [beq_iff_eq] using sameLength, allowed, rows⟩
      · simp only [allowed, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at finish
        cases finish
    · simp only [sameLength, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at success
      cases success
  · simp only [distinct, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at success
    cases success

private theorem inputBindingRows_names (context : EvalContext)
    (allValues : List (String × RuntimeValue)) (inputs : List Input)
    (bindings : List (String × RuntimeValue))
    (rows : InputBindingRows context allValues inputs bindings) :
    bindings.map Prod.fst = inputs.map (·.name) := by
  induction inputs generalizing bindings with
  | nil => cases bindings <;> simp_all [InputBindingRows]
  | cons input inputs ih =>
      cases bindings with
      | nil => exact False.elim rows
      | cons binding bindings =>
          rcases rows with ⟨name, _, _, tail⟩
          simpa only [List.map_cons, name] using
            congrArg (List.cons input.name) (ih bindings tail)

private theorem inputBindingRows_values (context : EvalContext)
    (allValues : List (String × RuntimeValue)) (inputs : List Input)
    (bindings : List (String × RuntimeValue))
    (rows : InputBindingRows context allValues inputs bindings) :
    ∀ binding ∈ bindings, allValues.lookup binding.1 = some binding.2 := by
  induction inputs generalizing bindings with
  | nil => cases bindings <;> simp_all [InputBindingRows]
  | cons input inputs ih =>
      cases bindings with
      | nil => exact False.elim rows
      | cons binding bindings =>
          rcases rows with ⟨name, found, _, tail⟩
          intro value member
          rcases List.mem_cons.mp member with same | member
          · subst value
            simpa only [name] using found
          · exact ih bindings tail value member

end Noctium.Witness.Semantics.Internal

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal

theorem validateCompleteInputMap_preserves_bindings (context : EvalContext)
    (admission : NativeAdmission) (original fresh canonical : List (String × RuntimeValue))
    (success : validateCompleteInputMap context admission original fresh = .ok canonical) :
    uniqueNames ((original ++ fresh).map Prod.fst) = true ∧
    (original ++ fresh).length = admission.host.circuit.inputs.length ∧
    canonical.map Prod.fst = admission.host.circuit.inputs.map (·.name) ∧
    ∀ binding ∈ canonical, (original ++ fresh).lookup binding.1 = some binding.2 := by
  obtain ⟨distinct, count, _, rows⟩ := validateCompleteInputMap_spec context admission
    original fresh canonical success
  exact ⟨distinct, count,
    inputBindingRows_names context (original ++ fresh) _ _ rows,
    inputBindingRows_values context (original ++ fresh) _ _ rows⟩

end Noctium.Witness.Semantics
