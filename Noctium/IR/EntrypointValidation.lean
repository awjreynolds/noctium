import Noctium.IR.CircuitValidation
import Noctium.IR.EffectValidation
import Noctium.IR.ReturnValidation

namespace Noctium

open IR

private def validateCallArgumentStep (inputs : List Input) (span : SourceSpan)
    (name : String) (fieldCount : Nat) : Except Diagnostic (ForInStep Nat) := do
  let some input := inputs.find? (·.name == name)
    | throw {span := span, message := s!"unknown circuit call argument '{name}'"}
  unless input.visibility == .private do
    throw {span := input.span, message := s!"call argument '{name}' must be a private circuit input"}
  pure (.yield (fieldCount + input.ty.nativeCallFieldCount))

private def validateCallArguments (inputs : List Input) (names : List String)
    (span : SourceSpan) : Except Diagnostic Unit := do
  unless uniqueNames names do
    throw {span := span, message := "duplicate native call argument"}
  if names.length > 256 then
    throw {span := span, message := "too many native call arguments"}
  let fieldCount ← forIn names 0 (validateCallArgumentStep inputs span)
  if fieldCount > 256 then
    throw {span := span, message := "too many native call argument fields"}

private theorem except_bind_ok {α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private theorem validateCallArguments_loop_private (inputs : List Input)
    (span : SourceSpan) :
    ∀ (names : List String) (initial final : Nat),
      (forIn names initial (validateCallArgumentStep inputs span) = .ok final) →
      ∀ name ∈ names, ∃ input,
        inputs.find? (·.name == name) = some input ∧ input.visibility = .private := by
  intro names
  induction names with
  | nil =>
    intro initial final success name member
    simp at member
  | cons head tail ih =>
    intro initial final success name member
    simp only [List.forIn_cons] at success
    cases found : inputs.find? (·.name == head) with
    | none =>
      simp [validateCallArgumentStep, found, Bind.bind, Except.bind,
        Pure.pure, Except.pure, throw, throwThe] at success
    | some input =>
      cases privateCheck : (input.visibility == .private) with
      | false =>
        simp [validateCallArgumentStep, found, privateCheck,
          Bind.bind, Except.bind] at success
      | true =>
        simp only [validateCallArgumentStep, found, privateCheck,
          Bind.bind, Except.bind] at success
        rcases List.mem_cons.mp member with same | member
        · subst name
          refine ⟨input, found, ?_⟩
          cases visibility : input.visibility with
          | «public» =>
            have invalid : (input.visibility == .private) = false := by
              rw [visibility]
              rfl
            rw [invalid] at privateCheck
            cases privateCheck
          | «private» => rfl
        · exact ih _ _ success name member

private theorem find_input_of_nodupNames {inputs : List Input} (input : Input)
    (distinct : (inputs.map (·.name)).Nodup) (member : input ∈ inputs) :
    inputs.find? (·.name == input.name) = some input := by
  induction inputs with
  | nil => simp at member
  | cons head tail ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp member with equal | member
    · subst input
      simp
    · cases sameName : (head.name == input.name) with
      | true =>
        have nameEq : head.name = input.name := beq_iff_eq.mp sameName
        have inputNameMember : input.name ∈ tail.map (·.name) :=
          List.mem_map.mpr ⟨input, member, rfl⟩
        have headNameMember : head.name ∈ tail.map (·.name) := by
          simpa [nameEq] using inputNameMember
        exact False.elim (distinct.1 headNameMember)
      | false =>
        simp only [List.find?_cons, sameName]
        exact ih distinct.2 member

private theorem validateCallArguments_members_private (inputs : List Input)
    (names : List String) (span : SourceSpan)
    (inputNamesNodup : (inputs.map (·.name)).Nodup)
    (accepted : validateCallArguments inputs names span = .ok ()) :
    ∀ input ∈ inputs, input.name ∈ names → input.visibility = .private := by
  have loopAccepted : ∃ finalCount,
      forIn names 0 (validateCallArgumentStep inputs span) = .ok finalCount := by
    unfold validateCallArguments at accepted
    by_cases namesValid : uniqueNames names = true
    · by_cases countValid : names.length > 256
      · simp [namesValid, countValid, Bind.bind, Except.bind,
          Pure.pure, Except.pure, throw, throwThe] at accepted
      · simp [namesValid, countValid] at accepted
        rcases except_bind_ok.mp accepted with ⟨finalCount, loopAccepted, _⟩
        exact ⟨finalCount, loopAccepted⟩
    · simp [namesValid, Bind.bind, Except.bind,
        Pure.pure, Except.pure, throw, throwThe] at accepted
  obtain ⟨finalCount, loopAccepted⟩ := loopAccepted
  intro input inputMember nameMember
  obtain ⟨found, foundAccepted, foundPrivate⟩ :=
    validateCallArguments_loop_private inputs span names 0 finalCount loopAccepted
      input.name nameMember
  have lookupInput := find_input_of_nodupNames input inputNamesNodup inputMember
  rw [lookupInput] at foundAccepted
  cases foundAccepted
  exact foundPrivate

/-- Run the entrypoint checks that precede the source binding environment. -/
def Entrypoint.validateEffectPrechecks (caps : Capabilities) (decls : List StateDecl)
    (e : Entrypoint) : Except Diagnostic Unit := do
  for decl in decls do
    match decl.kind with
    | .tree schema =>
      match schema.validateCellRoot caps with
      | .error message => throw {span := decl.span, message}
      | .ok _ => pure ()
    | _ => pure ()
    let validations := match decl.kind with
      | .cell ty => [validateCellOrKeyScalar caps ty]
      | .map keyTy valueTy => [validateCellOrKeyScalar caps keyTy, validateStateScalar caps valueTy]
      | _ => []
    for validation in validations do
      match validation with
      | .error message => throw {span := decl.span, message}
      | .ok _ => pure ()
  e.circuit.validate caps
  validateCallArguments e.circuit.inputs e.callInputs e.span
  unless e.callInputViews.length ≤ 256 && uniqueNames (e.callInputViews.map (·.name)) do
    throw {span := e.span, message := "invalid logical call argument list"}
  let mut groupedInputs := []
  for view in e.callInputViews do
    let fields := view.fields.map Prod.fst
    unless !view.name.isEmpty && uniqueNames fields && !fields.any groupedInputs.contains do
      throw {span := e.span, message := "invalid aggregate call argument fields"}
    if let some first := fields.head? then
      unless ((e.callInputs.dropWhile (· != first)).take fields.length) == fields do
        throw {span := e.span, message := "aggregate call argument fields must remain adjacent in layout order"}
    unless view.fields.all (fun (name, ty) => e.circuit.inputs.any (fun input =>
        input.name == name && (input.ty == ty || input.ty == .native))) do
      throw {span := e.span, message := "aggregate call fields must match their circuit types or use Native slots"}
    groupedInputs := groupedInputs ++ fields
  unless e.effectGuards.isEmpty || e.effectGuards.length == e.effects.length do
    throw {span := e.span, message := "effect guard metadata length mismatch"}

/-- A successful entrypoint precheck proves every declared native call
argument names a private circuit input. -/
theorem Entrypoint.validateEffectPrechecks_callInputs_private (caps : Capabilities)
    (decls : List StateDecl) (e : Entrypoint)
    (inputNamesNodup : (e.circuit.inputs.map (·.name)).Nodup)
    (accepted : Entrypoint.validateEffectPrechecks caps decls e = .ok ()) :
    ∀ input ∈ e.circuit.inputs, input.name ∈ e.callInputs →
      input.visibility = .private := by
  unfold Entrypoint.validateEffectPrechecks at accepted
  simp only [except_bind_ok] at accepted
  rcases accepted with ⟨_, _, accepted⟩
  rcases accepted with ⟨_, circuitAccepted, accepted⟩
  rcases accepted with ⟨_, callArgumentsAccepted, _⟩
  exact validateCallArguments_members_private e.circuit.inputs e.callInputs e.span
    inputNamesNodup callArgumentsAccepted

/-- Validate one output binding in the source environment. -/
def Entrypoint.validateOutputStep (e : Entrypoint) (output : Output) (env : TypeEnv) :
    Except Diagnostic (ForInStep TypeEnv) := do
  if (e.circuit.inputs.find? (·.name == output.name)).isSome then
    throw {span := output.span, message := s!"output '{output.name}' shadows a circuit input"}
  pure (.yield (env ++ [(output.name, output.ty)]))

/-- A successful output binding appends its name and type exactly once. -/
theorem Entrypoint.validateOutputStep_succeeded (e : Entrypoint) (output : Output)
    (env : TypeEnv) (step : ForInStep TypeEnv)
    (success : Entrypoint.validateOutputStep e output env = .ok step) :
    step = .yield (env ++ [(output.name, output.ty)]) := by
  unfold Entrypoint.validateOutputStep at success
  split at success
  · simp [throw, throwThe, Bind.bind, Except.bind] at success
  · exact (Except.ok.inj success).symm

/-- Validate and append the output bindings used by source effects. -/
def Entrypoint.validateOutputEnvironment (e : Entrypoint) : Except Diagnostic TypeEnv := do
  -- Typing permits private operands. Mandatory disclosure analysis decides
  -- whether their value/control dependence is authorized at a public sink.
  let env := e.circuit.inputs.map fun i => (i.name, i.ty)
  forIn e.circuit.outputs env (fun output env => Entrypoint.validateOutputStep e output env)

/-- Run pre-effect checks and build the source input/output type environment. -/
def Entrypoint.validateEffectPrefix (caps : Capabilities) (decls : List StateDecl)
    (e : Entrypoint) : Except Diagnostic TypeEnv := do
  Entrypoint.validateEffectPrechecks caps decls e
  Entrypoint.validateOutputEnvironment e

/-- Run source write gating before guard and operand validation. -/
def Entrypoint.validateEffectWriteGate (decls : List StateDecl) (e : Entrypoint)
    (effect : Effect) (index : Nat) : Except Diagnostic Unit := do
  let span := e.effectSpans[index]?.getD e.span
  if let some stateName := effect.writeTarget then
    if let some state := decls.find? (·.name == stateName) then
      if state.sealed then
        throw {span, message := s!"sealed state '{stateName}' cannot be written by an entrypoint"}

/-- Validate a source effect guard and its supported effect class. -/
def Entrypoint.validateEffectGuard (caps : Capabilities) (e : Entrypoint)
    (effect : Effect) (index : Nat) (env : TypeEnv) : Except Diagnostic Unit := do
  let span := e.effectSpans[index]?.getD e.span
  if let some condition := e.effectGuardAt index then
    match condition.validate caps env with
    | .error message => throw {span, message}
    | .ok _ => pure ()
    match effect with
    | .readCell .. | .readMap .. | .readMember .. | .writeCell .. | .writeMap .. |
        .claimContractCall .. | .claimShielded .. | .shielded .. |
        .requireContractCaller .. | .checkpoint | .emitEvent .. |
        .readContractAddress .. | .readTokenBalance .. | .mintShielded .. | .mintUnshielded .. |
        .incUnshieldedInputs .. | .incUnshieldedOutputs .. | .claimUnshieldedCoinSpend .. |
        .readPath .. | .memberPath .. | .memberRecordSet .. | .readRecordMap .. |
        .readRecordMapComposite .. | .memberRecordMap .. | .writeRecordMap .. |
        .writeRecordMapComposite .. | .removeRecordMap .. |
        .mapIsEmpty .. | .mapSize .. |
        .insertPath .. | .writePath .. | .emptyMapPath .. | .setInsert .. |
        .setInsertRecord .. | .removeRecordSet .. |
        .readCompositePath .. | .writeCompositePath .. | .counterRead .. | .counterLessThan .. |
        .numberedInsert .. | .counterBound .. | .counterAdjust .. | .counterReset .. | .listLength .. | .listHead .. |
        .listPushFront .. | .listPopFront .. | .listReset .. | .removePath .. |
        .readCaller .. | .blockTimeCompare .. | .merkleTreeIsFull .. | .merkleTreeCheckRoot .. |
        .merkleTreeInsertHash .. | .merkleTreeInsertHashIndex .. | .merkleTreeReset .. |
        .merkleTreeResetHistory .. | .merkleTreeIsFullAt .. |
        .merkleTreeCheckRootAt .. | .merkleTreeInsertHashAt .. |
        .merkleTreeInsertHashIndexAt .. | .merkleTreeResetAt .. |
        .merkleTreeResetHistoryAt .. => pure ()
    | .require _ => pure ()
    | .requireAbsent .. =>
      throw {span := span, message := "native guards are supported only on ledger reads, writes, and require effects"}

/-- Preserve the source diagnostic span when typed effect validation fails. -/
def Entrypoint.validateEffectBindingsDiagnostic (caps : Capabilities)
    (decls : List StateDecl) (e : Entrypoint) (effect : Effect) (env : TypeEnv) :
    Except Diagnostic (List (String × Ty)) :=
  match Entrypoint.validateEffectBindings caps decls effect env with
  | .error message => .error {span := e.span, message}
  | .ok bindings => .ok bindings

/-- Check and append the bindings produced by one source effect in order. -/
private def validateEffectBindingEnvironment (span : SourceSpan) (incoming : TypeEnv)
    (bindings : List (String × Ty)) : Except Diagnostic TypeEnv :=
  match bindings with
  | [] => .ok incoming
  | (name, ty) :: rest =>
    if (incoming.lookup name).isSome then
      .error {span, message := s!"state read shadows '{name}'"}
    else
      validateEffectBindingEnvironment span (incoming ++ [(name, ty)]) rest

/-- Validate one ordered source effect using the production entrypoint rules. -/
def Entrypoint.validateEffectStep (caps : Capabilities) (decls : List StateDecl)
    (e : Entrypoint) (effect : Effect) (index : Nat) (incoming : TypeEnv) :
    Except Diagnostic (ForInStep TypeEnv) := do
  Entrypoint.validateEffectWriteGate decls e effect index
  Entrypoint.validateEffectGuard caps e effect index incoming
  let bindings ← Entrypoint.validateEffectBindingsDiagnostic caps decls e effect incoming
  let env ← validateEffectBindingEnvironment e.span incoming bindings
  pure (.yield env)

/-- Run the production source effect checks in their original order. -/
def Entrypoint.validateEffectLoop (caps : Capabilities) (decls : List StateDecl)
    (e : Entrypoint) (initial : TypeEnv) : Except Diagnostic TypeEnv :=
  forIn e.effects.zipIdx initial (fun item env =>
    Entrypoint.validateEffectStep caps decls e item.1 item.2 env)

/-- Validate state names, typed reads, guards and writes in execution order. -/
def Entrypoint.validate (caps : Capabilities) (decls : List StateDecl)
    (e : Entrypoint) : Except Diagnostic Unit := do
  let env ← Entrypoint.validateEffectPrefix caps decls e
  let final ← Entrypoint.validateEffectLoop caps decls e env
  Entrypoint.validateEffectSuffix caps e final

/-- A successful entrypoint validation proves every declared native call
argument names a private circuit input. -/
theorem Entrypoint.validate_callInputs_private (caps : Capabilities)
    (decls : List StateDecl) (e : Entrypoint)
    (inputNamesNodup : (e.circuit.inputs.map (·.name)).Nodup)
    (accepted : Entrypoint.validate caps decls e = .ok ()) :
    ∀ input ∈ e.circuit.inputs, input.name ∈ e.callInputs →
      input.visibility = .private := by
  unfold Entrypoint.validate at accepted
  rcases except_bind_ok.mp accepted with ⟨initial, prefixAccepted, _⟩
  unfold Entrypoint.validateEffectPrefix at prefixAccepted
  rcases except_bind_ok.mp prefixAccepted with ⟨_, prechecksAccepted, _⟩
  exact Entrypoint.validateEffectPrechecks_callInputs_private caps decls e
    inputNamesNodup prechecksAccepted

private theorem validateEffectBindingEnvironment_succeeded (e : Entrypoint)
    (incoming : TypeEnv) (bindings : List (String × Ty)) (final : TypeEnv)
    (success : validateEffectBindingEnvironment e.span incoming bindings = .ok final) :
    final = incoming ++ bindings ∧
      (∀ binding, bindings.head? = some binding → incoming.lookup binding.1 = none) := by
  induction bindings generalizing incoming final with
  | nil =>
    simp [validateEffectBindingEnvironment] at success
    cases success
    constructor
    · simp
    · intro binding head
      simp at head
  | cons binding rest ih =>
    cases binding with
    | mk name ty =>
      cases lookup : incoming.lookup name with
      | none =>
        simp [validateEffectBindingEnvironment, lookup] at success
        obtain ⟨shape, _⟩ := ih (incoming ++ [(name, ty)]) final success
        constructor
        · simpa [List.append_assoc] using shape
        · intro binding head
          simp only [List.head?_cons] at head
          cases head
          exact lookup
      | some value =>
        simp [validateEffectBindingEnvironment, lookup] at success

/-- Successful source-effect execution exposes the validated operand bindings,
their ordered type-environment extension, and the first-binding freshness check. -/
theorem Entrypoint.validateEffectStep_succeeded (caps : Capabilities)
    (decls : List StateDecl) (e : Entrypoint) (effect : Effect) (index : Nat)
    (incoming : TypeEnv) (step : ForInStep TypeEnv)
    (success : Entrypoint.validateEffectStep caps decls e effect index incoming = .ok step) :
    ∃ bindings,
      Entrypoint.validateEffectBindings caps decls effect incoming = .ok bindings ∧
      (∀ binding, bindings.head? = some binding → incoming.lookup binding.1 = none) ∧
      step = .yield (incoming ++ bindings) := by
  unfold Entrypoint.validateEffectStep at success
  rcases except_bind_ok.mp success with ⟨_, _, afterWriteGate⟩
  rcases except_bind_ok.mp afterWriteGate with ⟨_, _, afterGuard⟩
  rcases except_bind_ok.mp afterGuard with ⟨bindings, diagnosticAccepted, afterBindings⟩
  rcases except_bind_ok.mp afterBindings with ⟨final, environmentAccepted, yielded⟩
  have rawBindings :
      Entrypoint.validateEffectBindings caps decls effect incoming = .ok bindings := by
    unfold Entrypoint.validateEffectBindingsDiagnostic at diagnosticAccepted
    cases checked : Entrypoint.validateEffectBindings caps decls effect incoming with
    | error message => simp [checked] at diagnosticAccepted
    | ok actual =>
      have same : actual = bindings := by
        simpa [checked] using diagnosticAccepted
      cases same
      rfl
  obtain ⟨finalShape, firstFresh⟩ := validateEffectBindingEnvironment_succeeded e
    incoming bindings final environmentAccepted
  have stepShape : step = .yield final := (Except.ok.inj yielded).symm
  refine ⟨bindings, rawBindings, ?_, ?_⟩
  · intro binding head
    exact firstFresh binding head
  rw [finalShape] at stepShape
  exact stepShape

/-- Successful entrypoint validation exposes the exact source effect loop it
ran, with the same prefix environment and ordered effect list. -/
theorem Entrypoint.validate_effect_loop_of_success
    (caps : Capabilities) (decls : List StateDecl) (e : Entrypoint)
    (accepted : e.validate caps decls = .ok ()) :
    ∃ initial final,
      Entrypoint.validateEffectPrefix caps decls e = .ok initial ∧
      Entrypoint.validateEffectLoop caps decls e initial = .ok final := by
  unfold Entrypoint.validate at accepted
  rcases except_bind_ok.mp accepted with ⟨initial, prefixAccepted, afterPrefix⟩
  rcases except_bind_ok.mp afterPrefix with ⟨final, effectsAccepted, _⟩
  exact ⟨initial, final, prefixAccepted, effectsAccepted⟩

end Noctium
