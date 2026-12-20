import proofs.SDKScalarElaborationJoin

/-! Replay admission lowers the stage-erased typed program independently of
the frontend quotation for ScalarWitness.claim. Check the entire admitted
circuit against that quotation, apart from the generated circuit name. The
computable check covers the fixture's expression constructors, one output and
empty constraints. The kernel proof shows that the check loses no circuit
fields. The caller supplies the result of the closed compiler check. -/

namespace Noctium.SDKScalarCompilerAgreement

open Witness.Semantics SDKScalarVerification

private inductive Expression where
  | ref (name : String)
  | uint (maximum value : Nat)
  | letE (source : Ty) (name : String) (value body : Expression)
  | assertE (check body : Expression)
  | eq (operand : Ty) (left right : Expression)
  deriving DecidableEq

private def project {ty : Ty} : Expr ty → Option Expression
  | .ref name => some (.ref name)
  | .uint maximum value => some (.uint maximum value)
  | .letE (source := source) name value body => do
    return .letE source name (← project value) (← project body)
  | .assertE check body => do return .assertE (← project check) (← project body)
  | .eq (ty := operand) left right => do return .eq operand (← project left) (← project right)
  | _ => none

private def restore (ty : Ty) : Expression → Option (Expr ty)
  | .ref name => some (.ref name)
  | .uint maximum value =>
    if h : Ty.uint maximum = ty then some (h ▸ Expr.uint maximum value) else none
  | .letE source name value body => do
    return .letE name (← restore source value) (← restore ty body)
  | .assertE check body => do return .assertE (← restore .bool check) (← restore ty body)
  | .eq operand left right =>
    if h : Ty.bool = ty then do
      return h ▸ Expr.eq (← restore operand left) (← restore operand right)
    else none

private theorem roundtrip {ty : Ty} (e : Expr ty) (shape : Expression)
    (h : project e = some shape) : restore ty shape = some e := by
  induction e using project.induct generalizing shape <;> simp only [project] at h
  case case1 =>
    cases h
    rfl
  case case2 =>
    cases h
    simp [restore]
  case case3 _ _ _ value body ihValue ihBody =>
    simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h
    obtain ⟨v, hv, b, hb, rfl⟩ := h
    simp [restore, ihValue v hv, ihBody b hb]
  case case4 _ check body ihCheck ihBody =>
    simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h
    obtain ⟨c, hc, b, hb, rfl⟩ := h
    simp [restore, ihCheck c hc, ihBody b hb]
  case case5 _ left right ihLeft ihRight =>
    simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h
    obtain ⟨l, hl, r, hr, rfl⟩ := h
    simp [restore, ihLeft l hl, ihRight r hr]
  case case6 => contradiction

private abbrev InputFields := String × Ty × Visibility × SourceSpan

private def fields (i : Input) : InputFields := (i.name, i.ty, i.visibility, i.span)
private def input (f : InputFields) : Input := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩

private structure CircuitShape where
  inputs : List InputFields
  outputName : String
  outputType : Ty
  outputValue : Expression
  outputSpan : SourceSpan
  span : SourceSpan
  privateOrigins : List (String × PrivateOriginKind)
  deriving DecidableEq

private def describe (c : Circuit) : Option CircuitShape := do
  let [] := c.constraints | none
  let [o] := c.outputs | none
  return ⟨c.inputs.map fields, o.name, o.ty, ← project o.value, o.span, c.span, c.privateOrigins⟩

private def restoreCircuit (name : String) (shape : CircuitShape) : Option Circuit := do
  let value ← restore shape.outputType shape.outputValue
  return {
    name
    inputs := shape.inputs.map input
    outputs := [⟨shape.outputName, shape.outputType, value, shape.outputSpan⟩]
    span := shape.span
    privateOrigins := shape.privateOrigins
  }

private theorem restore_circuit (c : Circuit) (s : CircuitShape)
    (h : describe c = some s) :
    restoreCircuit c.name s = some c := by
  obtain ⟨name, inputs, outputs, constraints, span, origins⟩ := c
  unfold describe at h
  split at h
  next empty =>
    change constraints = [] at empty
    subst constraints
    split at h
    next o single =>
      change outputs = [o] at single
      subst outputs
      have ⟨expression, projected, shape⟩ := Option.bind_eq_some_iff.mp h
      cases shape
      have restoredInputs : (inputs.map fields).map input = inputs := by
        simp [List.map_map, Function.comp_def, input, fields]
      simp only [restoreCircuit, roundtrip _ _ projected, restoredInputs, Bind.bind, Option.bind,
        Pure.pure]
    next => contradiction
  next => contradiction

/-- Match all circuit fields used by the fixture. Replay compiles under the
export name; registration gives the same circuit a qualified declaration name. -/
def agrees (c : Circuit) : _root_.Bool :=
  match describe c, describe subject.entry.circuit with
  | some actual, some quoted => decide (actual = quoted)
  | _, _ => Bool.false

theorem circuit_eq (c : Circuit) (ok : agrees c = Bool.true) :
    { c with name := subject.entry.circuit.name } = subject.entry.circuit := by
  unfold agrees at ok
  split at ok
  next actual quoted ha hq =>
    have same : actual = quoted := of_decide_eq_true ok
    subst quoted
    have renamed : describe { c with name := subject.entry.circuit.name } = some actual := by
      cases c
      exact ha
    exact Option.some.inj ((restore_circuit _ _ renamed).symm.trans (restore_circuit _ _ hq))
  next => contradiction

/-- The quoted circuit agrees with itself. -/
theorem quote_agrees : agrees subject.entry.circuit = Bool.true := by
  rfl

theorem rejects_extra_constraint :
    agrees { subject.entry.circuit with constraints := [.bool Bool.false] } = Bool.false := by
  rfl

theorem rejects_reversed_inputs :
    agrees { subject.entry.circuit with inputs := subject.entry.circuit.inputs.reverse } = Bool.false := by
  rfl

/-- The shape check characterizes circuit equality after normalizing the name. -/
theorem agrees_iff (c : Circuit) : agrees c = Bool.true ↔
    { c with name := subject.entry.circuit.name } = subject.entry.circuit := by
  refine ⟨circuit_eq c, ?_⟩
  intro same
  have renamed : agrees { c with name := subject.entry.circuit.name } = agrees c := by
    cases c
    rfl
  rw [← renamed, same]
  exact quote_agrees

/-- The typed fixture passes the initial native admission subset check. -/
theorem eligible : nativeEligibleProgram TypedWitness.scalarProgram = Bool.true := by
  rfl

/-- Test the actual circuit obtained from replay admission. -/
def checked : _root_.Bool :=
  match admitNativeReplay {} TypedWitness.scalarProgram "scalar" with
  | .ok a => agrees a.host.circuit
  | .error _ => Bool.false

/-- Replay admission preserves the complete quoted circuit, up to its name. -/
theorem admission (ok : checked = Bool.true) :
    ∃ a, admitNativeReplay {} TypedWitness.scalarProgram "scalar" = .ok a ∧
      { a.host.circuit with name := subject.entry.circuit.name } = subject.entry.circuit := by
  unfold checked at ok
  split at ok
  next a h => exact ⟨a, h, circuit_eq _ ok⟩
  next => contradiction

/-- The closed check characterizes successful admission with the quoted circuit. -/
theorem checked_iff : checked = Bool.true ↔
    ∃ a, admitNativeReplay {} TypedWitness.scalarProgram "scalar" = .ok a ∧
      { a.host.circuit with name := subject.entry.circuit.name } = subject.entry.circuit := by
  refine ⟨admission, ?_⟩
  rintro ⟨admitted, admissionResult, same⟩
  simpa only [checked, admissionResult] using (agrees_iff admitted.host.circuit).2 same

/-- Execute the admitted circuit with the quoted entrypoint's ledger effects. -/
def run (context : EvalContext) (r : Request) (old : Fin 256) :
    Except String (EvalEnv × LedgerState) := do
  let a ← admitNativeReplay {} TypedWitness.scalarProgram "scalar"
  let circuit := { a.host.circuit with name := subject.entry.circuit.name }
  { subject.entry with circuit }.run context r.env (ledger old)

private theorem run_eq (ok : checked = Bool.true) (context : EvalContext)
    (r : Request) (old : Fin 256) :
    run context r old = subject.entry.run context r.env (ledger old) := by
  obtain ⟨a, admitted, same⟩ := admission ok
  simp only [run, admitted, Bind.bind, Except.bind, same]

/-- The actual admitted circuit and the typed helper schedule agree on every
canonical frame, including independently varied replies and refusals. -/
theorem run_iff (ok : checked = Bool.true) (context : EvalContext)
    (modulus : context.modulus = Field.modulus) (r : Request) (old : Fin 256)
    (out : EvalEnv) (after : LedgerState) :
    run context r old = .ok (out, after) ↔
      ∃ n, SDKScalarElaboration.run TypedWitness.scalarProgram r =
        some (n, SDKScalarElaboration.writes n) ∧
        out = [("result", .uint 255 n.val)] ∧ after = ledger n := by
  rw [run_eq ok]
  exact SDKScalarElaboration.preservation context modulus r old out after

/-- The production recording and replay path and the independently admitted
circuit agree on successful results, the total update and refusal under the
existing pure typed provider hypotheses. -/
theorem replay_iff (ok : checked = Bool.true) (gates : SDKScalarReplay.checked = Bool.true)
    (control : Lean.Json) (controlOK : SDKScalarControl.checked control = Bool.true)
    (p : Provider) (x seed cache lookup old : Fin 256)
    (cached : p SDKScalarRecording.cacheRequest = .value (SDKScalarRecording.value cache))
    (found : p (SDKScalarRecording.lookupRequest seed) = .value (SDKScalarRecording.value lookup))
    (out : EvalEnv) (after : LedgerState) :
    SDKScalarElaborationJoin.evaluate p x seed old = some (out, after) ↔
      run SDKScalarRecording.ctx (SDKScalarRefusal.answers x seed cache lookup) old = .ok (out, after) := by
  rw [run_eq ok]
  exact SDKScalarElaborationJoin.evaluate_iff gates control controlOK p x seed cache lookup
    cached found old out after

end Noctium.SDKScalarCompilerAgreement
