import proofs.SDKPairSource
import proofs.SDKPairProvider

/-! Registration for the pair export and both claim wrappers. The driver
evaluates the closed compiler gate and compares both emitted control plans.
The kernel checks the implication for every compiler result. -/
namespace Noctium.SDKPairRegistration

open SDKPairWitnessVerification (Request ledger)
open SDKPairProvider (sourceSchedule extract observe providerRequest)
open SDKPairWitnessControl (fields)
open SDKPairSource (interpret «witness» callArguments invoke)

private inductive Term where
  | ref (name : String)
  | native (n : Nat)
  | bool (b : _root_.Bool)
  | cast (source : Ty) (value : Term)
  | disclose (span : SourceSpan) (value : Term)
  | letE (source : Ty) (name : String) (value body : Term)
  | eq (operand : Ty) (left right : Term)
  | select (condition yes no : Term)
  deriving DecidableEq

private def project {ty : Ty} : Expr ty → Option Term
  | .ref name => some (.ref name)
  | .native n => some (.native n)
  | .bool b => some (.bool b)
  | .cast (source := source) _ value => do return .cast source (← project value)
  | .disclose span value => do return .disclose span (← project value)
  | .letE (source := source) name value body => do
    return .letE source name (← project value) (← project body)
  | .eq (ty := operand) left right => do return .eq operand (← project left) (← project right)
  | .select cond yes no => do return .select (← project cond) (← project yes) (← project no)
  | _ => none

private def restore (ty : Ty) : Term → Option (Expr ty)
  | .ref name => some (.ref name)
  | .native n => if h : Ty.native = ty then some (h ▸ Expr.native n) else none
  | .bool b => if h : Ty.bool = ty then some (h ▸ Expr.bool b) else none
  | .cast source v => do return .cast ty (← restore source v)
  | .disclose span v => do return .disclose span (← restore ty v)
  | .letE source name v b => do return .letE name (← restore source v) (← restore ty b)
  | .eq operand l r =>
    if h : Ty.bool = ty then do
      return h ▸ Expr.eq (← restore operand l) (← restore operand r)
    else none
  | .select c y n => do return .select (← restore .bool c) (← restore ty y) (← restore ty n)

private theorem roundtrip {ty : Ty} (e : Expr ty) (t : Term)
    (h : project e = some t) : restore ty t = some e := by
  induction e using project.induct generalizing t <;> simp only [project] at h
  case case1 => cases h; rfl
  case case2 => cases h; simp [restore]
  case case3 => cases h; simp [restore]
  case case9 => contradiction
  all_goals simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h
  case case4 ih => obtain ⟨v, hv, rfl⟩ := h; simp [restore, ih v hv]
  case case5 ih => obtain ⟨v, hv, rfl⟩ := h; simp [restore, ih v hv]
  case case6 ih ib => obtain ⟨v, hv, b, hb, rfl⟩ := h; simp [restore, ih v hv, ib b hb]
  case case7 il ir => obtain ⟨l, hl, r, hr, rfl⟩ := h; simp [restore, il l hl, ir r hr]
  case case8 ic iy ino =>
    obtain ⟨c, hc, y, hy, n, hn, rfl⟩ := h
    simp [restore, ic c hc, iy y hy, ino n hn]

private abbrev OutputShape := String × Ty × Term × SourceSpan

private def describeOutput (o : Output) : Option OutputShape := do
  return (o.name, o.ty, ← project o.value, o.span)

private def restoreOutput (o : OutputShape) : Option Output := do
  return ⟨o.1, o.2.1, ← restore o.2.1 o.2.2.1, o.2.2.2⟩

private theorem output_roundtrip (o : Output) (shape : OutputShape)
    (h : describeOutput o = some shape) : restoreOutput shape = some o := by
  obtain ⟨v, hv, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  simp [restoreOutput, roundtrip _ _ hv]

private theorem map_roundtrip {α β : Type} {f : α → Option β} {g : β → Option α}
    (inverse : ∀ a b, f a = some b → g b = some a)
    (xs : List α) (ys : List β) (h : xs.mapM f = some ys) : ys.mapM g = some xs := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h
    obtain ⟨y, hy, rest, hr, rfl⟩ := h
    simp [List.mapM_cons, inverse x y hy, ih _ hr]

private structure Shape where
  name : String
  inputs : List (String × Ty × Visibility × SourceSpan)
  outputs : List OutputShape
  constraints : List Term
  span : SourceSpan
  origins : List (String × PrivateOriginKind)
  deriving DecidableEq

private def describe (c : Circuit) : Option Shape := do
  return ⟨c.name, c.inputs.map fun i => (i.name, i.ty, i.visibility, i.span),
    ← c.outputs.mapM describeOutput, ← c.constraints.mapM project, c.span, c.privateOrigins⟩

private def rebuild (s : Shape) : Option Circuit := do
  return ⟨s.name, s.inputs.map fun i => ⟨i.1, i.2.1, i.2.2.1, i.2.2.2⟩,
    ← s.outputs.mapM restoreOutput, ← s.constraints.mapM (restore .bool), s.span, s.origins⟩

private theorem circuit_roundtrip (c : Circuit) (s : Shape)
    (h : describe c = some s) : rebuild s = some c := by
  simp only [describe, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h
  obtain ⟨out, ho, cs, hc, rfl⟩ := h
  simp [rebuild, map_roundtrip output_roundtrip _ _ ho, map_roundtrip roundtrip _ _ hc,
    List.map_map, Function.comp_def]

def callsOK : List Helpers.WitnessCallBinding → _root_.Bool
  | [⟨0, "fetch-pair", "pair", [⟨0, 1⟩, ⟨0, 0⟩], .composite (.structure "TypedWitness.Pair"),
       ["$helper7", "$helper8"], 0, .bool Bool.true, Bool.false⟩] => Bool.true
  | _ => Bool.false

def matchesRegistration (c : Witness.Compiled) : _root_.Bool :=
  decide (describe c.circuit = describe (SDKPairSource.circuit "TypedWitness.pairRelation")) &&
    callsOK c.calls

def bindClaim (withArguments : _root_.Bool) (c : Witness.Compiled) :
    Except Diagnostic Witness.Compiled := do
  let subject := if withArguments then SDKPairArgumentsVerification.subject
    else SDKPairWitnessVerification.subject
  let op := {subject.entry with circuit := c.circuit}
  let (plan, relation) ← Backend.Zkir.lowerPrunedEntrypoint subject.contract.state op .rangeAndAssertions
  Witness.bindEntrypoint c relation subject.contract.name "claim"
    (subject.contract.name ++ ".claim.zkir") "midnight-ledger-10-zkir-4.0.0-rc.2"
    ((plan.reads.drop (Backend.Impact.publicInputReadCount op.circuit.inputs)).flatMap (·.bindings))
    op.callInputs

def checked : _root_.Bool :=
  match Witness.compile TypedWitness.pairProgram "pair" "TypedWitness.pairRelation" "" with
  | .ok c => matchesRegistration c && (bindClaim Bool.false c).isOk && (bindClaim Bool.true c).isOk
  | .error _ => Bool.false

private theorem matches_iff (c : Witness.Compiled) :
    matchesRegistration c = Bool.true ↔
      c.circuit = TypedWitness.pairRelation ∧ callsOK c.calls = Bool.true := by
  rw [matchesRegistration, SDKPairSource.exact_circuit, Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_left
  intro _
  refine ⟨fun h => ?_, fun h => congrArg describe h⟩
  have known : (describe TypedWitness.pairRelation).isSome = Bool.true := by rfl
  cases q : describe TypedWitness.pairRelation with
  | none => rw [q] at known; contradiction
  | some shape =>
    exact Option.some.inj ((circuit_roundtrip _ _ (h.trans q)).symm.trans (circuit_roundtrip _ _ q))

private theorem gate :
    checked = Bool.true ↔ ∃ c w a : Witness.Compiled,
      Witness.compile TypedWitness.pairProgram "pair" "TypedWitness.pairRelation" "" = .ok c ∧
      c.circuit = TypedWitness.pairRelation ∧ callsOK c.calls = Bool.true ∧
      bindClaim Bool.false c = .ok w ∧ bindClaim Bool.true c = .ok a := by
  unfold checked
  cases Witness.compile TypedWitness.pairProgram "pair" "TypedWitness.pairRelation" "" with
  | error => simp
  | ok c =>
    simp only [Except.ok.injEq, Bool.and_eq_true, matches_iff]
    constructor
    · rintro ⟨⟨⟨quote, calls⟩, w⟩, a⟩
      cases hw : bindClaim Bool.false c <;> cases ha : bindClaim Bool.true c <;>
        simp_all [Except.isOk, Except.toBool]
    · rintro ⟨_, _, _, rfl, quote, calls, w, a⟩
      rw [w, a]
      exact ⟨⟨⟨quote, calls⟩, rfl⟩, rfl⟩

theorem preservation :
    checked = Bool.true ↔
      extract TypedWitness.pairProgram = some sourceSchedule ∧
      ∃ (c w a : Witness.Compiled) (sw sa : SDKPairSource.Locations),
        Witness.compile TypedWitness.pairProgram "pair" "TypedWitness.pairRelation" "" = .ok c ∧
        c.circuit = TypedWitness.pairRelation ∧ callsOK c.calls = Bool.true ∧
        bindClaim Bool.false c = .ok w ∧ bindClaim Bool.true c = .ok a ∧
        interpret «witness» sw = some TypedWitness.PairWitness ∧
        interpret callArguments sa = some TypedWitness.PairCallArguments ∧
        c.circuit = SDKPairWitnessVerification.subject.entry.circuit ∧
        c.circuit = SDKPairArgumentsVerification.subject.entry.circuit ∧
        SDKPairWitnessVerification.subject.entry.callInputs = [] ∧
        SDKPairWitnessVerification.subject.entry.returns = [] ∧
        SDKPairArgumentsVerification.subject.entry.callInputs = ["request.amount", "request.okay"] ∧
        SDKPairArgumentsVerification.subject.entry.returns.map (fun o => (o.name, o.ty)) =
          [("amount", .uint 255)] ∧
        ∀ (r : Request),
          providerRequest TypedWitness.pairProgram r =
            some ⟨"fetch-pair", [⟨0, 1⟩, ⟨0, 0⟩], SDKPairABI.pairRoute, [fields r.request]⟩ ∧
          SDKPairArgumentsVerification.selectedArguments r.env =
            some (SDKPairArgumentsVerification.arguments r) ∧
          (r.valid → observe TypedWitness.pairProgram r =
            some ⟨fields r.request, (r.expected, Bool.true), some (r.expected, Bool.true),
              [("cache/last", r.expected)]⟩) ∧
          (¬ r.valid → observe TypedWitness.pairProgram r =
            some ⟨fields r.request, fields r.answer, none, []⟩) ∧
          ∀ (ctx : EvalContext), ctx.modulus = Field.modulus → ∀ (old : Fin 256),
            let first := {SDKPairWitnessVerification.subject.entry with circuit := c.circuit}.run
              ctx r.env (ledger old)
            let second := {SDKPairArgumentsVerification.subject.entry with circuit := c.circuit}.run
              ctx r.env (ledger old)
            invoke «witness» sw ctx r.env (ledger old) = some first ∧
            invoke callArguments sa ctx r.env (ledger old) = some second ∧
            (r.valid →
              first = .ok (SDKPairWitnessVerification.result r.expected, ledger r.expected) ∧
              second = .ok (SDKPairArgumentsVerification.result r.expected, ledger r.expected)) ∧
            (¬ r.valid → first = .error "circuit constraint failed" ∧
              second = .error "circuit constraint failed") := by
  rw [gate]
  constructor
  · rintro ⟨c, w, a, compiled, quote, calls, bw, ba⟩
    obtain ⟨sw, sa, dw, da⟩ := SDKPairSource.exact_declaration
    refine ⟨SDKPairProvider.source_schedule, c, w, a, sw, sa, compiled, quote, calls, bw, ba,
      dw, da, quote, quote, rfl, rfl, rfl, rfl, ?_⟩
    intro r
    obtain ⟨request, observation⟩ := SDKPairProvider.source_observation r
    refine ⟨request, SDKPairArgumentsVerification.argument_values r, ?_, ?_, ?_⟩
    · intro valid
      rw [observation, SDKPairWitnessControl.successful r valid]
    · intro invalid
      rw [observation, SDKPairWitnessControl.refused r invalid]
    intro ctx modulus old
    rw [quote]
    refine ⟨(SDKPairSource.execution sw ctx r.env (ledger old)).1,
      (SDKPairSource.execution sa ctx r.env (ledger old)).2, ?_, ?_⟩
    · intro valid
      exact ⟨(SDKPairWitnessVerification.accepted ctx modulus r old _ _).mpr ⟨valid, rfl, rfl⟩,
        (SDKPairArgumentsVerification.accepted ctx modulus r old _ _).mpr ⟨valid, rfl, rfl⟩⟩
    · intro invalid
      exact ⟨(SDKPairWitnessVerification.claim_result ctx modulus r old).trans (ite_eq_right invalid),
        (SDKPairArgumentsVerification.claim_result ctx modulus r old).trans (ite_eq_right invalid)⟩
  · rintro ⟨_, c, w, a, _, _, compiled, quote, calls, bw, ba, _⟩
    exact ⟨c, w, a, compiled, quote, calls, bw, ba⟩

theorem witness_preservation (ok : checked = Bool.true) :
    ∃ (c linked : Witness.Compiled) (s : SDKPairSource.Locations),
      Witness.compile TypedWitness.pairProgram "pair" "TypedWitness.pairRelation" "" = .ok c ∧
      bindClaim Bool.false c = .ok linked ∧
      interpret «witness» s = some TypedWitness.PairWitness ∧
      c.circuit = SDKPairWitnessVerification.subject.entry.circuit ∧
      SDKPairWitnessVerification.subject.entry.callInputs = [] ∧
      SDKPairWitnessVerification.subject.entry.returns = [] ∧
      ∀ (r : Request) (ctx : EvalContext), ctx.modulus = Field.modulus → ∀ old : Fin 256,
        let ran := {SDKPairWitnessVerification.subject.entry with circuit := c.circuit}.run
          ctx r.env (ledger old)
        invoke «witness» s ctx r.env (ledger old) = some ran ∧
        (r.valid → ran = .ok (SDKPairWitnessVerification.result r.expected, ledger r.expected)) ∧
        (¬ r.valid → ran = .error "circuit constraint failed") := by
  obtain ⟨_, c, w, a, sw, sa, compiled, _, _, bw, ba, dw, da, cw, ca, iw, ow, ia, oa, runs⟩ :=
    preservation.mp ok
  refine ⟨c, w, sw, compiled, bw, dw, cw, iw, ow, ?_⟩
  intro r ctx modulus old
  obtain ⟨first, second, valid, invalid⟩ := (runs r).2.2.2.2 ctx modulus old
  exact ⟨first, fun h => (valid h).1, fun h => (invalid h).1⟩

theorem arguments_preservation (ok : checked = Bool.true) :
    ∃ (c linked : Witness.Compiled) (s : SDKPairSource.Locations),
      Witness.compile TypedWitness.pairProgram "pair" "TypedWitness.pairRelation" "" = .ok c ∧
      bindClaim Bool.true c = .ok linked ∧
      interpret callArguments s = some TypedWitness.PairCallArguments ∧
      c.circuit = SDKPairArgumentsVerification.subject.entry.circuit ∧
      SDKPairArgumentsVerification.subject.entry.callInputs = ["request.amount", "request.okay"] ∧
      SDKPairArgumentsVerification.subject.entry.returns.map (fun o => (o.name, o.ty)) =
        [("amount", .uint 255)] ∧
      ∀ (r : Request) (ctx : EvalContext), ctx.modulus = Field.modulus → ∀ old : Fin 256,
        let ran := {SDKPairArgumentsVerification.subject.entry with circuit := c.circuit}.run
          ctx r.env (ledger old)
        invoke callArguments s ctx r.env (ledger old) = some ran ∧
        (r.valid → ran = .ok (SDKPairArgumentsVerification.result r.expected, ledger r.expected)) ∧
        (¬ r.valid → ran = .error "circuit constraint failed") := by
  obtain ⟨_, c, w, a, sw, sa, compiled, _, _, bw, ba, dw, da, cw, ca, iw, ow, ia, oa, runs⟩ :=
    preservation.mp ok
  refine ⟨c, a, sa, compiled, ba, da, ca, ia, oa, ?_⟩
  intro r ctx modulus old
  obtain ⟨first, second, valid, invalid⟩ := (runs r).2.2.2.2 ctx modulus old
  exact ⟨second, fun h => (valid h).2, fun h => (invalid h).2⟩

open Lean
set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``preservation, ``witness_preservation, ``arguments_preservation] do
    let .thmInfo info ← getConstInfo root | throwError "expected a theorem {root}"
    let axioms ← Lean.collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"
    let proposition ← Elab.Command.liftTermElabM do
      return (← Meta.ppExpr info.type).pretty
    rows := rows.push (Json.mkObj [("declaration", toJson root.toString),
      ("proposition", toJson proposition), ("axioms", toJson (axioms.map Name.toString))])
  IO.println (Json.mkObj [("schemaVersion", toJson (1 : Nat)), ("evidence", Json.arr rows)]).compress

end Noctium.SDKPairRegistration
