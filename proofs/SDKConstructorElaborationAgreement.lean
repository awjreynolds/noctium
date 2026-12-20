import proofs.SDKConstructorSource

/-! Translation validation for tests/ConstructorPreflight.lean. The syntax
driver checks the tokens. The reconstruction must equal the production
declarations, including the source locations of each command. -/
namespace Noctium.SDKConstructorElaborationAgreement

open SDKConstructorSource (Locations reviewedTokens interpret invoke circuit)
open SDKConstructorInspectVerification (subject inputs ledger result)
open SDKInitializerElaboration (Binds)

/-- Fold the reconstructed initializers in source order with their original spans. -/
def initializeAt (s : Locations) (ctx : EvalContext) (env : EvalEnv) :
    Except String LedgerState := do
  let some ctor := (interpret reviewedTokens s).bind (·.constructor) | throw "missing constructor"
  ctor.initializers.foldlM (fun state item => do
    let .scalar (ty := ty) expr := item.value | throw "expected scalar initializer"
    let value ← expr.eval ctx env
    pure {state with cells := (item.state, Value.pack ty value) :: state.cells}) {}

theorem initializer_agreement :
    ∃ s : Locations, circuit s = constructorPreflightInputs ∧
      interpret reviewedTokens s = some ConstructorPreflight ∧
      ConstructorPreflight.constructor = some {
        parameters := [⟨"seedValue", .scalar (.uint 65535)⟩]
        initializers := [
          ⟨"initialAmount", .scalar (.uint 65535),
            .scalar (.disclose s.disclosure (.ref (ty := .uint 65535) "seedValue"))⟩,
          ⟨"spent", .scalar .bool, .scalar (.bool Bool.false)⟩] } ∧
      ∀ (ctx : EvalContext), ctx.modulus = Field.modulus →
        (∀ env, initializeAt s ctx env = SDKInitializerElaboration.run ctx env ∧
          (∀ after, initializeAt s ctx env = .ok after ↔
            ∃ n : Fin 65536, Binds env n ∧ after = ledger n Bool.false ∧
              ∀ m, Binds env m → m = n) ∧
          ((∃ msg, initializeAt s ctx env = .error msg) ↔ ¬ ∃ n, Binds env n) ∧
          (env.lookup "seedValue" = none →
            initializeAt s ctx env = .error "missing value 'seedValue'")) ∧
        (∀ seed : Nat, 65535 < seed →
          initializeAt s ctx [("seedValue", .uint 65535 seed)] =
            .error "noncanonical value 'seedValue'") := by
  obtain ⟨s, circuitEq, declared⟩ := SDKConstructorSource.exact_declaration
  refine ⟨s, circuitEq, declared, ?_, ?_⟩
  · exact congrArg (fun c : Option Contract => c.bind (·.constructor)) declared.symm
  intro ctx modulus
  have same (env : EvalEnv) : initializeAt s ctx env = SDKInitializerElaboration.run ctx env := by
    unfold initializeAt
    rw [declared]
    with_unfolding_all rfl
  constructor
  · intro env
    rw [same]
    exact ⟨rfl, SDKInitializerElaboration.run_iff ctx modulus env,
      SDKInitializerElaboration.rejection_iff ctx modulus env, SDKInitializerElaboration.missing ctx env⟩
  · intro seed bad
    rw [same]
    exact SDKInitializerVerification.rejected ctx modulus seed bad

theorem inspect_agreement :
    ∃ s : Locations, circuit s = constructorPreflightInputs ∧
      interpret reviewedTokens s = some ConstructorPreflight ∧
      subject.entry = SDKConstructorSource.inspect s ∧
      subject.entry.circuit.inputs.map (fun i => (i.name, i.ty, i.visibility)) =
        [("allowCall", .bool, .public)] ∧
      subject.entry.callInputs = [] ∧
      subject.entry.returns.map (fun o => (o.name, o.ty)) = [("amountResult", .uint 65535)] ∧
      ∀ (ctx : EvalContext), ctx.modulus = Field.modulus →
        ∀ (allow : _root_.Bool) (amount : Fin 65536) (spent : _root_.Bool),
          invoke reviewedTokens s ctx (inputs allow) (ledger amount spent) =
            some (subject.entry.run ctx (inputs allow) (ledger amount spent)) ∧
          subject.entry.run ctx (inputs allow) (ledger amount spent) =
            if allow then
              if spent then .error "state transition guard failed"
              else .ok (result amount, ledger amount Bool.true)
            else .error "circuit constraint failed" := by
  obtain ⟨s, circuitEq, declared⟩ := SDKConstructorSource.exact_declaration
  refine ⟨s, circuitEq, declared, ?_, rfl, rfl, rfl, ?_⟩
  · have entries := congrArg (fun c : Option Contract => c.map (·.entrypoints)) declared.symm
    exact (List.cons.inj (Option.some.inj entries)).1
  intro ctx modulus allow amount spent
  refine ⟨?_, SDKConstructorInspectVerification.inspect_result ctx modulus allow amount spent⟩
  unfold invoke
  rw [declared]
  rfl

open Lean
set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``initializer_agreement, ``inspect_agreement] do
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

end Noctium.SDKConstructorElaborationAgreement
