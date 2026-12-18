import tests.modules.UpdatePolicies

open Noctium Noctium.Verification
namespace ModuleLedgerFixture

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem run_reader (r : _root_.Bool) (a b x : Nat) (ha : a < Field.modulus) (hx : x < Field.modulus) :
    reader.run context [("value", .native x)] (ledger r a b) =
      if a = x then .ok ([("result", .native x)], ledger r a b)
      else .error "state transition guard failed" := by
  unfold Entrypoint.run
  have circuit : reader.circuit.run context [("value", .native x)] = .ok [("result", .native x)] :=
    circuit_ok _ x hx
  have disclosure : Disclosure.entrypoint reader = .ok () := by with_unfolding_all rfl
  rw [circuit, disclosure]
  let env : EvalEnv := [("result", .native x), ("value", .native x)]
  let observed := ("observed", Value.native a) :: env
  let check := Expr.eq (.ref (ty := .native) "observed") (.ref "value")
  have readStep : runEffectWithEnv context (.readCell shared "observed" .native) env (ledger r a b) =
      .ok (observed, ledger r a b) := by
    cases r <;> simp [runEffectWithEnv, ledger, shared, other, context, List.lookup, Value.as, canonical_eq,
      Value.pack, ha, Pure.pure, Except.pure] <;> rfl
  have ev : check.eval context observed = .ok (a == x) := by
    simp [check, Expr.eval, observed, env, List.lookup, Value.as, canonical_eq, context, ha, hx,
      Except.bind, Bind.bind, Pure.pure, Except.pure]
    <;> rfl
  have requireStep : runEffectWithEnv context (.require check) observed (ledger r a b) =
      if a = x then .ok (observed, ledger r a b) else .error "state transition guard failed" := by
    simp only [runEffectWithEnv, ev, Bind.bind, Except.bind, Pure.pure, Except.pure]
    by_cases h : a = x <;> simp [h] <;> rfl
  change (do
    let (finalEnv, next) ← runEffectsWithGuardsAndEnv context reader.effects [] env (ledger r a b)
    let returned ← Entrypoint.evalReturns context reader finalEnv
    pure ([("result", Value.native x)] ++ returned, next)) = _
  have steps : runEffectsWithGuardsAndEnv context reader.effects [] env (ledger r a b) =
      if a = x then .ok (observed, ledger r a b) else .error "state transition guard failed" := by
    change (runEffectWithEnv context (.readCell shared "observed" .native) env (ledger r a b) >>=
      fun frame => runEffectWithEnv context (.require check) frame.1 frame.2 >>= pure) = _
    rw [readStep]
    change (runEffectWithEnv context (.require check) observed (ledger r a b) >>= pure) = _
    rw [requireStep]
    split <;> rfl
  rw [steps]
  split <;> rfl

def readerPolicy := policy .inspect

theorem readerFunctional : FunctionalObligation readerPolicy := by
  apply functional_for .inspect
  intro r a b x ha hx
  change reader.run context [("value", .native x)] (ledger r a b) = _
  rw [run_reader r a b x ha hx.1]
  by_cases h : a = x <;> simp [h, scalar, successor]

theorem readerPrivacy : PrivacyObligation readerPolicy := privacy_for .inspect

#noctium_register_functional readerFunctional for readerPolicy
#noctium_register_privacy readerPrivacy for readerPolicy

-- Transport is conditional. Comparing the generated representation and all
-- compiled bytes does not supply an equality proof for the partial specializer.
def rebind (p : AuditPolicy) (c : Contract) (h : c = p.subject.contract) : AuditPolicy :=
  {p with subject := {p.subject with
    contract := c
    entrypoint := ⟨p.subject.entrypoint.val, by rw [h]; exact p.subject.entrypoint.isLt⟩}}

theorem generated (op : Op) (h : ModuleLedger = concrete) :
    FunctionalObligation (rebind (policy op) ModuleLedger h) ∧
    PrivacyObligation (rebind (policy op) ModuleLedger h) := by
  have transfer (c : Contract) (eq : c = concrete) :
      FunctionalObligation (rebind (policy op) c eq) ∧ PrivacyObligation (rebind (policy op) c eq) := by
    subst c
    refine ⟨?_, privacy_for op⟩
    cases op with
    | inspect => exact readerFunctional
    | again => exact againFunctional
    | bounded => exact boundedFunctional
    | first => exact firstFunctional
  exact transfer ModuleLedger h

run_cmd do
  if let .error message := Audit.axiomsIn (← Lean.getEnv) ``generated then
    throwError "{message}"

end ModuleLedgerFixture

#noctium_source_proof_coverage ModuleLedgerFixture.concrete
#noctium_source_proof_coverage ModuleLedger
