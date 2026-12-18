import proofs.SDKPairComposition

/-! Dedicated obligations for claim inspection. A generic source AuditPolicy
would require progress through Entrypoint.run, which rejects foreign dispatch. -/
namespace Noctium.SDKPairCallerVerification

open SDKPairComposition

abbrev Observation := List Nat × List Nat × Nat

/-- Execute the selected caller's circuit and read, then inspect the three
operands of its last effect. No foreign entrypoint or ledger transaction runs. -/
def evaluate (ctx : EvalContext) (f : Forward) (route : List Nat) : Except String Observation := do
  let outputs ← caller.circuit.run ctx f.env
  let (env, _) ← runEffectWithEnv ctx caller.effects[0] (outputs ++ f.env) (routeState route)
  inspect ctx env caller.effects[1]

/-- The explicitly disclosed commitment digest, interpreted only on successful
inspections. This policy does not assert hiding or collision resistance. -/
def release (ctx : EvalContext) (f : Forward) : Option Nat :=
  (ctx.transientHash f.fields).toOption

def Functional : Prop :=
  TypedWitness.PairCaller.name = "TypedWitness.PairCaller" ∧ caller.name = "forward" ∧
  caller.effectGuards = [none, none] ∧ caller.effects.length = 2 ∧ caller.returns = [] ∧
  ∀ (ctx : EvalContext), ctx.modulus = Field.modulus →
  ∀ (f : Forward) (route : List Nat), Address route →
    evaluate ctx f route = claim ctx route operation f.fields ∧
    (∀ (target op : List Nat) (digest : Nat),
      evaluate ctx f route = .ok (target, op, digest) ↔
        target = route ∧ op = operation ∧ ctx.transientHash f.fields = .ok digest ∧
        digest < Field.modulus) ∧
    caller.run ctx f.env (routeState route) =
      .error "reference evaluator does not execute cross-contract claims"

/-- Exact observer boundary for successful inspections at a shared public
route and context. Excludes oracle failures and traffic, timing, proofs,
dispatch, journals and settlement. The digest itself is public. -/
def Privacy : Prop :=
  ∀ (ctx : EvalContext), ctx.modulus = Field.modulus →
  ∀ (route : List Nat), Address route →
  ∀ (left right : Forward) (a b : Observation),
    evaluate ctx left route = .ok a → evaluate ctx right route = .ok b →
    (a = b ↔ release ctx left = release ctx right)

end Noctium.SDKPairCallerVerification
