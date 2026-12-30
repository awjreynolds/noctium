import Noctium.Semantics

/-! The candidate and claims in `PendingLedgerCall` say nothing about whether the ledger accepts the calls. -/

namespace Noctium

structure PendingCallClaim where
  sequence : Nat
  address : List Nat
  entryPointHash : List Nat
  commitmentFields : List Nat
  deriving BEq

private def pendingCommitmentFields (ctx : EvalContext) (env : EvalEnv) :
    Expr .native → Except String (List Nat)
  | .disclose _ body | .copyValue body => pendingCommitmentFields ctx env body
  | .letE (source := ty) name value body => do
    let localValue ← value.eval ctx env
    pendingCommitmentFields ctx ((name, Value.pack ty localValue) :: env) body
  | .transientHash fields => do
    if fields.isEmpty || fields.length > transientHashInputLimit fields then
      throw "invalid call commitment field count"
    fields.mapM fun field => do
      let value ← field.eval ctx env
      if value >= ctx.modulus then throw "noncanonical call commitment field"
      return value
  | _ => throw "expected a terminal transient_hash for call commitment"

def runEffectsPendingLedger (ctx : EvalContext) (effects : List Effect)
    (guards : List (Option (Expr .bool))) (env : EvalEnv) (state : LedgerState)
    (report : EvaluationIssue → String := EvaluationIssue.message) :
    Except String (EvalEnv × LedgerState × Array PendingCallClaim) := do
  unless guards.isEmpty || guards.length == effects.length do
    throw "effect guard metadata length mismatch"
  let mut locals := env
  let mut next := state
  let mut claims : Array PendingCallClaim := #[]
  for (effect, index) in effects.zipIdx do
    let guard := guards[index]?.getD none
    match effect with
    | .claimContractCall target selector commitment =>
      if let some condition := guard then
        unless ← condition.eval ctx locals do continue
      let address ← (target.eval ctx locals).mapError fun _ => "cannot evaluate call address"
      let entryPointHash ← (selector.eval ctx locals).mapError fun _ => "cannot evaluate call selector"
      unless canonical ctx (.bytes 32) address && canonical ctx (.bytes 32) entryPointHash do
        throw "noncanonical call address or selector"
      let commitmentFields ← (pendingCommitmentFields ctx locals commitment).mapError
        fun reason => s!"cannot evaluate call commitment: {reason}"
      claims := claims.push ⟨claims.size, address, entryPointHash, commitmentFields⟩
    | _ =>
      let (updated, after) ← runGuardedEffectStep ctx locals next effect guard report
      locals := updated
      next := after
  return (locals, next, claims)

structure PendingLedgerCall where
  outputs : EvalEnv
  candidate : LedgerState
  claims : Array PendingCallClaim

def Entrypoint.hasCallClaims (entry : Entrypoint) : Bool :=
  entry.effects.any fun effect => effect matches .claimContractCall ..

def Entrypoint.runPendingLedger (ctx : EvalContext) (entry : Entrypoint) (env : EvalEnv)
    (state : LedgerState)
    (report : EvaluationIssue → String := EvaluationIssue.message) : Except String PendingLedgerCall := do
  unless entry.hasCallClaims do
    let (outputs, next) ← entry.run ctx env state report
    return ⟨outputs, next, #[]⟩
  match Disclosure.entrypoint entry with
  | .error diagnostic => throw diagnostic.message
  | .ok _ => pure ()
  let outputs ← entry.circuit.run ctx env report
  let (finalEnv, next, claims) ← runEffectsPendingLedger ctx entry.effects entry.effectGuards
    (outputs ++ env) state.resetCallEffects report
  let returned ← Entrypoint.evalReturns ctx entry finalEnv
  return ⟨outputs ++ returned, next, claims⟩

theorem Entrypoint.runPendingLedger_without_claims (ctx : EvalContext) (entry : Entrypoint)
    (env : EvalEnv) (state : LedgerState) (absent : entry.hasCallClaims = false) :
    entry.runPendingLedger ctx env state =
      (entry.run ctx env state).map fun (outputs, next) => ⟨outputs, next, #[]⟩ := by
  unfold Entrypoint.runPendingLedger
  rw [absent]
  cases entry.run ctx env state <;> rfl

end Noctium
