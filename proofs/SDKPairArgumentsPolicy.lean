import proofs.SDKPairWitnessPolicy

namespace Noctium.SDKPairArgumentsVerification

open Verification

/-- The two declarations share the typed pair relation and ledger shape. -/
abbrev Pair := SDKPairWitnessVerification.Pair
abbrev Request := SDKPairWitnessVerification.Request
abbrev ledger := SDKPairWitnessVerification.ledger

def arguments (r : Request) : EvalEnv :=
  [("request.amount", .native r.request.amount.val), ("request.okay", .native r.request.okay.toNat)]

/-- Select argument values in the actual entrypoint's call order. -/
def selectedArguments (env : EvalEnv) : Option EvalEnv :=
  TypedWitness.PairCallArguments.entrypoints[0].callArguments.mapM fun input => do
    pure (input.name, ← env.lookup input.name)

def result (expected : Fin 256) : EvalEnv :=
  SDKPairWitnessVerification.result expected ++ [("amount", .uint 255 expected.val)]

def postcondition (_ : EvalContext) (env : EvalEnv) (_ : LedgerState)
    (outputs : EvalEnv) (after : LedgerState) : Prop :=
  ∃ r : Request, env = r.env ∧ r.valid ∧ selectedArguments env = some (arguments r) ∧
    outputs = result r.expected ∧ after = ledger r.expected

def subject : Subject := {
  contract := TypedWitness.PairCallArguments
  entrypoint := ⟨0, by decide⟩
  specification := {
    initial := SDKPairWitnessVerification.initial
    invariant := SDKPairWitnessVerification.invariant
    precondition := SDKPairWitnessVerification.precondition
    enabled := SDKPairWitnessVerification.enabled
    postcondition }
}

def policy : AuditPolicy := {
  subject
  privacy := { releases := .none, scope := .successfulOnly }
  functionalGuarantee := "A matching reply amount and true flag are necessary and sufficient. The call selects the request amount then flag, discloses (expected, true), returns amount as UInt8 and writes expected to total."
  privacyGuarantee := "Successful calls with equal public expected, context and initial ledger have equal source outputs and final ledger. Excludes call arguments, commitments, provider traffic, failures, journals, timing, proofs and settlement."
}

end Noctium.SDKPairArgumentsVerification
