import contracts.WitnessSource
import Noctium.Verification

namespace Noctium.SDKPairWitnessVerification

open Verification

/-- The frontend flattens each typed pair into two private Native fields.
The provider reply varies independently of the private request. -/
structure Pair where
  amount : Fin 256
  okay : _root_.Bool

structure Request where
  expected : Fin 256
  request : Pair
  answer : Pair

def Request.env (r : Request) : EvalEnv :=
  [("expected", .uint 255 r.expected.val),
   ("request.amount", .native r.request.amount.val),
   ("request.okay", .native r.request.okay.toNat),
   ("$helper7", .native r.answer.amount.val),
   ("$helper8", .native r.answer.okay.toNat)]

def Request.valid (r : Request) : Prop :=
  r.answer.amount = r.expected ∧ r.answer.okay = Bool.true

def result (expected : Fin 256) : EvalEnv :=
  [("result.amount", .native expected.val), ("result.okay", .native 1)]

def ledger (total : Fin 256) : LedgerState := {cells := [("total", .uint 255 total.val)]}

def initial (s : LedgerState) : Prop := s = ledger 0
def invariant (s : LedgerState) : Prop := ∃ total, s = ledger total

/-- Admission imposes the typed layout alone. A provider may give a wrong
amount or a false flag. Only enabledness requires both assertions. -/
def precondition (ctx : EvalContext) (env : EvalEnv) (_ : LedgerState) : Prop :=
  ctx.modulus = Field.modulus ∧ ∃ r : Request, env = r.env

def enabled (_ : EvalContext) (env : EvalEnv) (_ : LedgerState) : Prop :=
  ∃ r : Request, env = r.env ∧ r.valid

def postcondition (_ : EvalContext) (env : EvalEnv) (_ : LedgerState)
    (outputs : EvalEnv) (after : LedgerState) : Prop :=
  ∃ r : Request, env = r.env ∧ r.valid ∧ outputs = result r.expected ∧ after = ledger r.expected

def subject : Subject := {
  contract := TypedWitness.PairWitness
  entrypoint := ⟨0, by decide⟩
  specification := { initial, invariant, precondition, enabled, postcondition }
}

def policy : AuditPolicy := {
  subject
  privacy := { releases := .none, scope := .successfulOnly }
  functionalGuarantee := "Success requires and follows from a matching reply amount and a true reply flag. The disclosed result is (expected, true) and total becomes expected."
  privacyGuarantee := "Successful calls with equal public input, context and initial ledger have equal source outputs and final ledger. Excludes failures, provider traffic, journals, timing, proofs and settlement."
}

end Noctium.SDKPairWitnessVerification
