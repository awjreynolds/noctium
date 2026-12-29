import contracts.WitnessSource
import Noctium.Verification

namespace Noctium.SDKScalarVerification

open Verification

/-- In circuit input order. Every callback slot varies independently. -/
structure Request where
  expected : Fin 256
  seed : Fin 256
  staged : Fin 256
  firstRead : Fin 256
  firstLookup : Fin 256
  secondRead : Fin 256
  secondLookup : Fin 256

def Request.env (r : Request) : EvalEnv :=
  [("expected", .uint 255 r.expected.val), ("seed", .uint 255 r.seed.val),
   ("$helper3", .uint 255 r.staged.val), ("$helper6", .uint 255 r.firstRead.val),
   ("$helper9", .uint 255 r.firstLookup.val), ("$helper12", .uint 255 r.secondRead.val),
   ("$helper15", .uint 255 r.secondLookup.val)]

def Request.valid (r : Request) : Prop :=
  r.staged = 1 ∧ r.firstRead = 1 ∧ r.secondRead = 1 ∧
    r.firstLookup = r.expected ∧ r.secondLookup = r.expected

def ledger (total : Fin 256) : LedgerState := { cells := [("total", .uint 255 total.val)] }

def initial (s : LedgerState) : Prop := s = ledger 0
def invariant (s : LedgerState) : Prop := ∃ total, s = ledger total

/-- No callback assertion is assumed for an accepted run. -/
def precondition (ctx : EvalContext) (env : EvalEnv) (_ : LedgerState) : Prop :=
  ctx.modulus = Field.modulus ∧ ∃ r : Request, env = r.env

def enabled (_ : EvalContext) (env : EvalEnv) (_ : LedgerState) : Prop :=
  ∃ r : Request, env = r.env ∧ r.valid

def postcondition (_ : EvalContext) (env : EvalEnv) (_ : LedgerState)
    (outputs : EvalEnv) (after : LedgerState) : Prop :=
  ∃ r : Request, env = r.env ∧ r.valid ∧
    outputs = [("result", .uint 255 r.expected.val)] ∧ after = ledger r.expected

def subject : Subject := {
  contract := TypedWitness.ScalarWitness
  entrypoint := ⟨0, by decide⟩
  specification := { initial, invariant, precondition, enabled, postcondition }
}

def policy : AuditPolicy := {
  subject
  privacy := { releases := .none, scope := .successfulOnly }
  functionalGuarantee := "All three cache replies equal one and both lookups equal expected on success. Valid replies suffice. The source result and total equal expected."
  privacyGuarantee := "Equal public inputs, context and initial ledger imply equal source outputs and final ledger for successful calls. Excludes failures, provider traffic, journals, timing, proofs and settlement."
}

end Noctium.SDKScalarVerification
