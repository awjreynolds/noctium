import contracts.ConstructorPreflight
import Noctium.Verification

namespace Noctium.SDKConstructorInspectVerification

open Verification

def inputs (allow : _root_.Bool) : EvalEnv := [("allowCall", .bool allow)]

/-- Source writes prepend the updated cell. This association list uses that
order for both states. The declared native slots are initialAmount then spent. -/
def ledger (amount : Fin 65536) (spent : _root_.Bool) : LedgerState :=
  {cells := [("spent", .bool spent), ("initialAmount", .uint 65535 amount.val)]}

def result (amount : Fin 65536) : EvalEnv := [("amountResult", .uint 65535 amount.val)]

/-- The disclosed seed determines the amount. Initialization starts unspent.
The invariant admits both flag values independently of deployment history. -/
def initial (s : LedgerState) : Prop := ∃ seed, s = ledger seed Bool.false
def invariant (s : LedgerState) : Prop := ∃ amount spent, s = ledger amount spent

def precondition (ctx : EvalContext) (env : EvalEnv) (_ : LedgerState) : Prop :=
  ctx.modulus = Field.modulus ∧ ∃ allow, env = inputs allow

def enabled (_ : EvalContext) (env : EvalEnv) (before : LedgerState) : Prop :=
  env = inputs Bool.true ∧ ∃ amount, before = ledger amount Bool.false

def postcondition (_ : EvalContext) (env : EvalEnv) (before : LedgerState)
    (outputs : EvalEnv) (after : LedgerState) : Prop :=
  env = inputs Bool.true ∧ ∃ amount, before = ledger amount Bool.false ∧
    outputs = result amount ∧ after = ledger amount Bool.true

def subject : Subject := {
  contract := ConstructorPreflight
  entrypoint := ⟨0, by decide⟩
  specification := { initial, invariant, precondition, enabled, postcondition }
}

def policy : AuditPolicy := {
  subject
  privacy := { releases := .none, scope := .allOutcomes }
  functionalGuarantee := "Inspection succeeds exactly when allowCall is true and spent is false. It returns initialAmount as amountResult, preserves initialAmount and sets spent to true."
  privacyGuarantee := "Equal public allowCall, context and prior ledger give the same source outcome, including errors. Inspection has no private inputs. This excludes constructor privacy, host behavior, proofs and settlement."
}

end Noctium.SDKConstructorInspectVerification
