import proofs.SDKConstructorInspectPolicy
import proofs.SDKConstructorInspectImpact

namespace Noctium.SDKConstructorInspectVerification

open Lean Verification NativeRelation SDKConstructorInspectImpact

/-- Compare the actual declared return vector with the decoded Output.
The public state read already binds this amount to the sealed cell. -/
def ReturnMatches (out : EvalEnv) (returns : List Scalar) : Prop :=
  returns.map (fun x => some (Value.uint 65535 x.val)) =
    subject.entry.returns.map (fun ret => out.lookup ret.name)

theorem native_iff (raw call : Json) (matched : Matches raw)
    (checked : SDKConstructorInspectRelation.checked call = Bool.true)
    (hash : Hash) (allow : _root_.Bool) (amount : Fin 65536) (spent : _root_.Bool)
    (obs : Observation) (after : NativeState.Machine) :
    Accepted raw call hash allow amount spent obs after ↔
      allow = Bool.true ∧ spent = Bool.false ∧ obs = observed amount ∧
      ReturnMatches (result amount) obs.returns ∧ after = successor (embed amount) := by
  rw [accepted_iff raw call matched checked]
  constructor
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact fun ⟨a, s, obsEq, _, state⟩ => ⟨a, s, obsEq, state⟩

/-- A new inspection cannot consume a spent ledger, even with a new
assignment, return value and both read witnesses chosen independently. -/
theorem no_second_inspection (raw call : Json) (matched : Matches raw)
    (checked : SDKConstructorInspectRelation.checked call = Bool.true)
    (hash : Hash) (allow : _root_.Bool) (amount : Fin 65536)
    (obs : Observation) (after : NativeState.Machine) :
    ¬ Accepted raw call hash allow amount Bool.true obs after := by
  intro sat
  exact (Ne.symm Bool.false_ne_true) ((native_iff raw call matched checked hash allow amount _ obs after).mp sat).2.1

/-- Inspect accepts only the unspent ledger. No constructor invocation or
authentication of the prior ledger is a hypothesis of this theorem. -/
def Soundness : Prop :=
  ∀ (raw call : Json), Matches raw → SDKConstructorInspectRelation.checked call = Bool.true →
    ∀ (hash : Hash) (ctx : EvalContext), ctx.modulus = Field.modulus →
    ∀ (allow : _root_.Bool) (amount : Fin 65536) (spent : _root_.Bool)
      (obs : Observation) (after : NativeState.Machine),
      Accepted raw call hash allow amount spent obs after →
      subject.entry.run ctx (inputs allow) (ledger amount spent) =
        .ok (result amount, ledger amount Bool.true) ∧
      allow = Bool.true ∧ spent = Bool.false ∧ obs = observed amount ∧
      ReturnMatches (result amount) obs.returns ∧ after = successor (embed amount)

def Completeness : Prop :=
  ∀ (raw call : Json), Matches raw → SDKConstructorInspectRelation.checked call = Bool.true →
    ∀ (hash : Hash) (ctx : EvalContext), ctx.modulus = Field.modulus →
    ∀ (allow : _root_.Bool) (amount : Fin 65536) (spent : _root_.Bool)
      (out : EvalEnv) (after : LedgerState),
      subject.entry.run ctx (inputs allow) (ledger amount spent) = .ok (out, after) →
      out = result amount ∧ after = ledger amount Bool.true ∧
      ReturnMatches out (observed amount).returns ∧
      Accepted raw call hash allow amount spent (observed amount) (successor (embed amount))

end Noctium.SDKConstructorInspectVerification
