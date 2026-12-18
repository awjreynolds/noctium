import proofs.SDKPairWitnessPolicy
import proofs.SDKPairWitnessImpact

namespace Noctium.SDKPairWitnessVerification

open Lean Verification NativeRelation SDKPairWitnessImpact

def embed (x : Fin 256) : Scalar :=
  ⟨x.val, Nat.lt_trans x.isLt (by decide)⟩

/-- The request and reply are separate private inputs. Neither pair appears
in the committed argument header of this entrypoint. -/
def Request.privateFields (r : Request) : List Scalar :=
  [embed r.request.amount, bit r.request.okay, embed r.answer.amount, bit r.answer.okay]

private theorem slots_iff (r : Request) :
    (∃ a b : Scalar, a.val < 256 ∧ b.val < 2 ∧
      r.privateFields = [a, b, embed r.expected, one]) ↔ r.valid := by
  constructor
  · rintro ⟨a, b, _, _, order⟩
    simp only [Request.privateFields, List.cons.injEq, and_true] at order
    refine ⟨Fin.ext (congrArg (fun x : Scalar => x.val) order.2.2.1), ?_⟩
    have flag := order.2.2.2
    cases h : r.answer.okay <;> simp [h, bit, zero_ne_one] at flag
    rfl
  · rintro ⟨eq, flag⟩
    have bound : (bit r.request.okay).val < 2 := by
      cases r.request.okay <;> decide
    refine ⟨embed r.request.amount, bit r.request.okay, r.request.amount.isLt, bound, ?_⟩
    rw [Request.privateFields, eq, flag]
    rfl

/-- Keep the plan input and proposed cell independent of the source request.
The five ordered groups bind both operands even with an arbitrary witness. -/
theorem native_iff (raw call : Json) (matched : Matches raw)
    (checked : SDKPairWitnessRelation.checked call = Bool.true) (hash : Hash)
    (r : Request) (old given proposed : Fin 256) (after : NativeState.Machine) :
    Accepted raw call hash (embed r.expected) (embed old) (embed given) (embed proposed)
        r.privateFields after ↔
      r.valid ∧ given = r.expected ∧ proposed = r.expected ∧ after = successor (embed r.expected) := by
  rw [accepted_iff raw call matched checked _ _ _ _ _ _ _ (Nat.le_of_lt_succ given.isLt)
    (Nat.le_of_lt_succ proposed.isLt), slots_iff]
  simp [embed, Fin.ext_iff]

/-- Exact source and native observations, with independent candidate values.
The disclosed source pair and single total cell are the source observation.
No provider behavior, staged private writes, proof or finality is assumed. -/
def SourceOutcome (ctx : EvalContext) (r : Request) (old : Fin 256) : Prop :=
  subject.entry.run ctx r.env (ledger old) =
    .ok (result r.expected, ledger r.expected)

def Soundness : Prop :=
  ∀ (raw call : Json), Matches raw → SDKPairWitnessRelation.checked call = Bool.true →
    ∀ (hash : Hash) (ctx : EvalContext), ctx.modulus = Field.modulus →
    ∀ (r : Request) (old given proposed : Fin 256) (after : NativeState.Machine),
      Accepted raw call hash (embed r.expected) (embed old) (embed given) (embed proposed)
        r.privateFields after →
      SourceOutcome ctx r old ∧ given = r.expected ∧ proposed = r.expected ∧
        after = successor (embed r.expected)

def Completeness : Prop :=
  ∀ (raw call : Json), Matches raw → SDKPairWitnessRelation.checked call = Bool.true →
    ∀ (hash : Hash) (ctx : EvalContext), ctx.modulus = Field.modulus →
    ∀ (r : Request) (old : Fin 256) (out : EvalEnv) (after : LedgerState),
      subject.entry.run ctx r.env (ledger old) = .ok (out, after) →
      out = result r.expected ∧ after = ledger r.expected ∧
      Accepted raw call hash (embed r.expected) (embed old) (embed r.expected) (embed r.expected)
        r.privateFields (successor (embed r.expected))

end Noctium.SDKPairWitnessVerification
