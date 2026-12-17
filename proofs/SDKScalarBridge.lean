import proofs.SDKScalarPolicy
import proofs.SDKScalarImpact

namespace Noctium.SDKScalarVerification

open Lean Verification NativeRelation SDKScalarImpact

def embed (x : Fin 256) : Scalar :=
  ⟨x.val, Nat.lt_trans x.isLt (by decide)⟩

def Request.privateFields (r : Request) : List Scalar :=
  [embed r.seed, embed r.staged, embed r.firstRead, embed r.firstLookup,
    embed r.secondRead, embed r.secondLookup]

private theorem slots_iff (r : Request) :
    (∃ seed : Scalar, seed.val < 256 ∧ r.privateFields = SDKScalarRelation.slots (embed r.expected) seed)
      ↔ r.valid := by
  simp [Request.privateFields, SDKScalarRelation.slots, Request.valid, embed, one, Fin.ext_iff,
    and_assoc, and_left_comm, and_comm]
  constructor
  · rintro ⟨_, _, a, b, c, d, e, _⟩
    exact ⟨a, b, c, d, e⟩
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨embed r.seed, rfl, a, b, c, d, e, r.seed.isLt⟩

/-- Keep the plan input and proposed cell independent of the source request.
The five ordered groups bind both operands even with an arbitrary witness. -/
theorem native_iff (raw call : Json) (matched : Matches raw)
    (checked : SDKScalarRelation.checked call = Bool.true) (hash : Hash)
    (r : Request) (old given proposed : Fin 256) (after : NativeState.Machine) :
    Accepted raw call hash (embed r.expected) (embed old) (embed given) (embed proposed)
        r.privateFields after ↔
      r.valid ∧ given = r.expected ∧ proposed = r.expected ∧ after = successor (embed r.expected) := by
  rw [accepted_iff raw call matched checked _ _ _ _ _ _ _ (by exact Nat.le_of_lt_succ given.isLt)
    (by exact Nat.le_of_lt_succ proposed.isLt), slots_iff]
  simp [embed, Fin.ext_iff]

/-- Exact source and native observations, with independent candidate values.
Only the public result and the single total cell are represented here. -/
def SourceOutcome (ctx : EvalContext) (r : Request) (old : Fin 256) : Prop :=
  subject.entry.run ctx r.env (ledger old) =
    .ok ([("result", .uint 255 r.expected.val)], ledger r.expected)

def Soundness : Prop :=
  ∀ (raw call : Json), Matches raw → SDKScalarRelation.checked call = Bool.true →
    ∀ (hash : Hash) (ctx : EvalContext), ctx.modulus = Field.modulus →
    ∀ (r : Request) (old given proposed : Fin 256) (after : NativeState.Machine),
      Accepted raw call hash (embed r.expected) (embed old) (embed given) (embed proposed)
        r.privateFields after →
      SourceOutcome ctx r old ∧ given = r.expected ∧ proposed = r.expected ∧
        after = successor (embed r.expected)

def Completeness : Prop :=
  ∀ (raw call : Json), Matches raw → SDKScalarRelation.checked call = Bool.true →
    ∀ (hash : Hash) (ctx : EvalContext), ctx.modulus = Field.modulus →
    ∀ (r : Request) (old : Fin 256) (out : EvalEnv) (after : LedgerState),
      subject.entry.run ctx r.env (ledger old) = .ok (out, after) →
      out = [("result", .uint 255 r.expected.val)] ∧ after = ledger r.expected ∧
      Accepted raw call hash (embed r.expected) (embed old) (embed r.expected) (embed r.expected)
        r.privateFields (successor (embed r.expected))

end Noctium.SDKScalarVerification
