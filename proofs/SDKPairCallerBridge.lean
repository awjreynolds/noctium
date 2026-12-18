import proofs.SDKPairCallerPolicy
import proofs.SDKPairCallerImpact

namespace Noctium.SDKPairCallerVerification

open Lean Verification NativeRelation SDKPairComposition
open SDKPairCallerImpact (Matches Trace Accepted trace)

def embed (x : Fin 256) : Scalar :=
  ⟨x.val, Nat.lt_trans x.isLt (by decide)⟩

def privateFields (f : Forward) : List Scalar :=
  [f.opening, embed f.request.amount, bit f.request.okay, embed f.expected]

theorem fields_exact (f : Forward) : (privateFields f).map Fin.val = f.fields := by
  cases h : f.request.okay <;> simp [privateFields, Forward.fields, embed, h, bit, zero, one]

/-- This assumption concerns one invocation only. The source oracle returns
a canonical digest equal to the native hash of these four ordered fields. -/
def HashAgrees (ctx : EvalContext) (hash : Hash) (f : Forward) : Prop :=
  ctx.transientHash f.fields = .ok (hash (privateFields f)).val

def Inspected (raw call : Json) (hash : Hash) (route : List Nat) (f : Forward) (obs : Trace) : Prop :=
  Accepted raw call hash route f.opening (embed f.request.amount) (bit f.request.okay)
    (embed f.expected) obs

theorem native_iff (raw call : Json) (matched : Matches raw)
    (checked : SDKPairCallerRelation.checked call = Bool.true)
    (hash : Hash) (route : List Nat) (ok : Address route) (f : Forward) (obs : Trace) :
    Inspected raw call hash route f obs ↔ obs = trace route (hash (privateFields f)) := by
  obtain ⟨hi, lo, _⟩ := SDKPairCallerImpact.encoding (bytes := route) ok
  have flag : bit f.request.okay = zero ∨ bit f.request.okay = one := by
    cases f.request.okay <;> simp [bit]
  unfold Inspected
  rw [SDKPairCallerImpact.accepted_iff raw call matched checked hash route ok]
  exact and_iff_right ⟨f.request.amount.isLt, flag, f.expected.isLt, hi, lo⟩

def Soundness : Prop :=
  ∀ (raw call : Json), Matches raw → SDKPairCallerRelation.checked call = Bool.true →
    ∀ (hash : Hash) (ctx : EvalContext), ctx.modulus = Field.modulus →
    ∀ (route : List Nat), Address route →
    ∀ (f : Forward), HashAgrees ctx hash f →
    ∀ (obs : Trace), Inspected raw call hash route f obs →
      evaluate ctx f route = .ok (obs.target, obs.selector, obs.commitment.val) ∧
      obs = trace route (hash (privateFields f)) ∧
      (privateFields f).map Fin.val = f.fields ∧
      caller.run ctx f.env (routeState route) =
        .error "reference evaluator does not execute cross-contract claims"

def Completeness : Prop :=
  ∀ (raw call : Json), Matches raw → SDKPairCallerRelation.checked call = Bool.true →
    ∀ (hash : Hash) (ctx : EvalContext), ctx.modulus = Field.modulus →
    ∀ (route : List Nat), Address route →
    ∀ (f : Forward), HashAgrees ctx hash f →
    ∀ (target op : List Nat) (digest : Nat),
      evaluate ctx f route = .ok (target, op, digest) →
      ∃ obs : Trace, Inspected raw call hash route f obs ∧
        obs.target = target ∧ obs.selector = op ∧ obs.commitment.val = digest

end Noctium.SDKPairCallerVerification
