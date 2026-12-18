import proofs.SDKPairArgumentsPolicy
import proofs.SDKPairArgumentsImpact

namespace Noctium.SDKPairArgumentsVerification

open Lean Verification NativeRelation SDKPairArgumentsImpact

def embed (x : Fin 256) : Scalar :=
  ⟨x.val, Nat.lt_trans x.isLt (by decide)⟩

/-- Only the request occupies the two committed argument slots. The provider
reply stays in the independent private input stream. -/
def committedFields (r : Request) : List Scalar :=
  [embed r.request.amount, bit r.request.okay]

def privateFields (r : Request) : List Scalar :=
  [embed r.answer.amount, bit r.answer.okay]

/-- The caller supplies this binding. ZKIR checks the argument ranges but
accepts other well-typed requests. No commitment opening is verified here. -/
def HeaderMatches (r : Request) (header : List Scalar) : Prop :=
  some (header.map fun x => Value.native x.val) =
    (selectedArguments r.env).map (List.map Prod.snd)

/-- Observe the entrypoint return in declaration order, separately from the
two circuit outputs. This observation does not authenticate a receipt. -/
def ReturnMatches (out : EvalEnv) (returns : List Scalar) : Prop :=
  returns.map (fun x => some (Value.uint 255 x.val)) =
    subject.entry.returns.map (fun ret => out.lookup ret.name)

theorem header_iff (r : Request) (header : List Scalar) :
    HeaderMatches r header ↔ header = committedFields r := by
  have projected : selectedArguments r.env = some (arguments r) := by rfl
  have coded : (arguments r).map Prod.snd =
      (committedFields r).map (fun x => Value.native x.val) := by
    cases h : r.request.okay <;> simp [arguments, committedFields, h, embed, bit, zero, one]
  unfold HeaderMatches
  rw [projected, Option.map_some, coded, Option.some.injEq]
  exact List.map_inj_right (fun _ _ h => Fin.ext (Value.native.inj h))

theorem return_iff (expected : Fin 256) (returns : List Scalar) :
    ReturnMatches (result expected) returns ↔ returns = [embed expected] := by
  change returns.map (fun x => some (Value.uint 255 x.val)) =
    [embed expected].map (fun x => some (Value.uint 255 x.val)) ↔ _
  exact List.map_inj_right (fun _ _ h => Fin.ext (Value.uint.inj (Option.some.inj h)).2)

private theorem private_iff (r : Request) :
    privateFields r = [embed r.expected, one] ↔ r.valid := by
  simp only [privateFields, List.cons.injEq, and_true, SDKPairWitnessVerification.Request.valid]
  have flag : bit r.answer.okay = one ↔ r.answer.okay = Bool.true := by
    cases r.answer.okay <;> simp [bit, zero_ne_one]
  rw [flag]
  simp [embed, Fin.ext_iff]

/-- The raw header, observed return vector, plan operands and successor vary
independently. Source alignment of the header is an explicit conjunct. -/
theorem native_iff (raw call : Json) (matched : Matches raw)
    (checked : SDKPairArgumentsRelation.checked call = Bool.true) (hash : Hash)
    (r : Request) (old given proposed : Fin 256) (header returns : List Scalar)
    (after : NativeState.Machine) :
    HeaderMatches r header ∧
      Accepted raw call hash (embed r.expected) (embed old) (embed given) (embed proposed)
        header (privateFields r) returns after ↔
      header = committedFields r ∧ r.valid ∧ returns = [embed r.expected] ∧
        given = r.expected ∧ proposed = r.expected ∧ after = successor (embed r.expected) := by
  rw [header_iff, accepted_iff raw call matched checked _ _ _ _ _ _ _ _ _
    (Nat.le_of_lt_succ given.isLt) (Nat.le_of_lt_succ proposed.isLt), private_iff]
  have byte : (embed r.expected).val < 256 := r.expected.isLt
  have bounded : ∃ a b : Scalar, a.val < 256 ∧ b.val < 2 ∧ committedFields r = [a, b] := by
    refine ⟨embed r.request.amount, bit r.request.okay, r.request.amount.isLt, ?_, rfl⟩
    cases r.request.okay <;> decide
  simp only [byte, true_and, and_congr_right_iff]
  intro bound
  rw [bound, iff_true_intro bounded, true_and]
  simp [embed, Fin.ext_iff]

def Soundness : Prop :=
  ∀ (raw call : Json), Matches raw → SDKPairArgumentsRelation.checked call = Bool.true →
    ∀ (hash : Hash) (ctx : EvalContext), ctx.modulus = Field.modulus →
    ∀ (r : Request) (old given proposed : Fin 256) (header returns : List Scalar)
      (after : NativeState.Machine),
      HeaderMatches r header →
      Accepted raw call hash (embed r.expected) (embed old) (embed given) (embed proposed)
        header (privateFields r) returns after →
      subject.entry.run ctx r.env (ledger old) = .ok (result r.expected, ledger r.expected) ∧
        header = committedFields r ∧ ReturnMatches (result r.expected) returns ∧
        returns = [embed r.expected] ∧ given = r.expected ∧ proposed = r.expected ∧
        after = successor (embed r.expected)

def Completeness : Prop :=
  ∀ (raw call : Json), Matches raw → SDKPairArgumentsRelation.checked call = Bool.true →
    ∀ (hash : Hash) (ctx : EvalContext), ctx.modulus = Field.modulus →
    ∀ (r : Request) (old : Fin 256) (out : EvalEnv) (after : LedgerState),
      subject.entry.run ctx r.env (ledger old) = .ok (out, after) →
      out = result r.expected ∧ after = ledger r.expected ∧
        HeaderMatches r (committedFields r) ∧ ReturnMatches out [embed r.expected] ∧
        Accepted raw call hash (embed r.expected) (embed old) (embed r.expected) (embed r.expected)
          (committedFields r) (privateFields r) [embed r.expected] (successor (embed r.expected))

end Noctium.SDKPairArgumentsVerification
