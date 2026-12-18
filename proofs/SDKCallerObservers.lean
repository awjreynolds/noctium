import proofs.SDKPairCallerOperation

/-! PairCaller.forward exposes the route cell on both success and failure.
A successful inspection also exposes the claim's destination, selector and
digest. The refusal projection suppresses error text. No foreign dispatch,
settlement or cryptographic hiding or binding assumption enters the model.
The synthetic oracles below separate possible observations. -/
namespace Noctium.SDKCallerObservers

open Lean Verification NativeRelation SDKPairComposition SDKPairCallerVerification

def publicView (ctx : EvalContext) (route : List Nat) (f : Forward) :=
  (route, (evaluate ctx f route).toOption)

/-- The source release records a successful hash response, even if the
integer is too large for a claim. Only canonical digests are published. -/
def published (ctx : EvalContext) (f : Forward) : Option Nat :=
  (release ctx f).filter fun d => decide (d < Field.modulus)

theorem publication (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (route : List Nat) (ok : Address route) (f : Forward) :
    publicView ctx route f =
      (route, (published ctx f).map fun d => (route, operation, d)) := by
  rw [publicView, evaluation ctx modulus f route ok]
  unfold claim published release
  cases ctx.transientHash f.fields with
  | error => rfl
  | ok d =>
    by_cases small : d < Field.modulus
    · simp [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.toOption, modulus,
        Nat.not_le_of_lt small, Option.filter, small]
    · simp [Bind.bind, Except.bind, Except.toOption, modulus, Nat.le_of_not_lt small, Option.filter, small]
      rfl

/-- Extend the successful, fixed-route source policy to independent public
routes and arbitrary hash responses, merging all refusal reasons. -/
theorem public_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (xs ys : List Nat) (left : Address xs) (right : Address ys) (a b : Forward) :
    publicView ctx xs a = publicView ctx ys b ↔
      xs = ys ∧ published ctx a = published ctx b := by
  rw [publication ctx modulus xs left a, publication ctx modulus ys right b]
  constructor
  · intro h
    have digest := congrArg (fun obs : Option Observation => obs.map (·.2.2)) (Prod.mk.inj h).2
    exact ⟨(Prod.mk.inj h).1, by simpa [Function.comp_def] using digest⟩
  · rintro ⟨rfl, same⟩
    rw [same]

/-- The hash provider receives the exact opening and the three private
values, even if it later declines to issue a digest. -/
theorem oracle_input_iff (a b : Forward) : a.fields = b.fields ↔ a = b := by
  obtain ⟨opening, ⟨amount, flag⟩, expected⟩ := a
  obtain ⟨other, ⟨amountB, flagB⟩, expectedB⟩ := b
  cases flag <;> cases flagB <;> simp [Forward.fields, Fin.ext_iff]

def withOracle (oracle : List Nat → Except String Nat) : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused", transientHash := oracle}

/-- A constant response erases even an opening change in this projection.
Selecting the first field reveals the opening exactly, regardless of the
remaining private inputs. Neither oracle models the production hash. -/
theorem opening_visibility (route : List Nat) (ok : Address route) (a b : Forward) :
    let shared := withOracle (fun _ => .ok 42)
    let first := withOracle (fun xs => .ok (xs.headD 0))
    publicView shared route a = publicView shared route b ∧
      (publicView first route a = publicView first route b ↔ a.opening = b.opening) := by
  intro shared first
  rw [public_iff shared rfl route route ok ok, public_iff first rfl route route ok ok]
  have selected (f : Forward) : published first f = some f.opening.val := by
    simp [published, release, first, withOracle, Forward.fields, Except.toOption, f.opening.isLt]
  rw [selected a, selected b]
  exact ⟨⟨rfl, rfl⟩, by simp [Fin.ext_iff]⟩

/-- A partial response makes one chosen input identifiable from the
success bit alone, despite a fixed digest on every success. -/
theorem selective_failure (route : List Nat) (ok : Address route) (chosen f : Forward) :
    let ctx := withOracle fun xs => if xs = chosen.fields then .ok 0 else .error "refused"
    (publicView ctx route f).2.isSome = Bool.true ↔ f = chosen := by
  intro ctx
  rw [publication ctx rfl route ok f]
  by_cases same : f = chosen
  · subst f
    simp [published, release, withOracle, ctx, Except.toOption, show 0 < Field.modulus by decide]
  · simp [published, release, withOracle, ctx, Except.toOption, oracle_input_iff, same]

/-- A noncanonical integer is a response to the hash query. It produces
the same public refusal as an error, outside the successful source policy. -/
theorem noncanonical_refusal (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (route : List Nat) (ok : Address route) (a b : Forward) (n : Nat) (msg : String)
    (large : Field.modulus ≤ n) (bad : ctx.transientHash a.fields = .ok n)
    (failed : ctx.transientHash b.fields = .error msg) :
    release ctx a ≠ release ctx b ∧ publicView ctx route a = publicView ctx route b ∧
      (publicView ctx route a).2 = none := by
  rw [publication ctx modulus route ok a, publication ctx modulus route ok b]
  simp [published, release, bad, failed, Except.toOption, large]

open SDKPairCallerImpact (Trace transcript trace encoding Matches)
open SDKPairCallerRelation (selectorBytes)

/-- The source and decoded selectors are the domain-separated hash of the
actual callee entrypoint name. The equality is independent of dispatch. -/
theorem claim_selector :
    selectorBytes = operation ∧
      operation = EntryPointHash.hash SDKPairArgumentsVerification.subject.entry.name := by
  refine ⟨rfl, ?_⟩
  change operation = EntryPointHash.hash "claim"
  decide +kernel

/-- All twelve groups fix both route limbs and the digest. Canonical Bytes32
encoding recovers the full public route, including its last byte. -/
theorem transcript_iff (xs ys : List Nat) (left : Address xs) (right : Address ys)
    (first second : Scalar) :
    transcript xs xs selectorBytes first = transcript ys ys selectorBytes second ↔
      xs = ys ∧ first = second := by
  constructor
  · intro h
    simp only [transcript, List.cons.injEq, and_true, true_and] at h
    obtain ⟨⟨hi, lo⟩, _, _, digest⟩ := h
    exact ⟨(encoding left).2.2.symm.trans (by rw [hi, lo, (encoding right).2.2]), digest⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def nativeView (route : List Nat) (obs : Trace) :=
  transcript route obs.target obs.selector obs.commitment

theorem native_iff (plan call : Json) (matched : Matches plan)
    (checked : SDKPairCallerRelation.checked call = Bool.true) (hash : Hash)
    (xs ys : List Nat) (left : Address xs) (right : Address ys)
    (a b : Forward) (first second : Trace)
    (runA : Inspected plan call hash xs a first) (runB : Inspected plan call hash ys b second) :
    nativeView xs first = nativeView ys second ↔
      xs = ys ∧ hash (privateFields a) = hash (privateFields b) := by
  rw [(SDKPairCallerVerification.native_iff plan call matched checked hash xs left a first).mp runA,
    (SDKPairCallerVerification.native_iff plan call matched checked hash ys right b second).mp runB]
  exact transcript_iff xs ys left right _ _

/-- Transport the actual source policy to the public groups under per-call
oracle agreement. This implication requires successful canonical responses.
No equality of the private openings or of the remaining inputs is assumed. -/
theorem policy_transfer (plan call : Json) (matched : Matches plan)
    (checked : SDKPairCallerRelation.checked call = Bool.true) (hash : Hash)
    (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (xs ys : List Nat) (left : Address xs) (right : Address ys)
    (a b : Forward) (agreeA : HashAgrees ctx hash a) (agreeB : HashAgrees ctx hash b)
    (first second : Trace)
    (runA : Inspected plan call hash xs a first) (runB : Inspected plan call hash ys b second) :
    (nativeView xs first = nativeView ys second ↔
      xs = ys ∧ release ctx a = release ctx b) ∧
    (publicView ctx xs a = publicView ctx ys b ↔ nativeView xs first = nativeView ys second) := by
  have publicA := (soundness plan call matched checked hash ctx modulus xs left a agreeA first runA).1
  have publicB := (soundness plan call matched checked hash ctx modulus ys right b agreeB second runB).1
  have groups : nativeView xs first = nativeView ys second ↔
      xs = ys ∧ release ctx a = release ctx b := by
    rw [native_iff plan call matched checked hash xs ys left right a b first second runA runB]
    unfold HashAgrees at agreeA agreeB
    simp [release, agreeA, agreeB, Except.toOption, Fin.ext_iff]
  refine ⟨groups, ?_⟩
  rw [groups, publicView, publicView, publicA, publicB, Prod.mk.injEq]
  apply and_congr_right
  intro equal
  subst ys
  rw [Except.toOption, Except.toOption, Option.some.injEq]
  exact privacy ctx modulus xs left a b _ _ publicA publicB

end Noctium.SDKCallerObservers
