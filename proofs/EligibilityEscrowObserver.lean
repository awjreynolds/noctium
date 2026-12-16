import proofs.EligibilityEscrowPairHistory
import proofs.EligibilityEscrowHeaders

/-! A chain observer sees the two complete proof statements of a committed
escrow release. Fix the entering state, but allow different credentials,
openings, previews and failed attempts. No hash injectivity is assumed. -/
namespace Noctium.EligibilityEscrowObserver

open Verification NativeRelation EligibilityEscrowPair EligibilityEscrowHeaders
open EscrowVaultAddress (high low)

abbrev Fields := List Scalar × List Scalar

structure Headers where
  vaultBinding : Scalar
  vaultDigest : Scalar
  registryBinding : Scalar
  registryDigest : Scalar
  deriving DecidableEq

def extract : Fields → Option Headers
  | (a :: b :: _, c :: d :: _) => some ⟨a, b, c, d⟩
  | _ => none

/-- The child commitment occurs in both the authorization header and
the vault claim. The other payload fields follow from the starting state. -/
def expand (s : State) (x : Headers) : Fields :=
  (x.vaultBinding :: x.vaultDigest ::
    (EscrowVaultExecution.transcript (high s.address) (low s.address)
      EscrowVaultSelector.low x.registryDigest s.locked zero s.registered).flatten,
   x.registryBinding :: x.registryDigest ::
    (NativeState.groups (EligibilityRegistryImpact.operations
      s.registered s.registeredTag s.used)).flatten)

theorem dimensions (s : State) (x : Headers) :
    (expand s x).1.length = 87 ∧ (expand s x).2.length = 40 := by
  constructor <;> rfl

theorem extract_expand (s : State) (x : Headers) : extract (expand s x) = some x := rfl

/-- Each observation comes from the linked preview of both verified operations.
The call metadata and the private witnesses need not coincide across runs. -/
structure Report (ctx : EvalContext) (h : Hash) (a : Artifacts)
    (s : State) (q : Request) (fields : Fields) where
  evidence : Evidence
  agreement : Agreement ctx h q
  verified : Verified a h q s evidence
  vaultAddress : EscrowVaultAddress.Address
  caller : Call
  child : Call
  identities : Identities caller child s vaultAddress
  vaultPreview : Preview caller (payout s evidence)
  registryPreview : Preview child evidence.groups
  opening : Scalar
  digest : Scalar
  callerNonzero : opening ≠ zero
  childNonzero : q.opening ≠ zero
  hashed : ctx.transientHash [opening.val] = .ok digest.val
  observed : linked ctx q s vaultAddress opening caller child = some fields

variable {ctx : EvalContext} {h : Hash} {a : Artifacts} {s : State}
  {q r : Request} {xs ys : Fields}

theorem reconstruct (report : Report ctx h a s q xs) :
    (extract xs).map (expand s) = some xs := by
  have linkedOk := linked_statements report.agreement report.verified report.identities
    report.vaultPreview report.registryPreview report.opening report.digest
    report.callerNonzero report.childNonzero report.hashed
  have result := Option.some.inj (report.observed.symm.trans linkedOk)
  have eligible := (verified_iff a h q s).mp ⟨_, report.verified⟩
  have registry := (native_successors report.agreement report.verified).2.2.2.2.2.2.transcript
  obtain ⟨_, sel, _, amount, prior, recipient, _⟩ :=
    (EscrowVaultOperation.preservation a.vaultChecked h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
      report.verified.release
  rw [result]
  generalize ImpactBindingInput.bindingInput report.vaultPreview.serialized = vb
  generalize ImpactBindingInput.bindingInput report.registryPreview.serialized = rb
  unfold payout
  rw [sel, amount, prior, recipient, ← eligible.2.1, registry]
  rfl

theorem fields_eq_iff (left : Report ctx h a s q xs) (right : Report ctx h a s r ys) :
    xs = ys ↔ extract xs = extract ys := by
  refine ⟨congrArg extract, fun same => ?_⟩
  have eq := reconstruct left
  rw [same, reconstruct right] at eq
  exact (Option.some.inj eq).symm

/-- Only committed statements and the two final ledgers are visible.
The publication function provides fields for a winning submission only. -/
def observe (ctx : EvalContext) (s : State) (items : List Submission)
    (publish : Submission → Fields) : List Fields × Owners :=
  let result := executeAll ctx items s.before
  (result.1.map publish, result.2)

def summary (observed : List Fields × Owners) : Option Headers :=
  observed.1.head?.bind extract

def restore (s : State) : Option Headers → List Fields × Owners
  | none => ([], s.before)
  | some headers => ([expand s headers], publicPayout s)

/-- No preview is required for a failed attempt. In particular, a missing
statement for a successful attempt cannot stand in for a rejected call. -/
structure History (ctx : EvalContext) (h : Hash) (a : Artifacts) (s : State)
    (items : List Submission) (publish : Submission → Fields) : Prop where
  agree : ∀ item ∈ items, Agreement ctx h item.1
  reported : ∀ item ∈ (executeAll ctx items s.before).1,
    Nonempty (Report ctx h a s item.1 (publish item))

variable {items : List Submission} {publish : Submission → Fields}

theorem restore_history (positive : 0 < s.locked.val) (bound : s.locked.val < 2^64)
    (history : History ctx h a s items publish) :
    restore s (summary (observe ctx s items publish)) = observe ctx s items publish := by
  have first := first_qualified a s positive bound items history.agree
  unfold observe
  rw [first]
  cases winner : items.find? (qualifies h s) with
  | none => rfl
  | some item =>
    have committed : item ∈ (executeAll ctx items s.before).1 := by
      rw [first, winner]
      exact List.mem_cons_self
    obtain ⟨report⟩ := history.reported item committed
    obtain ⟨headers, seen, same⟩ := Option.map_eq_some_iff.mp (reconstruct report)
    have eligible := (verified_iff a h item.1 s).mp ⟨_, report.verified⟩
    change restore s (extract (publish item)) = ([publish item], s.after item.1)
    rw [seen, restore, same]
    simp only [publicPayout, State.after, eligible.2.1]

/-- Equality of all committed fields and both final ledgers is equivalent
to observing the same optional pair of two-field headers. -/
theorem history_eq_iff {other : List Submission} {publish' : Submission → Fields}
    (positive : 0 < s.locked.val) (bound : s.locked.val < 2^64)
    (left : History ctx h a s items publish) (right : History ctx h a s other publish') :
    observe ctx s items publish = observe ctx s other publish' ↔
    summary (observe ctx s items publish) = summary (observe ctx s other publish') := by
  refine ⟨congrArg summary, fun same => ?_⟩
  exact (restore_history positive bound left).symm.trans
    ((congrArg (restore s) same).trans (restore_history positive bound right))

end Noctium.EligibilityEscrowObserver
