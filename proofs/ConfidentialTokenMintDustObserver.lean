import proofs.ConfidentialTokenMintChainPrivacy

/-! Model the public DUST projection of an authenticated sealed mint
transaction separately from its source state effects. The host must
authenticate the chain, inclusion and sealed bytes, check the standard
transaction's two-segment shape and supply the linked receipt and states.
The required fee comes from a separate calculation at the preparation snapshot. -/
namespace OpenZeppelinPort.ConfidentialTokenMintDustObserver

open Noctium Noctium.Verification AtomicPair
open ConfidentialTokenMintChainObserver (SuccessView successView)
open ConfidentialTokenMintPair (Endpoint)
open ConfidentialTokenMintPairRelease (Attempt result)

structure IncludedTransaction where
  chain : String
  transactionId : String
  extrinsicHash : String
  deriving DecidableEq

structure Receipt where
  transaction : IncludedTransaction
  contractIntent : IntentId
  calls : List Endpoint
  after : LedgerState × LedgerState

def Receipt.matches (r : Receipt) (a : Attempt) (next : Snapshot LedgerState LedgerState) : Prop :=
  r.contractIntent = a.id ∧ r.calls = [a.review.caller, a.review.token] ∧
    r.after = (next.caller, next.callee)

/-- The public fee contributions decoded from the funding segment. The
native shape check excludes other DUST spends and DUST registrations. -/
structure FundingSegment where
  transaction : IncludedTransaction
  index : Nat
  vFees : List Nat

structure DustSpend where
  count : Nat
  specks : Nat
  deriving DecidableEq

/-- The selected development funding producer admits at most eight positive
spends. This bound is specific to this funded mint replay. -/
def developmentMaxSpends : Nat := 8

abbrev Admitted (f : FundingSegment) (tx : IncludedTransaction) (cap : Nat) : Prop :=
  f.transaction = tx ∧ f.index = 2 ∧ 0 < f.vFees.length ∧
    f.vFees.length ≤ developmentMaxSpends ∧
    f.vFees.all (fun amount => decide (0 < amount)) = Bool.true ∧
    f.vFees.sum < 2 ^ 128 ∧ f.vFees.sum ≤ cap

def project (f : FundingSegment) (tx : IncludedTransaction) (cap : Nat) : Option DustSpend :=
  if Admitted f tx cap then some ⟨f.vFees.length, f.vFees.sum⟩ else none

private theorem length_le_positive_sum {amounts : List Nat}
    (positive : amounts.all (fun amount => decide (0 < amount)) = Bool.true) :
    amounts.length ≤ amounts.sum := by
  induction amounts with
  | nil => simp
  | cons head tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at positive
    simp only [List.length_cons, List.sum_cons]
    have bound := ih positive.2
    omega

/-- These are the aggregate bounds checked by the public report reader. The
lower bound on specks follows from the positive individual spends. -/
theorem projected_report_bounds {f : FundingSegment} {tx : IncludedTransaction} {cap : Nat}
    {paid : DustSpend} (projected : project f tx cap = some paid) :
    0 < paid.count ∧ paid.count ≤ developmentMaxSpends ∧
      paid.count ≤ paid.specks ∧ paid.specks ≤ cap := by
  unfold project at projected
  split at projected
  · rename_i valid
    obtain ⟨_, _, nonempty, count, positive, _, bounded⟩ := valid
    cases projected
    exact ⟨nonempty, count, length_le_positive_sum positive, bounded⟩
  · contradiction

noncomputable def observe (a : Attempt) (r : Receipt) (f : FundingSegment) (cap : Nat) :
    Option (SuccessView × DustSpend) := by
  classical
  exact do
    let next ← result a
    if r.matches a next then
      let paid ← project f r.transaction cap
      return (successView a next, paid)
    else none

theorem committed_observation {a : Attempt} {r : Receipt} {f : FundingSegment} {cap : Nat}
    {next : Snapshot LedgerState LedgerState}
    (ok : result a = some next) (bound : r.matches a next)
    (valid : Admitted f r.transaction cap) :
    observe a r f cap = some (successView a next, ⟨f.vFees.length, f.vFees.sum⟩) := by
  have projected : project f r.transaction cap = some ⟨f.vFees.length, f.vFees.sum⟩ := by
    unfold project
    exact ite_eq_left valid
  classical
  simp [observe, ok, bound, projected]

theorem refused {a : Attempt} (no : result a = none)
    (r : Receipt) (f : FundingSegment) (cap : Nat) : observe a r f cap = none := by
  classical
  simp [observe, no]

theorem crossed_transaction_refused (a : Attempt) (r : Receipt) (f : FundingSegment) (cap : Nat)
    (crossed : f.transaction ≠ r.transaction) : observe a r f cap = none := by
  classical
  cases committed : result a with
  | none => simp [observe, committed]
  | some next =>
    by_cases bound : r.matches a next <;> simp [observe, committed, bound, project, crossed]

/-- The native preparation check supplies the lower bound from a separate
fee calculation. The observation reports the sum of the sealed contributions. -/
theorem observed_spend_covers_required {a : Attempt} {r : Receipt} {f : FundingSegment}
    {cap required : Nat} {next : Snapshot LedgerState LedgerState}
    (ok : result a = some next) (bound : r.matches a next) (valid : Admitted f r.transaction cap)
    (covers : required ≤ f.vFees.sum) :
    ∃ released, observe a r f cap = some released ∧
      required ≤ released.2.specks ∧ released.2.specks ≤ cap :=
  ⟨_, committed_observation ok bound valid, covers, valid.2.2.2.2.2.2⟩

/-- Across two admitted committed runs, the source view and the two
aggregates determine the combined observation. No funding split is exposed
by this projection beyond the spend count and total. -/
theorem committed_two_run_iff {a b : Attempt} {ra rb : Receipt} {fa fb : FundingSegment}
    {ca cb : Nat} {x y : Snapshot LedgerState LedgerState}
    (left : result a = some x) (right : result b = some y)
    (raBound : ra.matches a x) (rbBound : rb.matches b y)
    (faValid : Admitted fa ra.transaction ca) (fbValid : Admitted fb rb.transaction cb) :
    observe a ra fa ca = observe b rb fb cb ↔
      ConfidentialTokenMintChainObserver.observe a = ConfidentialTokenMintChainObserver.observe b ∧
      fa.vFees.length = fb.vFees.length ∧ fa.vFees.sum = fb.vFees.sum := by
  rw [committed_observation left raBound faValid, committed_observation right rbBound fbValid,
    ConfidentialTokenMintChainObserver.committed left,
    ConfidentialTokenMintChainObserver.committed right]
  simp

section Fixture

open ConfidentialTokenMintPairExamples

private def attempt : Attempt := ⟨reviewed, identifier, Bool.true, ctx, intent, request, inputs, before⟩

private def receipt (label : String) : Receipt :=
  ⟨⟨"fixture chain", label, label ++ " extrinsic"⟩, identifier, [reviewed.caller, reviewed.token],
    (after.caller, after.callee)⟩

private def funding (label : String) (amounts : List Nat) : FundingSegment :=
  ⟨(receipt label).transaction, 2, amounts⟩

/-- These synthetic transactions can carry the same source pair while
contributing equal DUST totals with different spend counts. The observed
sum of ten also satisfies a separately supplied minimum of nine. -/
theorem same_pair_different_spend_count :
    observe attempt (receipt "a") (funding "a" [3, 7]) 12 =
      some (successView attempt after, ⟨2, 10⟩) ∧
    observe attempt (receipt "b") (funding "b" [10]) 12 =
      some (successView attempt after, ⟨1, 10⟩) ∧
    observe attempt (receipt "a") (funding "b" [10]) 12 = none ∧
    (9 : Nat) < (10 : Nat) := by
  have committed : result attempt = some after := commit_at_cap
  exact ⟨committed_observation committed ⟨rfl, rfl, rfl⟩ (by decide),
    committed_observation committed ⟨rfl, rfl, rfl⟩ (by decide),
    crossed_transaction_refused _ _ _ _ (by decide), by decide⟩

/-- The development maximum still admits eight positive contributions.
The same projection refuses nine spends, a zero contribution, and a sum
above UInt128. -/
theorem development_spend_boundary :
    project (funding "a" (List.replicate 8 1)) (receipt "a").transaction (10 ^ 22) =
      some ⟨8, 8⟩ ∧
    project (funding "a" (List.replicate 9 1)) (receipt "a").transaction (10 ^ 22) = none ∧
    project (funding "a" [3, 0, 7]) (receipt "a").transaction (10 ^ 22) = none ∧
    project (funding "a" [2 ^ 128 - 1, 1]) (receipt "a").transaction (2 ^ 128 - 1) = none := by
  decide

end Fixture

end OpenZeppelinPort.ConfidentialTokenMintDustObserver
