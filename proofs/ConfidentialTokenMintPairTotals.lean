import proofs.ConfidentialTokenMintPairCredits

namespace OpenZeppelinPort.ConfidentialTokenMintPairTotals

open Noctium
open ConfidentialTokenMintPairHistory
open ConfidentialTokenMintPairCredits (credits)
open ConfidentialTokenMintPairRelease (result)
open ConfidentialTokenMintCaller (countCell)
open ConfidentialTokenMintSupply (uint128Max)

/-- Include each submitted recipient once. A recipient with only failed
attempts contributes zero. No authenticated registry enumeration is needed. -/
def accounts : List Submission → List (List Nat)
  | [] => []
  | q :: qs =>
    let rest := accounts qs
    if q.request.recipient ∈ rest then rest else q.request.recipient :: rest

theorem listed (qs : List Submission) :
    (accounts qs).Nodup ∧ ∀ q ∈ qs, q.request.recipient ∈ accounts qs := by
  induction qs with
  | nil => simp [accounts]
  | cons q qs ih =>
    obtain ⟨unique, all⟩ := ih
    rw [accounts]
    split
    · exact ⟨unique, List.forall_mem_cons.mpr ⟨by assumption, all⟩⟩
    · exact ⟨List.nodup_cons.mpr ⟨by assumption, unique⟩,
        List.forall_mem_cons.mpr ⟨List.mem_cons_self ..,
          fun _ mem => List.mem_cons_of_mem _ (all _ mem)⟩⟩

def total (ctx : EvalContext) (d : Deployment) (xs : List (List Nat))
    (qs : List Submission) (s : State) :=
  (xs.map fun a => (credits ctx d a qs s).sum).sum

private theorem step (ctx : EvalContext) (d : Deployment) (q : Submission) (qs : List Submission)
    (s t : State) (ok : result (attempt ctx d q s) = some t)
    (xs : List (List Nat)) (unique : xs.Nodup) :
    total ctx d xs (q :: qs) s =
      (if q.request.recipient ∈ xs then q.request.value else 0) + total ctx d xs qs t := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    have rest := ih tail
    simp only [total, List.map_cons, List.sum_cons, credits, ok, List.mem_cons] at rest ⊢
    by_cases same : a = q.request.recipient
    · subst a
      simp [fresh, rest, Nat.add_assoc]
    · simp [same, Ne.symm same, rest, Nat.add_left_comm]

theorem reconcile (ctx : EvalContext) (d : Deployment) (xs : List (List Nat))
    (qs : List Submission) (s : State) (unique : xs.Nodup)
    (complete : ∀ q ∈ qs, q.request.recipient ∈ xs) :
    total ctx d xs qs s = ((executeAll ctx d qs s).1.map Prod.snd).sum := by
  induction qs generalizing s with
  | nil =>
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have h := ih (List.nodup_cons.mp unique).2 (by simp)
      simpa [total, credits, executeAll] using h
  | cons q qs ih =>
    obtain ⟨included, others⟩ := List.forall_mem_cons.mp complete
    cases h : result (attempt ctx d q s) with
    | none =>
      rw [(refused h qs).2, ← ih s others]
      simp only [total, credits, h]
    | some t =>
      rw [step ctx d q qs s t h xs unique, ite_eq_left included, ih t others, executeAll, h]
      rfl

/-- Sum the accepted credits by account and recover the public supply delta.
Counts use the accepted log length, so a zero mint still counts once. -/
theorem supply (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (d : Deployment) (qs : List Submission) (s : State) (count old : Nat)
    (stored : s.caller.trees.lookup "issuanceCount" = some (countCell count))
    (room : count ≤ 2^64-1)
    (supplyAt : s.callee.cells.lookup "totalSupply" = some (.uint uint128Max old))
    (bounded : old ≤ uint128Max) :
    let out := executeAll ctx d qs s
    out.2.caller.trees.lookup "issuanceCount" = some (countCell (count + out.1.length)) ∧
    out.2.callee.cells.lookup "totalSupply" =
      some (.uint uint128Max (old + total ctx d (accounts qs) qs s)) := by
  obtain ⟨unique, all⟩ := listed qs
  obtain ⟨counted, _, updated, _⟩ := accounting modulus d qs s count old stored room supplyAt bounded
  rw [reconcile ctx d _ qs s unique all]
  exact ⟨counted, updated⟩

end OpenZeppelinPort.ConfidentialTokenMintPairTotals
