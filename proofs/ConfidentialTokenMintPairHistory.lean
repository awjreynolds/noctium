import proofs.ConfidentialTokenMintPairRelease

/-! Serial source execution for one reviewed caller and token deployment.
The host authenticates the endpoints, identifiers, entering snapshot and
decision. No intervening writes occur outside this sequence. Each attempt
receives the actual preceding state, including every spent identifier. -/
namespace OpenZeppelinPort.ConfidentialTokenMintPairHistory

open Noctium Noctium.Verification AtomicPair
open ConfidentialTokenMintCaller (Request countCell run_success)
open ConfidentialTokenMintPair (Endpoint Intent agrees calls applyReviewed)
open ConfidentialTokenMintInputCompleteness (Inputs bounds of_run)
open ConfidentialTokenMintSupply (mint_run_steps mint_run_success uint128Max)
open ConfidentialTokenMintPairRelease (Attempt result)

abbrev State := Snapshot LedgerState LedgerState

structure Deployment where
  caller : Endpoint
  token : Endpoint

structure Submission where
  reviewedId : IntentId
  id : IntentId
  accepted : _root_.Bool
  intent : Intent
  request : Request
  inputs : Inputs

def attempt (ctx : EvalContext) (d : Deployment) (q : Submission) (s : State) : Attempt :=
  ⟨⟨d.caller, d.token, q.reviewedId⟩, q.id, q.accepted, ctx, q.intent, q.request, q.inputs, s⟩

/-- The log lists committed identifiers and caller amounts in execution order.
A refused submission contributes neither a log item nor a state update. -/
def executeAll (ctx : EvalContext) (d : Deployment) :
    List Submission → State → List (IntentId × Nat) × State
  | [], s => ([], s)
  | q :: qs, s => match result (attempt ctx d q s) with
    | none => executeAll ctx d qs s
    | some t =>
      let rest := executeAll ctx d qs t
      ((q.id, q.request.value) :: rest.1, rest.2)

variable {ctx : EvalContext} {d : Deployment} {q : Submission} {s t : State}

theorem refused (no : result (attempt ctx d q s) = none) (qs : List Submission) :
    applyReviewed ⟨d.caller,d.token,q.reviewedId⟩ q.id q.accepted ctx q.intent q.request q.inputs s = s ∧
    executeAll ctx d (q :: qs) s = executeAll ctx d qs s := by
  refine ⟨?_, by rw [executeAll, no]⟩
  change (result (attempt ctx d q s)).getD s = s
  rw [no]
  rfl

/-- Freshness holds even if the entering spent list has duplicates. -/
theorem spent_history (ctx : EvalContext) (d : Deployment) (qs : List Submission) (s : State) :
    let out := executeAll ctx d qs s
    let ids := out.1.map Prod.fst
    out.2.spent = ids.reverse ++ s.spent ∧ ids.Nodup ∧
      ∀ id ∈ ids, id ∉ s.spent := by
  induction qs generalizing s with
  | nil => simp [executeAll]
  | cons q qs ih =>
    cases h : result (attempt ctx d q s) with
    | none => rw [(refused h qs).2]; exact ih s
    | some next =>
      obtain ⟨_, fresh, spent, _⟩ := (committed _).mp h
      change q.id ∉ s.spent at fresh
      change next.spent = q.id :: s.spent at spent
      obtain ⟨order, unique, disjoint⟩ := ih next
      rw [spent] at order disjoint
      rw [executeAll, h]
      dsimp only
      rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      refine ⟨order, List.nodup_cons.mpr ⟨?_, unique⟩, ?_⟩
      · intro mem
        exact disjoint _ mem (List.mem_cons_self ..)
      · intro id mem
        rcases List.mem_cons.mp mem with rfl | seen
        · exact fresh
        · exact fun old => disjoint id seen (List.mem_cons_of_mem _ old)

/-- A committed ID is permanently unavailable. Intervening accepted or refused
calls and changing the later request, review or host decision cannot revive it. -/
theorem replay_after (ok : result (attempt ctx d q s) = some t)
    (between : List Submission) (retry : Submission) (same : retry.id = q.id) :
    let current := (executeAll ctx d between t).2
    result (attempt ctx d retry current) = none ∧
      applyReviewed ⟨d.caller,d.token,retry.reviewedId⟩ retry.id retry.accepted
        ctx retry.intent retry.request retry.inputs current = current := by
  intro current
  have spent : t.spent = q.id :: s.spent := ((committed _).mp ok).2.2.1
  have seen : retry.id ∈ current.spent := by
    unfold current
    rw [(spent_history ctx d between t).1, spent, same]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have no : result (attempt ctx d retry current) = none := by
    cases h : result (attempt ctx d retry current) with
    | none => rfl
    | some _ => exact False.elim (((committed _).mp h).2.1 seen)
  exact ⟨no, (refused no []).1⟩

private theorem advance (ok : result (attempt ctx d q s) = some t)
    (modulus : ctx.modulus = Field.modulus) {count supply : Nat}
    (stored : s.caller.trees.lookup "issuanceCount" = some (countCell count))
    (supplyAt : s.callee.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bounded : supply ≤ uint128Max) :
    t.caller.trees.lookup "issuanceCount" = some (countCell (count + 1)) ∧
    count + 1 ≤ 2^64 - 1 ∧
    t.callee.cells.lookup "totalSupply" = some (.uint uint128Max (supply + q.request.value)) ∧
    supply + q.request.value ≤ uint128Max := by
  obtain ⟨same, _, outputs, caller, _, minted⟩ := calls ok
  obtain ⟨_, n, previous, room, _, updated⟩ := run_success caller
  change s.caller.trees.lookup "issuanceCount" = some (countCell n) at previous
  rw [stored] at previous
  cases previous
  simp only [agrees, decide_eq_true_eq] at same
  have amount : q.request.value = q.inputs.value := same.2.2.2.2.2.2
  have circuit := (mint_run_steps ctx q.inputs.source s.callee outputs t.callee minted).2.1
  have width := (bounds (i := q.inputs) modulus (of_run circuit)).amount
  obtain ⟨fits, written, _⟩ := mint_run_success ctx q.inputs.source s.callee outputs t.callee
    supply q.inputs.value modulus supplyAt rfl bounded width minted
  rw [amount]
  exact ⟨updated, room, written, fits⟩

/-- Both public counters follow the same accepted subsequence. Zero-value
mints count as issuances. The callee circuit supplies the input width bound. -/
theorem accounting (modulus : ctx.modulus = Field.modulus) (d : Deployment)
    (qs : List Submission) (s : State) (count supply : Nat)
    (stored : s.caller.trees.lookup "issuanceCount" = some (countCell count))
    (room : count ≤ 2^64 - 1)
    (supplyAt : s.callee.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bounded : supply ≤ uint128Max) :
    let out := executeAll ctx d qs s
    let total := (out.1.map Prod.snd).sum
    out.2.caller.trees.lookup "issuanceCount" = some (countCell (count + out.1.length)) ∧
    count + out.1.length ≤ 2^64 - 1 ∧
    out.2.callee.cells.lookup "totalSupply" = some (.uint uint128Max (supply + total)) ∧
    supply + total ≤ uint128Max := by
  induction qs generalizing s count supply with
  | nil => exact ⟨stored, room, supplyAt, bounded⟩
  | cons q qs ih =>
    cases h : result (attempt ctx d q s) with
    | none => rw [(refused h qs).2]; exact ih s count supply stored room supplyAt bounded
    | some next =>
      obtain ⟨after, space, written, fits⟩ := advance h modulus stored supplyAt bounded
      have tail := ih next _ _ after space written fits
      rw [executeAll, h]
      simpa only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_assoc,
        Nat.add_comm 1] using tail

/-- Every log item comes from the reviewed ordered deployments and the
same recipient and amount on both sides of the source call. -/
theorem log_reviewed (ctx : EvalContext) (d : Deployment) (qs : List Submission) (s : State)
    {item : IntentId × Nat} (seen : item ∈ (executeAll ctx d qs s).1) :
    ∃ q ∈ qs, item = (q.id, q.request.value) ∧
      q.accepted = Bool.true ∧ q.id = q.reviewedId ∧
      q.intent.caller = d.caller ∧ q.intent.token = d.token ∧
      q.intent.order = [d.caller, d.token] ∧ q.request.opening = q.intent.opening ∧
      q.request.recipient = q.inputs.recipient ∧ q.request.value = q.inputs.value := by
  induction qs generalizing s with
  | nil => simp [executeAll] at seen
  | cons q qs ih =>
    cases ok : result (attempt ctx d q s) with
    | none =>
      rw [(refused ok qs).2] at seen
      obtain ⟨r, mem, facts⟩ := ih s seen
      exact ⟨r, List.mem_cons_of_mem _ mem, facts⟩
    | some next =>
      rw [executeAll, ok] at seen
      rcases List.mem_cons.mp seen with eq | later
      · have admitted := ((committed _).mp ok).1
        have same := (calls ok).1
        simp only [attempt, Bool.and_eq_true, ConfidentialTokenMintPair.Review.admits] at admitted
        simp only [attempt, agrees] at same
        obtain ⟨id, caller, token, order⟩ := of_decide_eq_true admitted.2
        obtain ⟨_, _, _, _, opening, recipient, amount⟩ := of_decide_eq_true same
        exact ⟨q, List.mem_cons_self .., eq, admitted.1, id, caller, token, order,
          opening, recipient, amount⟩
      · obtain ⟨r, mem, facts⟩ := ih next later
        exact ⟨r, List.mem_cons_of_mem _ mem, facts⟩

section Controls
open ConfidentialTokenMintPairExamples

private def exampleContext := ConfidentialTokenMintPairExamples.ctx
private def deployment : Deployment := ⟨intent.caller,intent.token⟩
private def cap : Submission := ⟨identifier,identifier,Bool.true,intent,request,inputs⟩

/-- A failed review and a colliding recipient leave the ID free. The corrected
pair reaches the cap. A fourth submission reusing the same ID has no effect. -/
theorem retry_at_cap :
    executeAll exampleContext deployment [{cap with intent := reversed}, {cap with request := differentRecipient},
      cap, cap] before = ([(identifier,1)], after) := by
  have order : result (attempt exampleContext deployment {cap with intent := reversed} before) = none := rfl
  have other : result (attempt exampleContext deployment {cap with request := differentRecipient} before) = none :=
    recipient_mismatch.2.2.1
  have success : result (attempt exampleContext deployment cap before) = some after := commit_at_cap
  have spent : result (attempt exampleContext deployment cap after) = none := replay_spent.1.1
  rw [executeAll, order, executeAll, other, executeAll, success]
  simp only [executeAll, spent]
  rfl

theorem overflow_unchanged :
    executeAll exampleContext deployment [cap,cap] fullSupply = ([],fullSupply) := by
  have no : result (attempt exampleContext deployment cap fullSupply) = none := callee_overflow.2.2.1
  rw [executeAll, no, executeAll, no, executeAll]

end Controls
end OpenZeppelinPort.ConfidentialTokenMintPairHistory
