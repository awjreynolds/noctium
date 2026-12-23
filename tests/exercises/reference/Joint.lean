import BoothProof
import QuotaProof
import LooseQuota

namespace Joint
open Noctium Terms Verification AtomicPair

abbrev booth : CertifiedCaller := BoothProof.certified
abbrev quota : CertifiedCallee := QuotaProof.certified

/-- Every committed sale keeps tickets sold plus tickets left constant. The statement covers
any two certificates, so its proof cannot look inside either contract. -/
theorem invariant (booth : CertifiedCaller) (quota : CertifiedCallee)
    {ctx : EvalContext} (admitted : Admitted ctx) (binding : Binding ctx)
    {ours theirs : Call} (oursOk : Canonical ours) (theirsOk : Canonical theirs)
    {address : List Nat} (length : address.length = 32)
    (bytes : address.all (· ≤ 255) = Bool.true) {sold left : Nat} (soldOk : sold ≤ most)
    (leftOk : left ≤ most) {id : IntentId} {accepted : _root_.Bool} {spent : List IntentId}
    {after : Snapshot LedgerState LedgerState}
    (committed : commit (pair ctx booth quota ours theirs) id accepted
      ⟨booth.state address sold, quota.state left, spent⟩ = some after) :
    ∃ sold' left', after.caller = booth.state address sold' ∧ after.callee = quota.state left' ∧
      sold' + left' = sold + left := by
  obtain ⟨_, _, _, claim, first, second⟩ := (AtomicPair.committed _).mp committed
  obtain ⟨published, _, callerAfter⟩ := booth.sound ctx ours address sold claim _
    admitted oursOk length bytes soldOk first
  dsimp only [pair] at second
  split at second
  case isTrue agreed =>
    obtain ⟨enough, calleeAfter⟩ := quota.sound ctx theirs left _ admitted theirsOk leftOk second
    have same : ours.count = theirs.count :=
      binding {ours with address} theirs claim published agreed
    exact ⟨_, _, callerAfter, calleeAfter, by omega⟩
  case isFalse => contradiction

/-- The booth calls its registered quota. A callee at another address never commits. -/
theorem misrouted (booth : CertifiedCaller) (quota : CertifiedCallee)
    {ctx : EvalContext} (admitted : Admitted ctx) {ours theirs : Call}
    (oursOk : Canonical ours) {address : List Nat} (length : address.length = 32)
    (bytes : address.all (· ≤ 255) = Bool.true) {sold left : Nat} (soldOk : sold ≤ most)
    {id : IntentId} {accepted : _root_.Bool} {spent : List IntentId}
    (elsewhere : theirs.address ≠ address) :
    commit (pair ctx booth quota ours theirs) id accepted
      ⟨booth.state address sold, quota.state left, spent⟩ = none := by
  cases result : commit (pair ctx booth quota ours theirs) id accepted
      ⟨booth.state address sold, quota.state left, spent⟩ with
  | none => rfl
  | some after =>
    obtain ⟨_, _, _, claim, first, second⟩ := (AtomicPair.committed _).mp result
    obtain ⟨published, _⟩ := booth.sound ctx ours address sold claim _
      admitted oursOk length bytes soldOk first
    dsimp only [pair] at second
    split at second
    case isTrue agreed =>
      have target {call : Call} (made : call.claim ctx = some claim) :
          call.address = claim.target := by
        unfold Call.claim at made
        cases hash : ctx.transientHash [call.opening, call.count] <;>
          simp [hash, Except.toOption] at made
        exact congrArg Claim.target made
      exact absurd ((target agreed).trans (target published).symm) elsewhere
    case isFalse => contradiction

/-- The invariant is not empty. This sale of twelve commits. -/
theorem example_commits :
    commit (pair testContext booth quota ⟨BoothProof.address, 5, 12⟩ ⟨BoothProof.address, 5, 12⟩)
      [1] Bool.true ⟨booth.state BoothProof.address 3, quota.state 42, []⟩ =
    some ⟨booth.state BoothProof.address 15, quota.state 30, [[1]]⟩ := by
  with_unfolding_all rfl

/-- A sale of twelve against a quota of five. The booth alone would accept it. -/
theorem overdraw_refused :
    commit (pair testContext booth quota ⟨BoothProof.address, 5, 12⟩ ⟨BoothProof.address, 5, 12⟩)
      [1] Bool.true ⟨booth.state BoothProof.address 3, quota.state 5, []⟩ = none := by
  with_unfolding_all rfl

theorem changed_count_refused :
    commit (pair testContext booth quota ⟨BoothProof.address, 5, 12⟩ ⟨BoothProof.address, 5, 1⟩)
      [1] Bool.true ⟨booth.state BoothProof.address 3, quota.state 42, []⟩ = none := by
  with_unfolding_all rfl

/-- No certificate can be made for the other supplier's callee over the same ledger. -/
theorem loose_uncertified : ¬ ∃ callee : CertifiedCallee,
    callee.operation = LooseQuota.entrypoints[0]'(by decide) ∧ callee.state = quota.state := by
  rintro ⟨callee, operation, state⟩
  have ran : calleeStep testContext callee.operation ⟨BoothProof.address, 5, 12⟩
      (callee.state 42) = some (quota.state 42) := by
    rw [operation, state]
    with_unfolding_all rfl
  have after := (callee.sound testContext _ 42 _ test_admitted
    ⟨by decide, by decide, by decide, by decide⟩ (by decide) ran).2
  rw [state] at after
  exact absurd (congrArg (fun ledger => ledger.cells.lookup "left") after) (by decide)

end Joint
