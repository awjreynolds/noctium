import BoothProof
import QuotaProof
import LooseQuota

/- Both teams together. Replace every `sorry`. Keep the statements. -/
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
  sorry

/-- The booth calls its registered quota. A callee at another address never commits. -/
theorem misrouted (booth : CertifiedCaller) (quota : CertifiedCallee)
    {ctx : EvalContext} (admitted : Admitted ctx) {ours theirs : Call}
    (oursOk : Canonical ours) {address : List Nat} (length : address.length = 32)
    (bytes : address.all (· ≤ 255) = Bool.true) {sold left : Nat} (soldOk : sold ≤ most)
    {id : IntentId} {accepted : _root_.Bool} {spent : List IntentId}
    (elsewhere : theirs.address ≠ address) :
    commit (pair ctx booth quota ours theirs) id accepted
      ⟨booth.state address sold, quota.state left, spent⟩ = none := by
  sorry

/-- The invariant is not empty. This sale of twelve commits. -/
theorem example_commits :
    commit (pair testContext booth quota ⟨BoothProof.address, 5, 12⟩ ⟨BoothProof.address, 5, 12⟩)
      [1] Bool.true ⟨booth.state BoothProof.address 3, quota.state 42, []⟩ =
    some ⟨booth.state BoothProof.address 15, quota.state 30, [[1]]⟩ := by
  sorry

/-- A sale of twelve against a quota of five. The booth alone would accept it. -/
theorem overdraw_refused :
    commit (pair testContext booth quota ⟨BoothProof.address, 5, 12⟩ ⟨BoothProof.address, 5, 12⟩)
      [1] Bool.true ⟨booth.state BoothProof.address 3, quota.state 5, []⟩ = none := by
  sorry

theorem changed_count_refused :
    commit (pair testContext booth quota ⟨BoothProof.address, 5, 12⟩ ⟨BoothProof.address, 5, 1⟩)
      [1] Bool.true ⟨booth.state BoothProof.address 3, quota.state 42, []⟩ = none := by
  sorry

/-- No certificate can be made for the other supplier's callee over the same ledger. -/
theorem loose_uncertified : ¬ ∃ callee : CertifiedCallee,
    callee.operation = LooseQuota.entrypoints[0]'(by decide) ∧ callee.state = quota.state := by
  sorry

end Joint
