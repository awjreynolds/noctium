import proofs.EligibilityEscrowAuthenticated
import proofs.EligibilityRegistryVerification

namespace Noctium.EligibilityEscrowAuthenticated

open EligibilityEscrowCompositionProof

/-- Only the registry inputs require field bounds for the one-use property.
Each caller supplies a fresh opening and a separately authenticated child. -/
structure ReleaseRequest where
  opening : Nat
  beneficiary : Nat
  tag : Nat
  credential : Nat
  child : Child
  canonical : EligibilityRegistryVerification.Canonical testContext beneficiary tag credential

def ReleaseRequest.run (q : ReleaseRequest) :=
  composedAuthenticatedFor q.opening q.beneficiary q.tag q.credential q.child

/-- Count committed pairs. The existing atomic host rule rolls back both states on error. -/
def history : List ReleaseRequest → LedgerState × LedgerState → Nat × (LedgerState × LedgerState)
  | [], before => (0, before)
  | q :: rest, before =>
    let step := attempt q.run before
    let later := history rest step.2
    ((if step.1 then 1 else 0) + later.1, later.2)

variable {registered registeredTag : Nat}
  (beneficiaryOk : registered < testContext.modulus)
  (tagOk : registeredTag < testContext.modulus)

include beneficiaryOk tagOk in
theorem commit_spends_registration (q : ReleaseRequest) (used : _root_.Bool)
    (vaultState nextRegistry nextVault : LedgerState)
    (committed : q.run (registryStateFor registered registeredTag used) vaultState =
      .ok (nextRegistry, nextVault)) :
    used = _root_.Bool.false ∧
    nextRegistry = registryStateFor registered registeredTag _root_.Bool.true := by
  unfold ReleaseRequest.run composedAuthenticatedFor at committed
  cases run : registry.run testContext (registryInputsFor q.beneficiary q.tag q.credential)
      (registryStateFor registered registeredTag used) with
  | error message => rw [run] at committed; contradiction
  | ok result =>
    obtain ⟨outputs, after⟩ := result
    have accepted := (EligibilityRegistryVerification.authorize_iff (used := used)
      q.canonical beneficiaryOk tagOk outputs after).mp run
    simp only [run] at committed
    obtain ⟨_, _, _, unspent, _, spent⟩ := accepted
    refine ⟨unspent, ?_⟩
    repeat' first | split at committed | contradiction
    injection committed with pair
    exact (congrArg Prod.fst pair).symm.trans spent

include beneficiaryOk tagOk in
theorem spent_history (qs : List ReleaseRequest) (vaultState : LedgerState) :
    let spent := registryStateFor registered registeredTag _root_.Bool.true
    history qs (spent, vaultState) = (0, spent, vaultState) := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    cases h : q.run (registryStateFor registered registeredTag _root_.Bool.true) vaultState with
    | error msg => simp [history, attempt, h, ih]
    | ok result =>
      obtain ⟨left, right⟩ := result
      have impossible := (commit_spends_registration beneficiaryOk tagOk q _ vaultState
        left right h).1
      contradiction

include beneficiaryOk tagOk in
/-- Either every attempt rolled back, or the final pair is exactly the result
of a single request against the original two states. -/
theorem history_one_release (qs : List ReleaseRequest) (used : _root_.Bool)
    (vaultState : LedgerState) :
    let before := (registryStateFor registered registeredTag used, vaultState)
    history qs before = (0, before) ∨
      (used = _root_.Bool.false ∧ ∃ q ∈ qs, ∃ released,
        let after := (registryStateFor registered registeredTag _root_.Bool.true, released)
        q.run before.1 before.2 = .ok after ∧ history qs before = (1, after)) := by
  dsimp only
  induction qs with
  | nil => exact .inl rfl
  | cons q rest ih =>
    cases h : q.run (registryStateFor registered registeredTag used) vaultState with
    | error msg =>
      have same : history (q :: rest) (registryStateFor registered registeredTag used, vaultState) =
          history rest (registryStateFor registered registeredTag used, vaultState) := by
        simp [history, attempt, h]
      rw [same]
      rcases ih with none | ⟨unused, r, mem, success⟩
      · exact .inl none
      · exact .inr ⟨unused, r, List.mem_cons_of_mem q mem, success⟩
    | ok result =>
      obtain ⟨left, right⟩ := result
      obtain ⟨unused, spent⟩ := commit_spends_registration beneficiaryOk tagOk q _
        vaultState left right h
      subst left
      refine .inr ⟨unused, q, List.mem_cons_self, right, h, ?_⟩
      simp [history, attempt, h, spent_history beneficiaryOk tagOk rest right]

def pilotRequest : ReleaseRequest :=
  ⟨11, 7, 33, 9, fundedChild, ⟨rfl, by decide, by decide, by decide⟩⟩

theorem changed_child_then_funded (rest : List ReleaseRequest) :
    history ({pilotRequest with child := {fundedChild with beneficiary := 8}} ::
      pilotRequest :: rest) (registryBefore, vaultBefore) = (1, registryAfter, vaultAfter) ∧
    observedCredit vaultAfter = some 42 := by
  have failed : ({pilotRequest with child := {fundedChild with beneficiary := 8}} :
      ReleaseRequest).run registryBefore vaultBefore =
      .error "child differs from source claim or supplied call" :=
    parameterized_changed_authorization_refuses
  have accepted : pilotRequest.run registryBefore vaultBefore = .ok (registryAfter, vaultAfter) :=
    parameterized_funded_witness.1
  have suffix : history rest (registryAfter, vaultAfter) = (0, registryAfter, vaultAfter) :=
    spent_history (registered := 7) (registeredTag := 33) (by decide) (by decide) rest vaultAfter
  exact ⟨by simp [history, attempt, failed, accepted, suffix], parameterized_funded_witness.2⟩

end Noctium.EligibilityEscrowAuthenticated
