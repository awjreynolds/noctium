import Lean
import proofs.EligibilityEscrowPairHistory

/-! Source observer of a composed eligibility release. The host supplies the
authenticated child. A successful source run publishes the claim evaluated by
the vault and both owner ledgers. This projection excludes native statement
headers, proof bytes, oracle traffic, and failed-call diagnostics. -/
namespace Noctium.EligibilityEscrowLinkedPrivacy

open Verification NativeRelation EligibilityEscrowPair EligibilityEscrowAuthenticated
open EligibilityEscrowCompositionProof (Claim vault registry evaluateClaim selector)

private def preview (ctx : EvalContext) (s : State) (q : Request) : Except String Claim := do
  let args := vaultInputsFor q.opening.val q.beneficiary.val q.tag.val
  let _ ← vault.circuit.run ctx args
  let (env, _) ← runEffectsWithEnv ctx (vault.effects.take 1) args s.before.2
  evaluateClaim ctx env

/-- The call must complete across both owners before its claim is visible
through this source projection. -/
def observe (ctx : EvalContext) (s : State) (q : Request) (child : Child) :
    Option (Claim × Owners) := do
  let after ← (submit ctx q child s.before.1 s.before.2).toOption
  let claim ← (preview ctx s q).toOption
  return (claim, after)

variable {ctx otherCtx : EvalContext} {h otherHash : Hash} {s : State}
    {q r : Request} {child otherChild : Child} {after otherAfter : Owners}

private theorem read_registry_route (a : Agreement ctx h q) :
    runEffectsWithEnv ctx (vault.effects.take 1)
      (vaultInputsFor q.opening.val q.beneficiary.val q.tag.val)
      (vaultStateFor s.address.bytes s.locked.val) =
    .ok (vaultRequest s.address.bytes q.opening.val q.beneficiary.val q.tag.val,
      vaultStateFor s.address.bytes s.locked.val) := by
  have first : vault.effects.take 1 = [.readCell "registry" "target" (.bytes 32)] := by
    with_unfolding_all rfl
  have bytes : s.address.bytes.all (· ≤ 255) = Bool.true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact fun byte hb => Nat.le_of_lt_succ (s.address.bounded byte hb)
  rw [first, Verification.SourceEffects.runEffectsWithEnv_cons_unpaged ctx a.legacy a.v2]
  simp [runEffectWithEnv, vaultRequest, vaultInputsFor, vaultStateFor, Value.as,
    Value.pack, canonical_eq, List.lookup_cons, s.address.size, bytes]
  rfl

/-- Successful execution binds the selected source claim to the admitted child
and fixes both post-states to the registered payout. No checked artifact,
processor witness or binding field is a premise. -/
theorem successful_observation (agreement : Agreement ctx h q)
    (positive : 0 < s.locked.val) (bound : s.locked.val < 2^64)
    (committed : submit ctx q child s.before.1 s.before.2 = .ok after) :
    observe ctx s q child =
      some (⟨s.address.bytes, selector, child.commitment⟩, publicPayout s) := by
  have modulus := agreement.registryHash.modulus
  have fits (x : Scalar) : x.val < ctx.modulus := by rw [modulus]; exact x.isLt
  have canonical : EligibilityRegistryVerification.Canonical ctx q.beneficiary.val q.tag.val
      q.credential.val := ⟨modulus, fits _, fits _, fits _⟩
  let digest := h [q.opening, q.beneficiary, q.tag]
  let claim : Claim := ⟨s.address.bytes, selector, digest.val⟩
  have route := read_registry_route (s := s) agreement
  have evaluated : evaluateClaim ctx
      (vaultRequest s.address.bytes q.opening.val q.beneficiary.val q.tag.val) = .ok claim :=
    EscrowVaultAddress.source_claim ctx s.address q.opening q.beneficiary q.tag digest
      modulus agreement.transient
  obtain ⟨outputs, release⟩ := vault_release_ctx ctx modulus agreement.legacy agreement.v2
    s.address.bytes s.locked.val q.opening.val q.beneficiary.val q.tag.val
    positive (Nat.le_sub_one_of_lt bound) q.beneficiary.isLt
  have ran := committed
  unfold submit State.before at ran
  cases authorized : registry.run ctx (registryInputsFor q.beneficiary.val q.tag.val q.credential.val)
      (registryStateFor s.registered.val s.registeredTag.val s.used) with
  | error _ => simp [composedWith, authorized] at ran
  | ok authorizedResult =>
    obtain ⟨authorizedOutputs, nextRegistry⟩ := authorizedResult
    obtain ⟨_, beneficiary, _, _, _, nextRegistryEq⟩ :=
      (EligibilityRegistryVerification.authorize_iff (used := s.used)
        canonical (fits s.registered) (fits s.registeredTag) authorizedOutputs nextRegistry).mp authorized
    cases circuit : vault.circuit.run ctx (vaultInputsFor q.opening.val q.beneficiary.val q.tag.val) with
    | error _ => simp [composedWith, authorized, circuit] at ran
    | ok _ =>
      have accepted : admitted ctx q.opening.val q.beneficiary.val q.tag.val claim child = Bool.true := by
        apply Classical.byContradiction
        intro refused
        simp [composedWith, authorized, circuit, route, evaluated, refused] at ran
      simp only [composedWith, authorized, circuit, route, evaluated, accepted, ite_true, release] at ran
      have afterEq := (Except.ok.inj ran).symm
      rw [nextRegistryEq, ← beneficiary] at afterEq
      have childDigest : digest.val = child.commitment := (admitted_fields _ _ _ _ _ _ accepted).2.2.1
      rw [observe, committed]
      simp [preview, State.before, circuit, route, evaluated, Except.toOption, claim, childDigest,
        afterEq, publicPayout, Bind.bind, Except.bind]
      rfl

/-- Two successful releases from the same entering state disclose the same
source observation exactly when their admitted child commitments agree.
The openings and credentials may differ, and each run has its own agreement
with its supplied oracles. -/
theorem successful_two_run_iff
    (agreeLeft : Agreement ctx h q) (agreeRight : Agreement otherCtx otherHash r)
    (positive : 0 < s.locked.val) (bound : s.locked.val < 2^64)
    (left : submit ctx q child s.before.1 s.before.2 = .ok after)
    (right : submit otherCtx r otherChild s.before.1 s.before.2 = .ok otherAfter) :
    observe ctx s q child = observe otherCtx s r otherChild ↔
      child.commitment = otherChild.commitment := by
  rw [successful_observation agreeLeft positive bound left,
    successful_observation agreeRight positive bound right]
  simp

/-- Failed source pairs publish no claim or post-state through this view. -/
theorem refused {message : String} (no : submit ctx q child s.before.1 s.before.2 = .error message) :
    observe ctx s q child = none := by simp [observe, no, Except.toOption]

private def fixtureHash : Hash := fun _ => scalar 33
private def fixtureContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .ok 33
  transientHash := fun _ => .ok 33 }

private def fixtureState : State :=
  ⟨⟨List.replicate 32 2, by simp, by simp⟩, scalar 7, scalar 33, Bool.false, scalar 42,
    .cell (NativeState.field zero)⟩

private def first : Request := ⟨scalar 11, scalar 7, scalar 33, scalar 9⟩
private def second : Request := ⟨scalar 12, scalar 7, scalar 33, scalar 11⟩

private theorem fixture_agreement (request : Request) : Agreement fixtureContext fixtureHash request :=
  ⟨⟨rfl, fun _ _ _ => rfl⟩, rfl, rfl, rfl⟩

set_option maxRecDepth 6000 in
/-- A constant test oracle gives two distinct openings and credentials the
same admitted commitment. Both actual source calls pay the registered amount. -/
theorem distinct_witnesses_same_observation :
    first.opening ≠ second.opening ∧ first.credential ≠ second.credential ∧
    let s := fixtureState
    let child := linkedChild s first fixtureHash
    submit fixtureContext first child s.before.1 s.before.2 = .ok (publicPayout s) ∧
    submit fixtureContext second child s.before.1 s.before.2 = .ok (publicPayout s) ∧
    observe fixtureContext s first child = observe fixtureContext s second child := by
  dsimp only
  have left : submit fixtureContext first (linkedChild fixtureState first fixtureHash)
      fixtureState.before.1 fixtureState.before.2 = .ok (publicPayout fixtureState) := by
    with_unfolding_all rfl
  have right : submit fixtureContext second (linkedChild fixtureState first fixtureHash)
      fixtureState.before.1 fixtureState.before.2 = .ok (publicPayout fixtureState) := by
    with_unfolding_all rfl
  exact ⟨by decide, by decide, left, right, (successful_two_run_iff
    (fixture_agreement first) (fixture_agreement second) (by decide) (by decide) left right).2 rfl⟩

open Lean in
run_cmd do
  let env ← getEnv
  for root in [``successful_observation, ``successful_two_run_iff, ``refused,
      ``distinct_witnesses_same_observation] do
    unless (env.find? root).any (·.isTheorem) do throwError "missing linked source theorem {root}"
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"{root}: {axioms}"

end Noctium.EligibilityEscrowLinkedPrivacy
