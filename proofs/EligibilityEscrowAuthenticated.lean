import proofs.EligibilityEscrowComposition

set_option maxRecDepth 4096

namespace Noctium.EligibilityEscrowAuthenticated

open EligibilityEscrowCompositionProof

private def word (value : Nat) : List Nat := value :: List.replicate 31 0

/-- The child is supplied separately from the vault's source claim. The host
authenticates these fields against the installed child operation. -/
structure Child where
  target : List Nat
  selector : List Nat
  commitment : Nat
  beneficiary : Nat
  tag : Nat
  deriving DecidableEq

def vaultRequest (target : List Nat) (opening beneficiary tag : Nat) : EvalEnv :=
  [("target", .bytes 32 target), ("opening", .native opening),
   ("beneficiary", .native beneficiary), ("tag", .native tag)]

theorem source_claim_fields (target : List Nat) (opening beneficiary tag : Nat)
    (targetLength : target.length = 32)
    (targetBytes : target.all (· ≤ 255) = _root_.Bool.true)
    (openingBound : opening < Field.modulus)
    (beneficiaryBound : beneficiary < Field.modulus)
    (tagBound : tag < Field.modulus)
    (sumBound : opening + beneficiary + tag < Field.modulus) :
    evaluateClaim testContext (vaultRequest target opening beneficiary tag) =
      .ok ⟨target, selector, opening + beneficiary + tag⟩ := by
  simp! [evaluateClaim, claimEffect, vault, EscrowVault, vaultRequest, testContext,
    Expr.eval, canonical_eq, targetLength, targetBytes,
    Nat.not_le.mpr openingBound, Nat.not_le.mpr beneficiaryBound,
    Nat.not_le.mpr tagBound, Nat.not_le.mpr sumBound,
    show ¬ Types.maxCryptoOperands < 3 by decide, Nat.add_assoc]
  have sumOk : ¬ Field.modulus ≤ opening + (beneficiary + tag) := by
    apply Nat.not_le.mpr
    simpa [Nat.add_assoc] using sumBound
  simp [Bind.bind, Except.bind, Functor.map, Except.pure, Pure.pure, sumOk]
  rfl

/-- The expected child fields are built from the independently supplied call.
The commitment oracle and its canonical-result check are explicit. -/
def childFromCall (target : List Nat)
    (beneficiary tag commitment : Nat) : Child :=
  ⟨target, EntryPointHash.hash registry.name, commitment, beneficiary, tag⟩

def matchesSource (ctx : EvalContext) (opening beneficiary tag : Nat)
    (claim : Claim) (child : Child) : Prop :=
  claim.target = child.target ∧
  claim.selector = child.selector ∧
  claim.commitment = child.commitment ∧
  child.beneficiary = beneficiary ∧ child.tag = tag ∧
  (match ctx.transientHash [opening, beneficiary, tag] with
   | .ok value => value = child.commitment
   | .error _ => False)

instance (ctx : EvalContext) (opening beneficiary tag : Nat)
    (claim : Claim) (child : Child) :
    Decidable (matchesSource ctx opening beneficiary tag claim child) := by
  unfold matchesSource
  cases h : ctx.transientHash [opening, beneficiary, tag] with
  | ok value => simp only; infer_instance
  | error message => simp only; infer_instance

def admitted (ctx : EvalContext) (opening beneficiary tag : Nat)
    (claim : Claim) (child : Child) : _root_.Bool :=
  decide (matchesSource ctx opening beneficiary tag claim child)

theorem admitted_iff (ctx : EvalContext) (opening beneficiary tag : Nat)
    (claim : Claim) (child : Child) :
    admitted ctx opening beneficiary tag claim child = _root_.Bool.true ↔
      matchesSource ctx opening beneficiary tag claim child := by
  simp [admitted]

theorem admitted_fields (ctx : EvalContext) (opening beneficiary tag : Nat)
    (claim : Claim) (child : Child)
    (accepted : admitted ctx opening beneficiary tag claim child = _root_.Bool.true) :
    claim.target = child.target ∧ claim.selector = child.selector ∧
      claim.commitment = child.commitment ∧
      child.beneficiary = beneficiary ∧ child.tag = tag := by
  rcases (admitted_iff ..).mp accepted with ⟨target, selector, commitment, beneficiary, tag, _⟩
  exact ⟨target, selector, commitment, beneficiary, tag⟩

theorem source_claim_matches_child (target : List Nat) (opening beneficiary tag : Nat)
    (targetLength : target.length = 32)
    (targetBytes : target.all (· ≤ 255) = _root_.Bool.true)
    (openingBound : opening < Field.modulus)
    (beneficiaryBound : beneficiary < Field.modulus)
    (tagBound : tag < Field.modulus)
    (sumBound : opening + beneficiary + tag < Field.modulus) :
    ∃ claim,
      evaluateClaim testContext (vaultRequest target opening beneficiary tag) = .ok claim ∧
      admitted testContext opening beneficiary tag claim
        (childFromCall target beneficiary tag (opening + beneficiary + tag)) =
          _root_.Bool.true := by
  refine ⟨⟨target, selector, opening + beneficiary + tag⟩,
    source_claim_fields target opening beneficiary tag targetLength targetBytes
      openingBound beneficiaryBound tagBound sumBound, ?_⟩
  simp [admitted, matchesSource, childFromCall, testContext, selector_exact, Nat.add_assoc]

/-- This host boundary uses the two actual source operations. The child is an
independent input. The host must authenticate it against an installed operation
before this admission result can be used for settlement. -/
def composedAuthenticated (child : Child)
    (registryState vaultState : LedgerState) :
    Except String (LedgerState × LedgerState) := do
  let (_, authorized) ← registry.run testContext registryInputs registryState
  let _ ← vault.circuit.run testContext vaultInputs
  let (claimEnv, readState) ←
    runEffectsWithEnv testContext (vault.effects.take 1) vaultInputs vaultState
  let claim ← evaluateClaim testContext claimEnv
  if admitted testContext 11 7 33 claim child = _root_.Bool.true then
    pure ()
  else
    throw "child differs from source claim or supplied call"
  let (_, released) ←
    runEffectsWithEnv testContext (vault.effects.drop 2) claimEnv readState
  return (authorized, released)

def fundedChild : Child := childFromCall (word 2) 7 33 51

theorem funded_source_claim :
    evaluateClaim testContext (vaultRequest (word 2) 11 7 33) =
      .ok ⟨word 2, selector, 51⟩ := by
  simpa [word] using source_claim_fields (word 2) 11 7 33 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- The independently supplied child agrees with the source call on address,
operation hash, commitment and ordered arguments. -/
theorem funded_child_matches :
    admitted testContext 11 7 33 approved fundedChild = _root_.Bool.true := by
  with_unfolding_all rfl

theorem funded_pair_credits :
    composedAuthenticated fundedChild registryBefore vaultBefore =
      .ok (registryAfter, vaultAfter) ∧
    observedCredit vaultAfter = some 42 := by
  with_unfolding_all exact ⟨rfl, rfl⟩

theorem replay_refuses :
    composedAuthenticated fundedChild registryAfter vaultAfter =
      .error "state transition guard failed" := by
  with_unfolding_all rfl

theorem changed_address_refuses :
    composedAuthenticated {fundedChild with target := word 3} registryBefore vaultBefore =
      .error "child differs from source claim or supplied call" := by
  with_unfolding_all rfl

theorem changed_selector_refuses :
    composedAuthenticated {fundedChild with selector := []} registryBefore vaultBefore =
      .error "child differs from source claim or supplied call" := by
  with_unfolding_all rfl

theorem changed_commitment_refuses :
    composedAuthenticated {fundedChild with commitment := 52} registryBefore vaultBefore =
      .error "child differs from source claim or supplied call" := by
  with_unfolding_all rfl

theorem changed_child_arguments_refuse :
    composedAuthenticated {fundedChild with beneficiary := 8} registryBefore vaultBefore =
      .error "child differs from source claim or supplied call" ∧
    composedAuthenticated {fundedChild with tag := 34} registryBefore vaultBefore =
      .error "child differs from source claim or supplied call" := by
  with_unfolding_all exact ⟨rfl, rfl⟩

end Noctium.EligibilityEscrowAuthenticated
