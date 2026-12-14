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

/-! The same source pair can be replayed with arbitrary caller and vault
arguments. The registry address remains an explicit child field, the test
hashes remain the toy sum oracle, and `attempt` below models the host's atomic
commit boundary. -/

def registryInputsFor (beneficiary tag credential : Nat) : EvalEnv :=
  [("beneficiary", .native beneficiary), ("tag", .native tag),
   ("credential", .native credential)]

def vaultInputsFor (opening beneficiary tag : Nat) : EvalEnv :=
  [("opening", .native opening), ("beneficiary", .native beneficiary),
   ("tag", .native tag)]

def registryStateFor (beneficiary tag : Nat) (used : _root_.Bool) : LedgerState :=
  { cells := [("used", .bool used), ("eligibilityTag", .native tag),
    ("eligibleBeneficiary", .native beneficiary)] }

def registryFieldsAgree (state : LedgerState) (beneficiary tag : Nat) : Prop :=
  state.cells.lookup "eligibleBeneficiary" = some (.native beneficiary) ∧
  state.cells.lookup "eligibilityTag" = some (.native tag) ∧
  state.cells.lookup "used" = some (.bool _root_.Bool.false)

def vaultStateFor (target : List Nat) (funded : Nat) : LedgerState :=
  { cells := [("payee", .native 0), ("credited", .uint (2 ^ 64 - 1) 0),
    ("locked", .uint (2 ^ 64 - 1) funded), ("registry", .bytes 32 target)] }

def vaultStateAfterFor (target : List Nat) (funded beneficiary : Nat) : LedgerState :=
  { cells := [("payee", .native beneficiary),
    ("credited", .uint (2 ^ 64 - 1) funded),
    ("locked", .uint (2 ^ 64 - 1) 0), ("registry", .bytes 32 target)] }

/-- Execute the same source caller and callee for explicit parameters. The
caller credentials satisfy the toy Poseidon oracle in `testContext`. The
host separately matches the call child to the evaluated source claim before
running the vault effects after the claim. -/
def composedAuthenticatedFor (opening beneficiary tag credential : Nat)
    (child : Child) (registryState vaultState : LedgerState) :
    Except String (LedgerState × LedgerState) :=
  match registry.run testContext (registryInputsFor beneficiary tag credential) registryState with
  | .error message => .error message
  | .ok (_, registryNext) =>
    match vault.circuit.run testContext (vaultInputsFor opening beneficiary tag) with
    | .error message => .error message
    | .ok _ =>
      match runEffectsWithEnv testContext (vault.effects.take 1)
          (vaultInputsFor opening beneficiary tag) vaultState with
      | .error message => .error message
      | .ok (sourceEnv, sourceState) =>
        match evaluateClaim testContext sourceEnv with
        | .error message => .error message
        | .ok sourceClaim =>
          if admitted testContext opening beneficiary tag sourceClaim child = _root_.Bool.true then
            match runEffectsWithEnv testContext (vault.effects.drop 2) sourceEnv sourceState with
            | .error message => .error message
            | .ok (_, released) => .ok (registryNext, released)
          else .error "child differs from source claim or supplied call"

theorem parameterized_pair_composes (opening beneficiary tag credential : Nat)
    (child : Child) (registryState vaultState : LedgerState)
    (registryOutputs vaultOutputs : EvalEnv) (authorized : LedgerState)
    (claimEnv : EvalEnv) (readState : LedgerState) (claim : Claim)
    (releaseEnv : EvalEnv) (released : LedgerState)
    (callerSuccess : registry.run testContext
      (registryInputsFor beneficiary tag credential) registryState =
        .ok (registryOutputs, authorized))
    (calleeCircuitSuccess : vault.circuit.run testContext
      (vaultInputsFor opening beneficiary tag) = .ok vaultOutputs)
    (calleeReadSuccess : runEffectsWithEnv testContext (vault.effects.take 1)
      (vaultInputsFor opening beneficiary tag) vaultState = .ok (claimEnv, readState))
    (callerFieldsAgree : registryFieldsAgree registryState beneficiary tag)
    (sourceClaimSuccess : evaluateClaim testContext claimEnv = .ok claim)
    (childMatchesSource : matchesSource testContext opening beneficiary tag claim child)
    (calleeReleaseSuccess : runEffectsWithEnv testContext (vault.effects.drop 2)
      claimEnv readState = .ok (releaseEnv, released)) :
    registryFieldsAgree registryState beneficiary tag ∧
      matchesSource testContext opening beneficiary tag claim child ∧
      composedAuthenticatedFor opening beneficiary tag credential child
        registryState vaultState = .ok (authorized, released) := by
  have admission : admitted testContext opening beneficiary tag claim child = _root_.Bool.true :=
    (admitted_iff ..).mpr childMatchesSource
  refine ⟨callerFieldsAgree, childMatchesSource, ?_⟩
  simp [composedAuthenticatedFor, callerSuccess, calleeCircuitSuccess,
    calleeReadSuccess, sourceClaimSuccess, admission, calleeReleaseSuccess]

theorem parameterized_pair_rejects_mismatch (opening beneficiary tag credential : Nat)
    (child : Child) (registryState vaultState : LedgerState)
    (registryOutputs vaultOutputs : EvalEnv) (authorized : LedgerState)
    (claimEnv : EvalEnv) (readState : LedgerState) (claim : Claim)
    (callerSuccess : registry.run testContext
      (registryInputsFor beneficiary tag credential) registryState =
        .ok (registryOutputs, authorized))
    (calleeCircuitSuccess : vault.circuit.run testContext
      (vaultInputsFor opening beneficiary tag) = .ok vaultOutputs)
    (calleeReadSuccess : runEffectsWithEnv testContext (vault.effects.take 1)
      (vaultInputsFor opening beneficiary tag) vaultState = .ok (claimEnv, readState))
    (callerFieldsAgree : registryFieldsAgree registryState beneficiary tag)
    (sourceClaimSuccess : evaluateClaim testContext claimEnv = .ok claim)
    (childMismatch : ¬ matchesSource testContext opening beneficiary tag claim child) :
    registryFieldsAgree registryState beneficiary tag ∧
      composedAuthenticatedFor opening beneficiary tag credential child
        registryState vaultState =
          .error "child differs from source claim or supplied call" := by
  have admission : admitted testContext opening beneficiary tag claim child = _root_.Bool.false := by
    apply Bool.eq_false_iff.mpr
    intro accepted
    exact childMismatch ((admitted_iff ..).mp accepted)
  refine ⟨callerFieldsAgree, ?_⟩
  simp [composedAuthenticatedFor, callerSuccess, calleeCircuitSuccess,
    calleeReadSuccess, sourceClaimSuccess, admission]

def observedUsed (state : LedgerState) : Option _root_.Bool :=
  match state.cells.lookup "used" with
  | some (.bool value) => some value
  | _ => none

def observedLocked (state : LedgerState) : Option Nat :=
  match state.cells.lookup "locked" with
  | some (.uint bound amount) =>
    if bound = 2 ^ 64 - 1 then some amount else none
  | _ => none

def escrowAllocation (state : LedgerState) : Option Nat := do
  let locked ← observedLocked state
  let credited ← observedCredit state
  pure (locked + credited)

def observedPayee (state : LedgerState) : Option Nat :=
  match state.cells.lookup "payee" with
  | some (.native beneficiary) => some beneficiary
  | _ => none

/-! This invariant is deliberately limited to the admitted 42-unit pilot. Its
first conjunct is the successful execution of the actual registry/vault source
operations through `composedAuthenticatedFor`; the projections below describe
the states returned by that execution. The target, toy hash oracle, beneficiary,
and funding amount match the explicit pilot witness above. -/
theorem funded_pair_source_state_invariant :
    composedAuthenticatedFor 11 7 33 9 fundedChild registryBefore vaultBefore =
      .ok (registryAfter, vaultAfter) ∧
    observedUsed registryBefore = some _root_.Bool.false ∧
    observedUsed registryAfter = some _root_.Bool.true ∧
    observedLocked vaultBefore = some 42 ∧
    observedCredit vaultBefore = some 0 ∧
    observedLocked vaultAfter = some 0 ∧
    observedCredit vaultAfter = some 42 ∧
    observedPayee vaultAfter = some 7 ∧
    escrowAllocation vaultBefore = some 42 ∧
    escrowAllocation vaultAfter = some 42 := by
  have sourceSuccess : composedAuthenticatedFor 11 7 33 9 fundedChild registryBefore vaultBefore =
      .ok (registryAfter, vaultAfter) := by
    with_unfolding_all rfl
  refine ⟨sourceSuccess, ?_⟩
  simp [observedUsed, observedLocked, observedCredit, observedPayee,
    escrowAllocation, registryBefore, registryAfter, vaultBefore, vaultAfter,
    List.lookup_cons]

theorem parameterized_registry_replay_rejects (opening beneficiary tag credential : Nat)
    (child : Child) (vaultState : LedgerState)
    (replayRejected : registry.run testContext
      (registryInputsFor beneficiary tag credential)
      (registryStateFor beneficiary tag _root_.Bool.true) =
        .error "state transition guard failed") :
    composedAuthenticatedFor opening beneficiary tag credential child
      (registryStateFor beneficiary tag _root_.Bool.true) vaultState =
        .error "state transition guard failed" := by
  simp [composedAuthenticatedFor, replayRejected]

theorem parameterized_funded_witness :
    composedAuthenticatedFor 11 7 33 9 fundedChild registryBefore vaultBefore =
      .ok (registryAfter, vaultAfter) ∧
    observedCredit vaultAfter = some 42 := by
  with_unfolding_all exact ⟨rfl, rfl⟩

theorem parameterized_changed_authorization_refuses :
    composedAuthenticatedFor 11 7 33 9
      {fundedChild with beneficiary := 8} registryBefore vaultBefore =
        .error "child differs from source claim or supplied call" := by
  with_unfolding_all rfl

theorem parameterized_funded_replay_refuses :
    composedAuthenticatedFor 11 7 33 9 fundedChild registryAfter vaultAfter =
      .error "state transition guard failed" := by
  with_unfolding_all rfl

theorem authenticated_attempt_is_atomic {opening beneficiary tag credential : Nat}
    {child : Child} {before : LedgerState × LedgerState}
    (rejected : composedAuthenticatedFor opening beneficiary tag credential child
      before.1 before.2 = .error "child differs from source claim or supplied call") :
    attempt (fun left right => composedAuthenticatedFor opening beneficiary tag credential
      child left right) before = (_root_.Bool.false, before) := by
  simp [attempt, rejected]

theorem attempt_error_is_atomic {operation : LedgerState → LedgerState →
    Except String (LedgerState × LedgerState)} {before : LedgerState × LedgerState}
    {message : String} (rejected : operation before.1 before.2 = .error message) :
    attempt operation before = (_root_.Bool.false, before) := by
  simp [attempt, rejected]

end Noctium.EligibilityEscrowAuthenticated
