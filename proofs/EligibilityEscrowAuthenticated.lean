import proofs.EligibilityEscrowComposition
import Noctium.Verification.ScalarNormalization

set_option maxRecDepth 4096

namespace Noctium.EligibilityEscrowAuthenticated

open EligibilityEscrowCompositionProof

private theorem testContext_cons (effect : Effect) (rest : List Effect)
    (env : EvalEnv) (state : LedgerState) :
    runEffectsWithEnv testContext (effect :: rest) env state = (do
      let frame ← runEffectWithEnv testContext effect env state
      runEffectsWithEnv testContext rest frame.1 frame.2) := by
  rw [Verification.SourceEffects.runEffectsWithEnv_cons]
  cases target : effect.writeTarget with
  | none => rw [runEffectsWithEnv_singleton_no_writeTarget _ _ _ _ target]
  | some name =>
    rw [runEffectsWithEnv_singleton_unbound_writeTarget _ _ _ _ name target
      (by simp [testContext]) (by simp [testContext])]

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

private theorem parameterized_source_result
    (target : List Nat) (funded opening beneficiary tag credential : Nat)
    (targetLength : target.length = 32)
    (targetBytes : target.all (· ≤ 255) = _root_.Bool.true)
    (fundedPositive : 0 < funded)
    (fundedBound : funded ≤ 2 ^ 64 - 1)
    (openingBound : opening < Field.modulus)
    (beneficiaryBound : beneficiary < Field.modulus)
    (tagBound : tag < Field.modulus)
    (credentialBound : credential < Field.modulus)
    (eligibility : 17 + credential + beneficiary = tag)
    (claimBound : opening + beneficiary + tag < Field.modulus) :
    composedAuthenticatedFor opening beneficiary tag credential
      (childFromCall target beneficiary tag (opening + beneficiary + tag))
      (registryStateFor beneficiary tag _root_.Bool.false)
      (vaultStateFor target funded) =
        .ok (registryStateFor beneficiary tag _root_.Bool.true,
          vaultStateAfterFor target funded beneficiary) := by
  have openingEncoding : (opening : Nat) < testContext.modulus := by
    simpa [testContext] using openingBound
  have beneficiaryEncoding : (beneficiary : Nat) < testContext.modulus := by
    simpa [testContext] using beneficiaryBound
  have tagEncoding : (tag : Nat) < testContext.modulus := by
    simpa [testContext] using tagBound
  have credentialEncoding : (credential : Nat) < testContext.modulus := by
    simpa [testContext] using credentialBound
  have hashEquation : 17 + (credential + beneficiary) = tag := by omega
  have claimEncoding : opening + beneficiary + tag < testContext.modulus := by
    simpa [testContext] using claimBound
  have modulusMax : 2 ^ 64 - 1 < testContext.modulus := by
    unfold testContext
    decide
  have amountEncoding : funded < testContext.modulus := by
    exact Nat.lt_of_le_of_lt fundedBound modulusMax
  have amountWithinUint : funded ≤ ScalarPolicy.maxUint := by
    exact Nat.le_trans fundedBound (by decide)
  have targetValid : target.length = 32 ∧ target.all (· ≤ 255) = _root_.Bool.true :=
    ⟨targetLength, targetBytes⟩
  have registryDisclosure : Disclosure.entrypoint registry = .ok () :=
    source_operations.2.2.2.2.1
  have registryCircuitValid : registry.circuit.validate
      (evaluationCapabilities testContext) = .ok () := by
    with_unfolding_all rfl
  have registryInputNamesUnique :
      ["beneficiary", "tag", "credential"].eraseDups.length = 3 := by decide
  have registryInputNamesUniqueBool :
      uniqueNames ["beneficiary", "tag", "credential"] = _root_.Bool.true := by decide
  have registryCellsWithoutUsed :
      List.filter (fun item : String × Value => !(item.1 == "used"))
        [("used", .bool _root_.Bool.false), ("eligibilityTag", .native tag),
          ("eligibleBeneficiary", .native beneficiary)] =
        [("eligibilityTag", .native tag), ("eligibleBeneficiary", .native beneficiary)] := by
    simp
  have spentGuard :
      ((Expr.ref "spent").eq (Expr.bool _root_.Bool.false)).eval testContext
        ([("spent", .bool _root_.Bool.false), ("registeredTag", .native tag),
          ("registeredBeneficiary", .native beneficiary)] ++
          registryInputsFor beneficiary tag credential) = .ok _root_.Bool.true := by
    with_unfolding_all rfl
  let spentEnv : EvalEnv :=
    [("spent", .bool _root_.Bool.false), ("registeredTag", .native tag),
      ("registeredBeneficiary", .native beneficiary)] ++
      registryInputsFor beneficiary tag credential
  have spentStep : runEffectWithEnv testContext
      (.require ((Expr.ref "spent").eq (Expr.bool _root_.Bool.false)))
      spentEnv (registryStateFor beneficiary tag _root_.Bool.false) =
        .ok (spentEnv, registryStateFor beneficiary tag _root_.Bool.false) := by
    with_unfolding_all rfl
  let registryEnv0 := registryInputsFor beneficiary tag credential
  let registryEnv1 := ("registeredBeneficiary", .native beneficiary) :: registryEnv0
  let registryEnv2 := ("registeredTag", .native tag) :: registryEnv1
  let registryEnv3 := ("spent", .bool _root_.Bool.false) :: registryEnv2
  let registryState0 := registryStateFor beneficiary tag _root_.Bool.false
  have registryReadBeneficiary : runEffectWithEnv testContext
      (.readCell "eligibleBeneficiary" "registeredBeneficiary" .native)
      registryEnv0 registryState0 = .ok (registryEnv1, registryState0) := by
    simp [runEffectWithEnv, registryEnv0, registryEnv1, registryState0,
      registryInputsFor, registryStateFor, testContext, Value.as, Value.pack,
      canonical_eq, List.lookup_cons, List.lookup_nil,
      Except.bind, Bind.bind, Except.pure, Pure.pure,
      beneficiaryEncoding, Nat.not_le.mpr beneficiaryBound]
  have registryRequireBeneficiary : runEffectWithEnv testContext
      (.require ((Expr.ref (ty := .native) "registeredBeneficiary").eq
        (Expr.ref (ty := .native) "beneficiary")))
      registryEnv1 registryState0 = .ok (registryEnv1, registryState0) := by
    simp [runEffectWithEnv, registryEnv0, registryEnv1, registryState0,
      registryInputsFor, registryStateFor, testContext, Expr.eval,
      Value.as, Value.pack, sameValue_native_eq, canonical_eq, beneficiaryEncoding,
      List.lookup_cons, List.lookup_nil,
      Except.bind, Bind.bind, Except.pure, Pure.pure,
      Nat.not_le.mpr beneficiaryBound]
  have registryReadTag : runEffectWithEnv testContext
      (.readCell "eligibilityTag" "registeredTag" .native)
      registryEnv1 registryState0 = .ok (registryEnv2, registryState0) := by
    simp [runEffectWithEnv, registryEnv0, registryEnv1, registryEnv2, registryState0,
      registryInputsFor, registryStateFor, testContext, Value.as, Value.pack,
      canonical_eq, List.lookup_cons, List.lookup_nil,
      Except.bind, Bind.bind, Except.pure, Pure.pure,
      tagEncoding, Nat.not_le.mpr tagBound]
  have registryRequireTag : runEffectWithEnv testContext
      (.require ((Expr.ref (ty := .native) "registeredTag").eq
        (Expr.ref (ty := .native) "tag")))
      registryEnv2 registryState0 = .ok (registryEnv2, registryState0) := by
    simp [runEffectWithEnv, registryEnv0, registryEnv1, registryEnv2, registryState0,
      registryInputsFor, registryStateFor, testContext, Expr.eval,
      Value.as, Value.pack, sameValue_native_eq, canonical_eq, tagEncoding,
      List.lookup_cons, List.lookup_nil,
      Except.bind, Bind.bind, Except.pure, Pure.pure,
      Nat.not_le.mpr tagBound]
  have registryReadUsed : runEffectWithEnv testContext
      (.readCell "used" "spent" .bool)
      registryEnv2 registryState0 = .ok (registryEnv3, registryState0) := by
    simp [runEffectWithEnv, registryEnv0, registryEnv1, registryEnv2, registryEnv3,
      registryState0, registryInputsFor, registryStateFor, testContext,
      Value.as, Value.pack, canonical_eq, List.lookup_cons, List.lookup_nil,
      Except.bind, Bind.bind, Except.pure, Pure.pure]
  have registryWriteUsed : runEffectWithEnv testContext
      (.writeCell "used" .bool (.bool _root_.Bool.true))
      registryEnv3 registryState0 =
        .ok (registryEnv3, registryStateFor beneficiary tag _root_.Bool.true) := by
    simp [runEffectWithEnv, registryEnv0, registryEnv1, registryEnv2, registryEnv3,
      registryState0, registryInputsFor, registryStateFor, testContext,
      Expr.eval, Value.as, Value.pack, canonical_eq, updateAssoc, registryCellsWithoutUsed,
      List.lookup_cons, List.lookup_nil,
      Except.bind, Bind.bind, Except.pure, Pure.pure]
  have registryCircuit : registry.circuit.run testContext
      (registryInputsFor beneficiary tag credential) = .ok [] := by
    unfold Circuit.run
    rw [registryCircuitValid]
    simp [registry, EligibilityRegistry, authorizeEligibility,
      registryInputsFor, testContext, uniqueNames, runConstraints,
      Expr.eval, Value.as, Value.pack, canonical_eq,
      sameValue_native_eq, List.lookup_cons, List.lookup_nil,
      eligibility,
      registryInputNamesUnique,
      registryInputNamesUniqueBool,
      beneficiaryEncoding, tagEncoding, credentialEncoding,
      hashEquation,
      Nat.not_le.mpr beneficiaryBound, Nat.not_le.mpr tagBound,
      Nat.not_le.mpr credentialBound,
      show ¬ Field.modulus ≤ 17 by decide,
      Nat.not_le.mpr (show 17 + (credential + beneficiary) < Field.modulus by
        simpa [testContext, hashEquation] using tagBound),
      Except.bind, Bind.bind, Except.pure, Pure.pure,
      Except.map, Functor.map,
      Nat.add_assoc]
  have registryStateReset :
      ({registryStateFor beneficiary tag _root_.Bool.false with
        unshieldedInputs := [], unshieldedOutputs := [],
        unshieldedSpendClaims := []} : LedgerState) =
        registryStateFor beneficiary tag _root_.Bool.false := by
    rfl
  have registryReturns : registry.returns = [] := by
    with_unfolding_all rfl
  have registryEffects : runEffectsWithGuardsAndEnv testContext
      registry.effects registry.effectGuards
      (registryInputsFor beneficiary tag credential)
      (registryStateFor beneficiary tag _root_.Bool.false) =
        .ok ([("spent", .bool _root_.Bool.false),
          ("registeredTag", .native tag),
          ("registeredBeneficiary", .native beneficiary)] ++
          registryInputsFor beneficiary tag credential,
          registryStateFor beneficiary tag _root_.Bool.true) := by
    have effectsShape : registry.effects =
        [.readCell "eligibleBeneficiary" "registeredBeneficiary" .native,
         .require ((Expr.ref (ty := .native) "registeredBeneficiary").eq
           (Expr.ref (ty := .native) "beneficiary")),
         .readCell "eligibilityTag" "registeredTag" .native,
         .require ((Expr.ref (ty := .native) "registeredTag").eq
           (Expr.ref (ty := .native) "tag")),
         .readCell "used" "spent" .bool,
         .require ((Expr.ref "spent").eq (.bool _root_.Bool.false)),
         .writeCell "used" .bool (.bool _root_.Bool.true)] := by
      with_unfolding_all rfl
    rw [show runEffectsWithGuardsAndEnv testContext registry.effects registry.effectGuards
        (registryInputsFor beneficiary tag credential) (registryStateFor beneficiary tag _root_.Bool.false) =
        runEffectsWithEnv testContext registry.effects
          (registryInputsFor beneficiary tag credential)
          (registryStateFor beneficiary tag _root_.Bool.false) by
      with_unfolding_all rfl]
    rw [effectsShape]
    simp only [testContext_cons]
    rw [registryReadBeneficiary]
    simp only [Except.bind, Bind.bind]
    rw [registryRequireBeneficiary]
    simp only [Except.bind, Bind.bind]
    rw [registryReadTag]
    simp only [Except.bind, Bind.bind]
    rw [registryRequireTag]
    simp only [Except.bind, Bind.bind]
    rw [registryReadUsed]
    simp only [Except.bind, Bind.bind]
    have spentStep' : runEffectWithEnv testContext
        (.require ((Expr.ref "spent").eq (Expr.bool _root_.Bool.false)))
        registryEnv3 registryState0 = .ok (registryEnv3, registryState0) := by
      simpa [spentEnv, registryEnv3, registryEnv2, registryEnv1, registryEnv0,
        registryState0, registryStateFor, registryInputsFor] using spentStep
    rw [spentStep']
    simp only [Except.bind, Bind.bind]
    rw [registryWriteUsed]
    rfl
  have callerSuccess : registry.run testContext
      (registryInputsFor beneficiary tag credential)
      (registryStateFor beneficiary tag _root_.Bool.false) =
        .ok ([], registryStateFor beneficiary tag _root_.Bool.true) := by
    unfold Entrypoint.run
    rw [registryDisclosure, registryCircuit]
    simp only [Except.bind, Bind.bind]
    rw [registryStateReset]
    simp only [List.nil_append]
    have bound : {testContext with
        pagedBindings := registry.pagedBindings
        pagedBindingsV2 := registry.pagedBindingsV2} = testContext := by
      with_unfolding_all rfl
    rw [bound, registryEffects]
    simp [Entrypoint.evalReturns, registryReturns, Except.pure, Pure.pure]
  have vaultCircuitValid : vault.circuit.validate
      (evaluationCapabilities testContext) = .ok () := by
    with_unfolding_all rfl
  have vaultInputNamesUnique :
      ["opening", "beneficiary", "tag"].eraseDups.length = 3 := by
    decide
  have vaultInputNamesUniqueBool :
      uniqueNames ["opening", "beneficiary", "tag"] = _root_.Bool.true := by
    decide
  have vaultCircuitSuccess : vault.circuit.run testContext
      (vaultInputsFor opening beneficiary tag) = .ok [] := by
    unfold Circuit.run
    rw [vaultCircuitValid]
    simp [vault, EscrowVault, escrowClaimInputs, vaultInputsFor,
      testContext, uniqueNames, runConstraints, Expr.eval, Value.as,
      Value.pack, canonical_eq, List.lookup_cons, List.lookup_nil,
      Except.map, Functor.map,
      vaultInputNamesUnique, vaultInputNamesUniqueBool,
      openingEncoding, beneficiaryEncoding, tagEncoding,
      Nat.not_le.mpr openingBound, Nat.not_le.mpr beneficiaryBound,
      Nat.not_le.mpr tagBound]
  let claimEnv : EvalEnv := vaultRequest target opening beneficiary tag
  let fundedEnv : EvalEnv :=
    ("funded", .uint (2 ^ 64 - 1) funded) :: claimEnv
  have vaultReadEffect : runEffectWithEnv testContext
      (.readCell "registry" "target" (.bytes 32))
      (vaultInputsFor opening beneficiary tag)
      (vaultStateFor target funded) =
        .ok (claimEnv, vaultStateFor target funded) := by
    simp [runEffectWithEnv, claimEnv, vaultRequest, vaultInputsFor,
      vaultStateFor, testContext, Value.as, Value.pack, canonical_eq,
      List.lookup_cons, List.lookup_nil, targetLength, targetBytes]
    rfl
  have vaultReadPrefix : vault.effects.take 1 =
      [.readCell "registry" "target" (.bytes 32)] := by
    with_unfolding_all rfl
  have vaultReadSuccess : runEffectsWithEnv testContext (vault.effects.take 1)
      (vaultInputsFor opening beneficiary tag) (vaultStateFor target funded) =
        .ok (claimEnv, vaultStateFor target funded) := by
    rw [vaultReadPrefix]
    simp only [testContext_cons]
    rw [vaultReadEffect]
    change Except.ok (claimEnv, vaultStateFor target funded) =
      .ok (claimEnv, vaultStateFor target funded)
    rfl
  let sourceClaim : Claim :=
    ⟨target, selector, opening + beneficiary + tag⟩
  have sourceClaimSuccess : evaluateClaim testContext claimEnv = .ok sourceClaim := by
    simpa [sourceClaim, claimEnv, vaultRequest, Nat.add_assoc] using
      source_claim_fields target opening beneficiary tag targetLength targetBytes
        openingBound beneficiaryBound tagBound claimBound
  have childMatchesClaim : matchesSource testContext opening beneficiary tag
      sourceClaim
      (childFromCall target beneficiary tag (opening + beneficiary + tag)) := by
    simp [matchesSource, sourceClaim, childFromCall, testContext,
      selector_exact, Nat.add_assoc]
  have sourceAdmission : admitted testContext opening beneficiary tag
      sourceClaim
      (childFromCall target beneficiary tag (opening + beneficiary + tag)) =
        _root_.Bool.true := (admitted_iff ..).2 childMatchesClaim
  let releaseEnv : EvalEnv :=
    ("previousCredit", .uint (2 ^ 64 - 1) 0) :: fundedEnv
  have uint64Policy : 2 ^ 64 - 1 ≤ ScalarPolicy.maxUint := by
    decide
  have zeroCanonical : 0 < Field.modulus := by
    decide
  have zeroContext : 0 < testContext.modulus := by
    simpa [testContext] using zeroCanonical
  have fundedCanonical : ¬ Field.modulus ≤ funded := by
    simpa [testContext] using (Nat.not_le.mpr amountEncoding)
  have fundedNotAbove : ¬ 2 ^ 64 - 1 < funded := by
    exact Nat.not_lt.mpr fundedBound
  have fundedNonzero : funded ≠ 0 := by
    exact Nat.ne_of_gt fundedPositive
  have fundedNonzeroCheck : (funded == 0) = _root_.Bool.false := by
    exact beq_eq_false_iff_ne.mpr fundedNonzero
  have fundedRefSuccess :
      (Expr.ref (ty := .uint (2 ^ 64 - 1)) "funded").eval testContext fundedEnv =
        .ok funded := by
    simp [Expr.eval, fundedEnv, claimEnv, vaultRequest, vaultInputsFor,
      testContext, Value.as, canonical_eq, List.lookup_cons,
      uint64Policy, fundedBound, fundedCanonical]
    rfl
  have fundedCastSuccess :
      (Expr.cast .native (Expr.ref (ty := .uint (2 ^ 64 - 1)) "funded")).eval
        testContext fundedEnv = .ok funded := by
    rw [Noctium.Verification.ScalarNormalization.eval_cast_scalar
      testContext fundedEnv (Expr.ref "funded") (.uint (2 ^ 64 - 1)) .native
      funded fundedRefSuccess]
    simp [Noctium.Verification.ScalarNormalization.scalarCast,
      Noctium.Verification.ScalarNormalization.number, amountEncoding]
  have creditRefSuccess :
      (Expr.ref (ty := .uint (2 ^ 64 - 1)) "previousCredit").eval
        testContext releaseEnv = .ok 0 := by
    simp [Expr.eval, releaseEnv, fundedEnv, claimEnv, vaultRequest,
      vaultInputsFor, testContext, Value.as, canonical_eq,
      List.lookup_cons, uint64Policy, zeroCanonical]
    rfl
  have creditCastSuccess :
      (Expr.cast .native
        (Expr.ref (ty := .uint (2 ^ 64 - 1)) "previousCredit")).eval
        testContext releaseEnv = .ok 0 := by
    rw [Noctium.Verification.ScalarNormalization.eval_cast_scalar
      testContext releaseEnv (Expr.ref "previousCredit")
      (.uint (2 ^ 64 - 1)) .native 0 creditRefSuccess]
    simp [Noctium.Verification.ScalarNormalization.scalarCast,
      Noctium.Verification.ScalarNormalization.number, zeroContext]
  have fundedZeroCheck :
      ((Expr.cast .native (Expr.ref (ty := .uint (2 ^ 64 - 1)) "funded")).eq
        (Expr.native 0)).eval testContext fundedEnv = .ok _root_.Bool.false := by
    simp [Expr.eval, fundedCastSuccess, sameValue_native_eq, fundedNonzero,
      fundedNonzeroCheck, zeroContext]
    change Except.ok (funded == 0) = Except.ok _root_.Bool.false
    rw [fundedNonzeroCheck]
  have fundedGuardSuccess :
      ((((Expr.cast .native (Expr.ref (ty := .uint (2 ^ 64 - 1)) "funded")).eq
          (Expr.native 0)).eq (.bool _root_.Bool.false)).eval testContext fundedEnv) =
        .ok _root_.Bool.true := by
    simp [Expr.eval, fundedZeroCheck, zeroContext]
    rfl
  have creditGuardSuccess :
      (((Expr.cast .native (Expr.ref (ty := .uint (2 ^ 64 - 1)) "previousCredit")).eq
          (Expr.native 0)).eval testContext releaseEnv) = .ok _root_.Bool.true := by
    simp [Expr.eval, creditCastSuccess, sameValue_native_eq, zeroContext]
    rfl
  let vaultInitial : LedgerState := vaultStateFor target funded
  let vaultLocked : LedgerState :=
    { cells := [("locked", .uint (2 ^ 64 - 1) 0),
      ("payee", .native 0), ("credited", .uint (2 ^ 64 - 1) 0),
      ("registry", .bytes 32 target)] }
  let vaultCredited : LedgerState :=
    { cells := [("credited", .uint (2 ^ 64 - 1) funded),
      ("locked", .uint (2 ^ 64 - 1) 0), ("payee", .native 0),
      ("registry", .bytes 32 target)] }
  have readFundedSuccess : runEffectWithEnv testContext
      (.readCell "locked" "funded" (.uint (2 ^ 64 - 1)))
      claimEnv vaultInitial = .ok (fundedEnv, vaultInitial) := by
    simp [runEffectWithEnv, claimEnv, fundedEnv, vaultInitial,
      vaultRequest, vaultInputsFor, vaultStateFor, testContext,
      Value.as, Value.pack, canonical_eq, List.lookup_cons,
      uint64Policy, fundedBound, fundedCanonical]
    rfl
  have requireFundedSuccess : runEffectWithEnv testContext
      (.require ((((Expr.cast .native
        (Expr.ref (ty := .uint (2 ^ 64 - 1)) "funded")).eq
          (Expr.native 0)).eq (.bool _root_.Bool.false))))
      fundedEnv vaultInitial = .ok (fundedEnv, vaultInitial) := by
    simp [runEffectWithEnv, fundedGuardSuccess]
    rfl
  have readCreditSuccess : runEffectWithEnv testContext
      (.readCell "credited" "previousCredit" (.uint (2 ^ 64 - 1)))
      fundedEnv vaultInitial = .ok (releaseEnv, vaultInitial) := by
    simp [runEffectWithEnv, releaseEnv, fundedEnv, claimEnv,
      vaultInitial, vaultRequest, vaultInputsFor, vaultStateFor,
      testContext, Value.as, Value.pack, canonical_eq,
      List.lookup_cons, uint64Policy, zeroCanonical]
    rfl
  have requireCreditSuccess : runEffectWithEnv testContext
      (.require ((Expr.cast .native
        (Expr.ref (ty := .uint (2 ^ 64 - 1)) "previousCredit")).eq
          (Expr.native 0)))
      releaseEnv vaultInitial = .ok (releaseEnv, vaultInitial) := by
    simp [runEffectWithEnv, creditGuardSuccess]
    rfl
  have writeLockedSuccess : runEffectWithEnv testContext
      (.writeCell "locked" (.uint (2 ^ 64 - 1)) (.uint (2 ^ 64 - 1) 0))
      releaseEnv vaultInitial = .ok (releaseEnv, vaultLocked) := by
    simp [runEffectWithEnv, vaultLocked, vaultInitial, releaseEnv,
      vaultStateFor, testContext, Expr.eval, Value.as, Value.pack,
      canonical_eq, updateAssoc, List.lookup_cons, uint64Policy,
      zeroCanonical, fundedBound]
    rfl
  have writeCreditedSuccess : runEffectWithEnv testContext
      (.writeCell "credited" (.uint (2 ^ 64 - 1))
        (Expr.ref (ty := .uint (2 ^ 64 - 1)) "funded"))
      releaseEnv vaultLocked = .ok (releaseEnv, vaultCredited) := by
    simp [runEffectWithEnv, vaultCredited, vaultLocked, vaultInitial,
      releaseEnv, fundedEnv, claimEnv, vaultRequest, vaultInputsFor,
      vaultStateFor, testContext, Expr.eval, Value.as, Value.pack,
      canonical_eq, updateAssoc, List.lookup_cons, uint64Policy,
      fundedBound, fundedCanonical]
    rfl
  have writePayeeSuccess : runEffectWithEnv testContext
      (.writeCell "payee" .native
        (.disclose (⟨"examples/EligibilityEscrowComposition.lean", 52, 20⟩ : SourceSpan)
          (Expr.ref (ty := .native) "beneficiary")))
      releaseEnv vaultCredited =
        .ok (releaseEnv, vaultStateAfterFor target funded beneficiary) := by
    simp [runEffectWithEnv, vaultStateAfterFor, vaultCredited,
      vaultLocked, vaultInitial, releaseEnv, fundedEnv, claimEnv,
      vaultRequest, vaultInputsFor, vaultStateFor, testContext,
      Expr.eval, Value.as, Value.pack, canonical_eq, updateAssoc,
      List.lookup_cons, beneficiaryEncoding,
      Nat.not_le.mpr beneficiaryBound]
    rfl
  have vaultReleaseSuccess : runEffectsWithEnv testContext (vault.effects.drop 2)
      claimEnv (vaultStateFor target funded) =
        .ok (releaseEnv, vaultStateAfterFor target funded beneficiary) := by
    have releaseEffectsShape : vault.effects.drop 2 =
        [.readCell "locked" "funded" (.uint (2 ^ 64 - 1)),
         .require ((((Expr.cast .native
           (Expr.ref (ty := .uint (2 ^ 64 - 1)) "funded")).eq
             (Expr.native 0)).eq (.bool _root_.Bool.false))),
         .readCell "credited" "previousCredit" (.uint (2 ^ 64 - 1)),
         .require ((Expr.cast .native
           (Expr.ref (ty := .uint (2 ^ 64 - 1)) "previousCredit")).eq
             (Expr.native 0)),
         .writeCell "locked" (.uint (2 ^ 64 - 1)) (.uint (2 ^ 64 - 1) 0),
         .writeCell "credited" (.uint (2 ^ 64 - 1))
           (Expr.ref (ty := .uint (2 ^ 64 - 1)) "funded"),
         .writeCell "payee" .native
           (.disclose (⟨"examples/EligibilityEscrowComposition.lean", 52, 20⟩ : SourceSpan)
             (Expr.ref (ty := .native) "beneficiary"))] := by
      with_unfolding_all rfl
    rw [releaseEffectsShape]
    simp only [testContext_cons]
    rw [readFundedSuccess]
    simp only [Except.bind, Bind.bind]
    rw [requireFundedSuccess]
    simp only [Except.bind, Bind.bind]
    rw [readCreditSuccess]
    simp only [Except.bind, Bind.bind]
    rw [requireCreditSuccess]
    simp only [Except.bind, Bind.bind]
    rw [writeLockedSuccess]
    simp only [Except.bind, Bind.bind]
    rw [writeCreditedSuccess]
    simp only [Except.bind, Bind.bind]
    rw [writePayeeSuccess]
    rfl
  have sourceSuccess : composedAuthenticatedFor opening beneficiary tag credential
      (childFromCall target beneficiary tag (opening + beneficiary + tag))
      (registryStateFor beneficiary tag _root_.Bool.false)
      (vaultStateFor target funded) =
        .ok (registryStateFor beneficiary tag _root_.Bool.true,
          vaultStateAfterFor target funded beneficiary) := by
    unfold composedAuthenticatedFor
    simp only [callerSuccess, vaultCircuitSuccess, vaultReadSuccess,
      Except.bind, Bind.bind]
    simp only [sourceClaimSuccess]
    rw [sourceAdmission, vaultReleaseSuccess]
    rfl
  exact sourceSuccess

/-- For every valid target and positive UInt64 funding amount, the two actual
source operations authorize the registry and move the vault's full locked
balance into credit. The host child matches the vault's evaluated claim under
the explicit sum hash oracle in `testContext`. -/
theorem parameterized_pair_source_state_invariant
    (target : List Nat) (funded opening beneficiary tag credential : Nat)
    (targetLength : target.length = 32)
    (targetBytes : target.all (· ≤ 255) = _root_.Bool.true)
    (fundedPositive : 0 < funded)
    (fundedBound : funded ≤ 2 ^ 64 - 1)
    (openingBound : opening < Field.modulus)
    (beneficiaryBound : beneficiary < Field.modulus)
    (tagBound : tag < Field.modulus)
    (credentialBound : credential < Field.modulus)
    (eligibility : 17 + credential + beneficiary = tag)
    (claimBound : opening + beneficiary + tag < Field.modulus) :
    let beforeRegistry := registryStateFor beneficiary tag _root_.Bool.false
    let beforeVault := vaultStateFor target funded
    let afterRegistry := registryStateFor beneficiary tag _root_.Bool.true
    let afterVault := vaultStateAfterFor target funded beneficiary
    composedAuthenticatedFor opening beneficiary tag credential
      (childFromCall target beneficiary tag (opening + beneficiary + tag))
      beforeRegistry beforeVault = .ok (afterRegistry, afterVault) ∧
    observedUsed beforeRegistry = some _root_.Bool.false ∧
    observedUsed afterRegistry = some _root_.Bool.true ∧
    observedLocked beforeVault = some funded ∧
    observedCredit beforeVault = some 0 ∧
    observedLocked afterVault = some 0 ∧
    observedCredit afterVault = some funded ∧
    observedPayee afterVault = some beneficiary ∧
    escrowAllocation beforeVault = some funded ∧
    escrowAllocation afterVault = some funded := by
  dsimp
  have source := parameterized_source_result target funded opening beneficiary tag credential
    targetLength targetBytes fundedPositive fundedBound openingBound beneficiaryBound tagBound
    credentialBound eligibility claimBound
  refine ⟨source, ?_⟩
  simp [observedUsed, observedLocked, observedCredit, observedPayee,
    escrowAllocation, registryStateFor, vaultStateFor, vaultStateAfterFor,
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
