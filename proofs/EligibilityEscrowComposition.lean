import examples.EligibilityEscrowComposition
import Noctium.Verification.SourceEffects

namespace Noctium.EligibilityEscrowCompositionProof

def registry : Entrypoint := EligibilityRegistry.entrypoints[0]'(by decide)
def vault : Entrypoint := EscrowVault.entrypoints[0]'(by decide)

theorem source_operations :
    registry.name = "authorize" ∧ vault.name = "release" ∧
    registry.circuit.inputs.map (fun input => (input.name, input.visibility)) =
      [("beneficiary", .private), ("tag", .private), ("credential", .private)] ∧
    vault.circuit.inputs.map (fun input => (input.name, input.visibility)) =
      [("opening", .private), ("beneficiary", .private), ("tag", .private)] ∧
    Disclosure.entrypoint registry = .ok () ∧
    Disclosure.entrypoint vault = .ok () := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The second vault effect is the claim. The first reads its destination from
the vault's registry cell. No credit write precedes the claim. -/
theorem claim_before_credit :
    vault.effects[0]? = some (.readCell "registry" "target" (.bytes 32)) ∧
    (∃ destination selector commitment,
      vault.effects[1]? = some (.claimContractCall destination selector commitment) ∧
      selector = .bytes32Literal (EntryPointHash.hash registry.name)) ∧
    vault.effects[7]? = some (.writeCell "credited" (.uint (2 ^ 64 - 1)) (.ref "funded")) := by
  refine ⟨rfl, ?_, rfl⟩
  refine ⟨_, _, _, rfl, ?_⟩
  change Expr.bytes32Literal _ = Expr.bytes32Literal (EntryPointHash.hash "authorize")
  congr 1
  decide +kernel

/-- The ordinary single-contract evaluator has no implementation for a
cross-contract claim. The separate operation's success therefore requires a
host-authenticated, ordered two-call intent. -/
def claimEffect : Effect := vault.effects[1]'(by decide)

theorem reference_refuses_claim (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) :
    runEffectWithEnv ctx claimEffect env state =
      .error "reference evaluator does not execute cross-contract claims" := by
  rfl

private theorem bind_ok {α β : Type} {e : Except String α} {f : α → Except String β}
    {y : β} (h : (e >>= f) = .ok y) :
    ∃ x, e = .ok x ∧ f x = .ok y := by
  cases e with
  | error _ => contradiction
  | ok x => exact ⟨x, rfl, h⟩

private def initial (state : LedgerState) : LedgerState :=
  {state with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}

theorem vault_cannot_run_alone (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (result : EvalEnv × LedgerState) : vault.run ctx env state ≠ .ok result := by
  intro success
  unfold Entrypoint.run at success
  dsimp only at success
  split at success <;> try contradiction
  obtain ⟨outputs, _, success⟩ := bind_ok success
  obtain ⟨frame, effects, _⟩ := bind_ok success
  change runEffectsWithEnv ctx vault.effects (outputs ++ env)
    (initial state) = .ok frame at effects
  unfold runEffectsWithEnv at effects
  have order : vault.effects =
      .readCell "registry" "target" (.bytes 32) :: claimEffect :: vault.effects.drop 2 := by
    rfl
  rw [order] at effects
  rw [List.foldlM_cons] at effects
  obtain ⟨_, _, tail⟩ := bind_ok effects
  rw [List.foldlM_cons] at tail
  obtain ⟨_, claimOk, _⟩ := bind_ok tail
  change runEffectWithEnv ctx claimEffect _ _ = .ok _ at claimOk
  rw [reference_refuses_claim] at claimOk
  contradiction

structure Claim where
  target : List Nat
  selector : List Nat
  commitment : Nat
  deriving DecidableEq

/-- Evaluate the three expressions in the actual source claim after the
preceding registry read has bound target. This is a pure prefix check, not a
second implementation of ledger settlement. -/
def evaluateClaim (ctx : EvalContext) (env : EvalEnv) : Except String Claim :=
  match claimEffect with
  | .claimContractCall target selector commitment => do
      return ⟨← target.eval ctx env, ← selector.eval ctx env, ← commitment.eval ctx env⟩
  | _ => .error "missing eligibility claim"

def testContext : EvalContext := {
  modulus := Field.modulus
  transientHash := fun words => .ok words.sum
  poseidon2 := fun domain secret recipient => .ok (domain + secret + recipient)
}

private def word (value : Nat) : List Nat := value :: List.replicate 31 0

def request (target : List Nat) : EvalEnv :=
  [("target", .bytes 32 target), ("opening", .native 11),
   ("beneficiary", .native 7), ("tag", .native 33)]

def selector : List Nat :=
  [243, 38, 40, 26, 216, 227, 109, 169, 209, 224, 29, 117, 253, 49, 112, 34,
   54, 255, 144, 47, 221, 109, 159, 48, 105, 79, 92, 164, 26, 158, 186, 45]

theorem selector_exact : selector = EntryPointHash.hash registry.name := by
  change selector = EntryPointHash.hash "authorize"
  decide +kernel

def approved : Claim := ⟨word 2, selector, 51⟩

def admitted (claim : Claim) : Prop := claim = approved

theorem approved_claim : evaluateClaim testContext (request (word 2)) = .ok approved := by
  with_unfolding_all rfl

/-- A changed target leaves the private opening and disclosed commitment
unchanged. The reviewed registry address rejects the resulting claim. -/
theorem wrong_registry :
    evaluateClaim testContext (request (word 3)) =
      .ok {approved with target := word 3} ∧
    ¬ admitted {approved with target := word 3} := by
  constructor
  · with_unfolding_all rfl
  · intro equal
    have address := congrArg Claim.target equal
    simp [approved, word] at address

def registryBefore : LedgerState := {
  cells := [("used", .bool Bool.false), ("eligibilityTag", .native 33),
    ("eligibleBeneficiary", .native 7)]
}

def registryAfter : LedgerState := {
  registryBefore with cells := [("used", .bool Bool.true), ("eligibilityTag", .native 33),
    ("eligibleBeneficiary", .native 7)]
}

def registryInputs : EvalEnv :=
  [("beneficiary", .native 7), ("tag", .native 33), ("credential", .native 9)]

theorem registry_authorizes :
    registry.run testContext registryInputs registryBefore = .ok ([], registryAfter) := by
  with_unfolding_all rfl

end Noctium.EligibilityEscrowCompositionProof
