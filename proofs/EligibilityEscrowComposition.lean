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
  let bound := {ctx with
    pagedBindings := vault.pagedBindings
    pagedBindingsV2 := vault.pagedBindingsV2}
  change runEffectsWithEnv bound vault.effects (outputs ++ env)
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
  obtain ⟨_, _, claimOk⟩ := bind_ok claimOk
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

def vaultInputs : EvalEnv :=
  [("opening", .native 11), ("beneficiary", .native 7), ("tag", .native 33)]

def vaultBefore : LedgerState := {
  cells := [("payee", .native 0), ("credited", .uint (2 ^ 64 - 1) 0),
    ("locked", .uint (2 ^ 64 - 1) 42), ("registry", .bytes 32 (word 2))]
}

def vaultAfter : LedgerState := {
  vaultBefore with cells := [("payee", .native 7), ("credited", .uint (2 ^ 64 - 1) 42),
    ("locked", .uint (2 ^ 64 - 1) 0), ("registry", .bytes 32 (word 2))]
}

/-- A source-level composition boundary. The registry and vault use their actual
circuits and effects. Host admission accepts only the fixed pilot claim, which
assumes the registry operation sits at address `word 2`. A failure returns no
pair of states. This models atomic admission, not general claim authentication
or native finality. -/
def composedWith (tail : List Effect) (registryState vaultState : LedgerState) :
    Except String (LedgerState × LedgerState) := do
  let (_, authorized) ← registry.run testContext registryInputs registryState
  let _ ← vault.circuit.run testContext vaultInputs
  let (claimEnv, readState) ←
    runEffectsWithEnv testContext (vault.effects.take 1) vaultInputs vaultState
  let claim ← evaluateClaim testContext claimEnv
  if claim = approved then
    pure ()
  else
    throw "claim differs from authorized registry call"
  let (_, released) ←
    runEffectsWithEnv testContext tail claimEnv readState
  return (authorized, released)

def composed : LedgerState → LedgerState → Except String (LedgerState × LedgerState) :=
  composedWith (vault.effects.drop 2)

/-- Mutation of the actual source effect list: omit the credited write. -/
def droppedCredit : LedgerState → LedgerState → Except String (LedgerState × LedgerState) :=
  composedWith ((vault.effects.take 7 ++ vault.effects.drop 8).drop 2)

theorem composed_release :
    composed registryBefore vaultBefore = .ok (registryAfter, vaultAfter) := by
  with_unfolding_all rfl

theorem composed_replay_refused :
    composed registryAfter vaultAfter = .error "state transition guard failed" := by
  with_unfolding_all rfl

/-- The mutated source operation preserves all other effects but leaves the
public credit at zero. One successful request is the reduced counterexample. -/
def missingCredit : LedgerState := {
  vaultBefore with cells := [("payee", .native 7), ("locked", .uint (2 ^ 64 - 1) 0),
    ("credited", .uint (2 ^ 64 - 1) 0), ("registry", .bytes 32 (word 2))]
}

/-- Read the public UInt64 credit by its source cell name and type. -/
def observedCredit (state : LedgerState) : Option Nat :=
  match state.cells.lookup "credited" with
  | some (.uint bound amount) =>
    if bound = 2 ^ 64 - 1 then some amount else none
  | _ => none

theorem dropped_credit_first_step :
    droppedCredit registryBefore vaultBefore = .ok (registryAfter, missingCredit) ∧
    observedCredit missingCredit = some 0 ∧ observedCredit vaultAfter = some 42 := by
  with_unfolding_all exact ⟨rfl, rfl, rfl⟩

/-- A failed attempt leaves both owner states at the start of that attempt.
The result records admission and the complete pair, so a second attempt is
evaluated against the state committed by the first. -/
def attempt (operation : LedgerState → LedgerState →
    Except String (LedgerState × LedgerState))
    (before : LedgerState × LedgerState) : _root_.Bool × (LedgerState × LedgerState) :=
  match operation before.1 before.2 with
  | .ok next => (_root_.Bool.true, next)
  | .error _ => (_root_.Bool.false, before)

def twoAttempts (operation : LedgerState → LedgerState →
    Except String (LedgerState × LedgerState)) :
    List (_root_.Bool × (LedgerState × LedgerState)) :=
  let first := attempt operation (registryBefore, vaultBefore)
  [first, attempt operation first.2]

def publicCreditTrace (operation : LedgerState → LedgerState →
    Except String (LedgerState × LedgerState)) :
    List (_root_.Bool × Option Nat) :=
  (twoAttempts operation).map fun step => (step.1, observedCredit step.2.2)

theorem composed_two_step_sequence :
    twoAttempts composed =
      [(_root_.Bool.true, (registryAfter, vaultAfter)),
       (_root_.Bool.false, (registryAfter, vaultAfter))] := by
  with_unfolding_all rfl

/-- Both policies admit the first request. The first public credit differs
there, so the one-request prefix is a reduced distinguishing sequence. -/
theorem dropped_credit_reduced_counterexample :
    publicCreditTrace composed =
      [(_root_.Bool.true, some 42), (_root_.Bool.false, some 42)] ∧
    publicCreditTrace droppedCredit =
      [(_root_.Bool.true, some 0), (_root_.Bool.false, some 0)] ∧
    (publicCreditTrace composed).take 0 = (publicCreditTrace droppedCredit).take 0 ∧
    (publicCreditTrace composed)[0]? ≠ (publicCreditTrace droppedCredit)[0]? := by
  have altered : twoAttempts droppedCredit =
      [(_root_.Bool.true, (registryAfter, missingCredit)),
       (_root_.Bool.false, (registryAfter, missingCredit))] := by
    with_unfolding_all rfl
  have baselineTrace : publicCreditTrace composed =
      [(_root_.Bool.true, some 42), (_root_.Bool.false, some 42)] := by
    unfold publicCreditTrace
    rw [composed_two_step_sequence]
    rfl
  have alteredTrace : publicCreditTrace droppedCredit =
      [(_root_.Bool.true, some 0), (_root_.Bool.false, some 0)] := by
    unfold publicCreditTrace
    rw [altered]
    rfl
  refine ⟨baselineTrace, alteredTrace, ?_, ?_⟩
  · rw [baselineTrace, alteredTrace]
    rfl
  · rw [baselineTrace, alteredTrace]
    decide

end Noctium.EligibilityEscrowCompositionProof
