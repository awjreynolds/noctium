import Noctium.Verification.AtomicPair
import proofs.EligibilityEscrowPair

namespace Noctium.EligibilityEscrowAtomicPair

open Verification.AtomicPair
open EligibilityEscrowPair (Request submit)
open EligibilityEscrowAuthenticated (Child admitted composedWith registryInputsFor vaultInputsFor)
open EligibilityEscrowCompositionProof (Claim evaluateClaim registry vault)

abbrev Owners := Snapshot LedgerState LedgerState

/-- The vault proposes a claim and a successor using only its entering ledger. -/
private def vaultRelease (ctx : EvalContext) (q : Request) (state : LedgerState) :
    Except String (Claim × LedgerState) := do
  let inputs := vaultInputsFor q.opening.val q.beneficiary.val q.tag.val
  let _ ← vault.circuit.run ctx inputs
  let (env, readState) ← runEffectsWithEnv ctx (vault.effects.take 1) inputs state
  let claim ← evaluateClaim ctx env
  let (_, released) ← runEffectsWithEnv ctx (vault.effects.drop 2) env readState
  return (claim, released)

/-- The vault is the caller and the registry is the callee. Both operations
propose successors against their own entering ledgers. The host supplies the
child for the source claim check. Host authentication of the installed calls,
intent identifier and final decision against the entering snapshot is a premise
of the AtomicPair model. -/
def pair (ctx : EvalContext) (q : Request) (child : Child) :
    Pair LedgerState LedgerState Claim where
  first state := (vaultRelease ctx q state).toOption
  second claim state :=
    if admitted ctx q.opening.val q.beneficiary.val q.tag.val claim child = Bool.true then
      ((registry.run ctx (registryInputsFor q.beneficiary.val q.tag.val q.credential.val)
        state).toOption.map Prod.snd)
    else none

variable {ctx : EvalContext} {q : Request} {child : Child}

/-- Both orderings yield the same successful pair. The source submit returns
registry then vault. AtomicPair keeps the vault as caller. This equivalence
covers successful successors and leaves source error messages outside the model. -/
theorem source_success_iff (owners : Owners) (authorized released : LedgerState) :
    submit ctx q child owners.callee owners.caller = .ok (authorized, released) ↔
      ∃ claim, (pair ctx q child).first owners.caller = some (claim, released) ∧
        (pair ctx q child).second claim owners.callee = some authorized := by
  simp only [submit, composedWith, pair, vaultRelease, Bind.bind, Except.bind,
    Pure.pure, Except.pure]
  generalize vaultInputsFor q.opening.val q.beneficiary.val q.tag.val = input
  cases registryRun : registry.run ctx
      (registryInputsFor q.beneficiary.val q.tag.val q.credential.val) owners.callee with
  | error message => simp [Except.toOption]
  | ok registryResult =>
    rcases registryResult with ⟨registryEnv, registryNext⟩
    cases circuit : vault.circuit.run ctx input with
    | error message => simp [Except.toOption]
    | ok vaultEnv =>
      cases sourceRead : runEffectsWithEnv ctx (vault.effects.take 1) input owners.caller with
      | error message => simp [Except.toOption]
      | ok readResult =>
        rcases readResult with ⟨sourceEnv, sourceState⟩
        cases evaluated : evaluateClaim ctx sourceEnv with
        | error message => simp [evaluated, Except.toOption]
        | ok claim =>
          cases pay : runEffectsWithEnv ctx (vault.effects.drop 2) sourceEnv sourceState with
          | error message =>
            by_cases h : admitted ctx q.opening.val q.beneficiary.val q.tag.val claim child =
                Bool.true <;>
              simp [evaluated, pay, h, Except.toOption]
          | ok payResult =>
            rcases payResult with ⟨releaseEnv, vaultNext⟩
            by_cases h : admitted ctx q.opening.val q.beneficiary.val q.tag.val claim child =
                Bool.true <;>
              simp [evaluated, pay, h, Except.toOption, and_assoc]
            exact and_comm

variable {id : IntentId} {owners next : Owners} {accepted : _root_.Bool}

/-- Fresh host acceptance commits exactly the successful source successors,
and extends the intent list with this identifier. -/
theorem commit_fresh_iff (fresh : id ∉ owners.spent) :
    commit (pair ctx q child) id Bool.true owners = some next ↔
      submit ctx q child owners.callee owners.caller = .ok (next.callee, next.caller) ∧
      next.spent = id :: owners.spent := by
  rw [committed, source_success_iff]
  simp [fresh, and_comm]

theorem intent_spent (success : commit (pair ctx q child) id accepted owners = some next) :
    id ∉ owners.spent ∧ next.spent = id :: owners.spent := by
  obtain ⟨_, fresh, spent, _⟩ := (committed _).mp success
  exact ⟨fresh, spent⟩

/-- The three ways to withhold a commit cover host rejection, a previously
spent intent, and failure of the source pair. All preserve the entire snapshot. -/
theorem rollback
    (failure : accepted = Bool.false ∨ id ∈ owners.spent ∨
      ∃ message, submit ctx q child owners.callee owners.caller = .error message) :
    settle (pair ctx q child) id accepted owners = owners := by
  apply unchanged
  cases h : commit (pair ctx q child) id accepted owners with
  | none => rfl
  | some next =>
    obtain ⟨decision, fresh, _, claim⟩ := (committed _).mp h
    rcases failure with refused | spent | ⟨message, failed⟩
    · simp [refused] at decision
    · exact False.elim (fresh spent)
    · have success := (source_success_iff owners next.callee next.caller).mpr claim
      rw [failed] at success
      contradiction

theorem settle_fresh (fresh : id ∉ owners.spent) :
    settle (pair ctx q child) id Bool.true owners =
      match submit ctx q child owners.callee owners.caller with
      | .error _ => owners
      | .ok (authorized, released) => ⟨released, authorized, id :: owners.spent⟩ := by
  cases sourceRun : submit ctx q child owners.callee owners.caller with
  | error error =>
    exact rollback (Or.inr (Or.inr ⟨error, sourceRun⟩))
  | ok result =>
    rcases result with ⟨authorized, released⟩
    have committed : commit (pair ctx q child) id Bool.true owners =
        some ⟨released, authorized, id :: owners.spent⟩ :=
      (commit_fresh_iff fresh).mpr ⟨sourceRun, rfl⟩
    simp [settle, committed]

end Noctium.EligibilityEscrowAtomicPair
