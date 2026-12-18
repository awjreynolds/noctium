import Noctium.Witness.HostCasCorrelation

/-! A small executable Lean model of the private journal handoff.

This model covers staged-write authorization, freeze after successful execution,
immutable transaction binding, persistence/submission evidence, uncertain and
terminal host notices, and the point where an accepted attempt may issue CAS.
The host is trusted to report actual persistence, submission, and ledger
acceptance. The model does not prove SHA-256, transaction construction, ledger
receipt authenticity, durable storage, or correspondence between this Lean
function and the Rust implementation. Authorization claims apply to states
with a successful `Reachable` witness from `initial`. `State` is public in
this model, so hand-built values outside `Reachable` are outside those claims.
`finishIssuedCas` also requires exact `state.issuedCas requestId` evidence; its
callers must establish reachability when relying on the journal authorization
theorems. -/

namespace Noctium.Witness.JournalLifecycle

open Noctium.Witness.HostCasCorrelation

def stageOperation : String := "private_state.stage.v1"

structure Capability where
  id : String
  namespaceName : String
  keyPrefix : String
  operations : List String
  deriving DecidableEq, Repr

structure Context where
  namespaceName : String
  attemptId : String
  baseRevision : String
  contractAddress : String
  entrypoint : String
  stageCapability : String
  commitCapability : String
  capabilities : List Capability
  deriving DecidableEq, Repr

private def hasOperation (capability : Capability) (operation : String) : Bool :=
  capability.operations.contains operation

private def listHasPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | expected :: expectedRest, actual :: actualRest =>
      expected == actual && listHasPrefix expectedRest actualRest

private def stringHasPrefix (value expectedPrefix : String) : Bool :=
  listHasPrefix expectedPrefix.toList value.toList

private def endsInSlash (value : String) : Bool :=
  value.toList.getLast? == some '/'

private def coversKey (capability : Capability) (key : String) : Bool :=
  if endsInSlash capability.keyPrefix then stringHasPrefix key capability.keyPrefix
  else key == capability.keyPrefix

private def matchingGrant (context : Context) (id operation key : String) : Bool :=
  context.capabilities.any fun capability =>
    capability.id == id && capability.namespaceName == context.namespaceName &&
    hasOperation capability operation && coversKey capability key

private def commitGrantExists (context : Context) : Bool :=
  context.capabilities.any fun capability =>
    capability.id == context.commitCapability &&
    capability.namespaceName == context.namespaceName &&
    hasOperation capability casOperation

private def asciiHostNameChar (character : Char) : Bool :=
  ('a' ≤ character && character ≤ 'z') ||
  ('A' ≤ character && character ≤ 'Z') ||
  ('0' ≤ character && character ≤ '9') ||
  character == '_' || character == '-' || character == '.' || character == ':'

private def splitKeyParts : List Char → List (List Char)
  | [] => [[]]
  | '/' :: rest => [] :: splitKeyParts rest
  | character :: rest =>
      match splitKeyParts rest with
      | [] => [[character]]
      | part :: parts => (character :: part) :: parts

private def validJournalKey (key : String) : Bool :=
  !key.isEmpty && key.utf8ByteSize ≤ 128 && !stringHasPrefix key "/" &&
    !endsInSlash key &&
    key.toList.all (fun character => character == '/' || asciiHostNameChar character) &&
    (splitKeyParts key.toList).all (fun part =>
      !part.isEmpty && !(part == ['.']) && !(part == ['.', '.']))

def Context.commitCapabilityGranted (context : Context) : Bool :=
  commitGrantExists context

def Context.mayStage (context : Context) (key : String) : Bool :=
  validJournalKey key &&
    matchingGrant context context.stageCapability stageOperation key &&
    matchingGrant context context.commitCapability casOperation key

/-! `Context.valid` intentionally checks only the inputs used below: canonical
attempt/revision identities and an exact namespace/id/CAS-operation commit
grant. The production host constructor also checks capability uniqueness and
syntax, prefixes, operation/provider descriptors, quotas, and target metadata.
This model treats those constructor checks as an upstream boundary. -/
def Context.valid (context : Context) : Bool :=
  canonicalHash context.attemptId && validRevision context.baseRevision &&
  !context.namespaceName.isEmpty && context.commitCapabilityGranted

inductive Phase where
  | open
  | prepared
  | submitted
  | uncertain
  | awaitingCas
  | partiallyAccepted
  | committed
  | rejected
  | cancelled
  | failed
  | conflicted
  deriving DecidableEq, Repr

inductive Effect where
  | none
  | requestCas
  | dropJournal
  deriving DecidableEq, Repr

structure State where
  context : Context
  phase : Phase
  stagedWrites : List (String × String)
  frozenWrites : Option (List (String × String))
  transactionId : Option String
  journalDigest : Option String
  successfulExecution : Bool
  persisted : Bool
  submitted : Bool
  accepted : Bool
  terminalRevision : Option String
  deriving DecidableEq, Repr

structure Step where
  state : State
  effect : Effect
  deriving DecidableEq, Repr

inductive Event where
  | stage (key value : String)
  | executionSucceeded (journalDigest : String)
  | executionFailed
  | cancel
  | bind (transactionId attemptId : String)
  | persisted (transactionId attemptId : String)
  | submitted (transactionId attemptId : String)
  | uncertain (transactionId attemptId : String)
  | accepted (transactionId attemptId : String)
  | partiallyAccepted (transactionId attemptId : String)
  | rejected (transactionId attemptId : String)
  | casCommitted (transactionId attemptId baseRevision revision : String)
  | casConflict (transactionId attemptId baseRevision revision : String)
  deriving DecidableEq, Repr

def initial (context : Context) : Option State :=
  if context.valid then
    some {
      context
      phase := .open
      stagedWrites := []
      frozenWrites := none
      transactionId := none
      journalDigest := none
      successfulExecution := false
      persisted := false
      submitted := false
      accepted := false
      terminalRevision := none
    }
  else none

private def upsertWrite (writes : List (String × String))
    (key value : String) : List (String × String) :=
  (writes.filter fun write => write.1 != key) ++ [(key, value)]

private def State.identityMatches (state : State) (transactionId attemptId : String) : Bool :=
  canonicalHash transactionId && state.transactionId == some transactionId &&
    canonicalHash attemptId && state.context.attemptId == attemptId

private def State.casReady (state : State) : Bool :=
  state.successfulExecution && state.transactionId.isSome && state.persisted &&
    state.submitted && state.context.commitCapabilityGranted &&
    state.frozenWrites.isSome && state.journalDigest.isSome

private def State.validCasResponse (state : State) (transactionId attemptId
    baseRevision revision : String) : Bool :=
  state.identityMatches transactionId attemptId &&
    baseRevision == state.context.baseRevision &&
    validRevision baseRevision && validRevision revision && revision != baseRevision

private def transitionStep (state : State) (effect : Effect) : Option Step :=
  some ⟨state, effect⟩

def apply (state : State) : Event → Option Step
  | .stage key value =>
      if state.phase == .open && state.context.mayStage key then
        transitionStep ({state with stagedWrites := upsertWrite state.stagedWrites key value}) .none
      else none
  | .executionSucceeded digest =>
      if state.phase == .open && canonicalHash digest then
        transitionStep ({state with phase := .prepared, stagedWrites := [], frozenWrites := some state.stagedWrites, journalDigest := some digest, successfulExecution := true}) .none
      else if state.phase == .prepared && state.successfulExecution &&
          state.journalDigest == some digest then
        transitionStep state .none
      else none
  | .executionFailed =>
      if state.phase == .open then
        transitionStep ({state with phase := .failed, stagedWrites := [], frozenWrites := none, journalDigest := none}) .dropJournal
      else if state.phase == .failed then transitionStep state .none
      else none
  | .cancel =>
      if state.phase == .open || state.phase == .prepared then
        transitionStep ({state with phase := .cancelled, stagedWrites := [], frozenWrites := none, journalDigest := none}) .dropJournal
      else if state.phase == .cancelled then transitionStep state .none
      else none
  | .bind transactionId attemptId =>
      if !canonicalHash transactionId || attemptId != state.context.attemptId ||
          !canonicalHash attemptId then none
      else match state.transactionId with
        | some bound => if bound == transactionId then transitionStep state .none else none
        | none =>
          if state.phase == .prepared then
            transitionStep ({state with transactionId := some transactionId}) .none
          else none
  | .persisted transactionId attemptId =>
      if !state.identityMatches transactionId attemptId then none
      else if state.persisted then transitionStep state .none
      else if state.phase == .prepared && state.successfulExecution then
        transitionStep ({state with persisted := true}) .none
      else none
  | .submitted transactionId attemptId =>
      if !state.identityMatches transactionId attemptId then none
      else if state.submitted then transitionStep state .none
      else if state.phase == .prepared && state.successfulExecution && state.persisted then
        transitionStep ({state with phase := .submitted, submitted := true}) .none
      else none
  | .uncertain transactionId attemptId =>
      if !state.identityMatches transactionId attemptId then none
      else if state.phase == .submitted && state.submitted then
        transitionStep ({state with phase := .uncertain}) .none
      else if state.phase == .uncertain || state.phase == .awaitingCas then
        transitionStep state .none
      else none
  | .accepted transactionId attemptId =>
      if !state.identityMatches transactionId attemptId then none
      else if (state.phase == .submitted || state.phase == .uncertain) &&
          state.casReady then
        transitionStep ({state with phase := .awaitingCas, accepted := true}) .requestCas
      else if state.phase == .awaitingCas && state.accepted && state.casReady then
        transitionStep state .requestCas
      else if state.phase == .committed then transitionStep state .none
      else none
  | .partiallyAccepted transactionId attemptId =>
      if !state.identityMatches transactionId attemptId then none
      else if state.phase == .submitted || state.phase == .uncertain then
        transitionStep ({state with phase := .partiallyAccepted}) .none
      else if state.phase == .partiallyAccepted then transitionStep state .none
      else none
  | .rejected transactionId attemptId =>
      if !state.identityMatches transactionId attemptId then none
      else if state.phase == .submitted || state.phase == .uncertain then
        transitionStep ({state with phase := .rejected, frozenWrites := none, journalDigest := none}) .dropJournal
      else if state.phase == .rejected then transitionStep state .none
      else none
  | .casCommitted transactionId attemptId baseRevision revision =>
      if !state.validCasResponse transactionId attemptId baseRevision revision then none
      else if state.phase == .awaitingCas && state.casReady then
        transitionStep ({state with phase := .committed, frozenWrites := none, journalDigest := none, terminalRevision := some revision}) .dropJournal
      else if state.phase == .committed && state.terminalRevision == some revision then
        transitionStep state .none
      else none
  | .casConflict transactionId attemptId baseRevision revision =>
      if !state.validCasResponse transactionId attemptId baseRevision revision then none
      else if state.phase == .awaitingCas && state.casReady then
        transitionStep ({state with phase := .conflicted, frozenWrites := none, journalDigest := none, terminalRevision := some revision}) .dropJournal
      else if state.phase == .conflicted && state.terminalRevision == some revision then
        transitionStep state .none
      else none

/-- Rust receives a repeated success notification without a new journal.
The digest belongs to the already frozen journal. A different digest cannot
replace the original, even before the host binds a transaction. -/
theorem prepared_retry_iff (state : State) (digest : String) (step : Step)
    (prepared : state.phase = .prepared) :
    apply state (.executionSucceeded digest) = some step ↔
      state.successfulExecution = true ∧ state.journalDigest = some digest ∧
      step = ⟨state, .none⟩ := by
  simp [apply, prepared, transitionStep, and_assoc]
  exact fun _ _ => eq_comm

def run (state : State) : List Event → Option (State × Effect)
  | [] => some (state, .none)
  | event :: events => do
      let step ← apply state event
      match events with
      | [] => some (step.state, step.effect)
      | _ :: _ => run step.state events

def runFrom (context : Context) (events : List Event) : Option (State × Effect) := do
  let state ← initial context
  run state events

/-! A state is reachable only when some finite event sequence succeeds from
`initial`; failed transitions return `none` and do not enter this relation. -/
def Reachable (context : Context) (state : State) : Prop :=
  ∃ events effect, runFrom context events = some (state, effect)

def AuthorizedWrites (context : Context) (writes : List (String × String)) : Prop :=
  ∀ write, write ∈ writes → context.mayStage write.1 = true

private theorem upsertWrite_preserves_authorizedKeys
    (context : Context) (writes : List (String × String)) (key value : String)
    (oldAuthorized : AuthorizedWrites context writes)
    (newAuthorized : context.mayStage key = true) :
    AuthorizedWrites context (upsertWrite writes key value) := by
  intro write member
  simp only [upsertWrite, List.mem_append, List.mem_filter, List.mem_singleton] at member
  rcases member with ⟨⟨oldMember, _⟩⟩ | equal
  · exact oldAuthorized write oldMember
  · cases equal
    exact newAuthorized

def State.authorizedWritesFrom (state : State) (context : Context) : Prop :=
  state.context = context ∧
    AuthorizedWrites context state.stagedWrites ∧
    ∀ writes, state.frozenWrites = some writes → AuthorizedWrites context writes

theorem initial_authorizedWritesFrom (context : Context) (state : State)
    (made : initial context = some state) : state.authorizedWritesFrom context := by
  unfold initial at made
  split at made
  · injection made with stateEq
    subst state
    constructor
    · rfl
    · constructor
      · intro write member
        simp at member
      · intro writes frozen
        simp at frozen
  · contradiction

theorem apply_preserves_authorizedWritesFrom (context : Context) (state : State)
    (event : Event) (step : Step) (invariant : state.authorizedWritesFrom context)
    (made : apply state event = some step) : step.state.authorizedWritesFrom context := by
  cases event with
  | stage key value =>
    simp [apply, transitionStep] at made
    rcases made with ⟨⟨_, stageAllowed⟩, stepEq⟩
    cases stepEq
    rcases invariant with ⟨contextEq, stagedAuthorized, frozenAuthorized⟩
    have stageAllowed' : context.mayStage key = true := by
      simpa [contextEq] using stageAllowed
    refine ⟨contextEq,
      upsertWrite_preserves_authorizedKeys context state.stagedWrites key value
        stagedAuthorized stageAllowed', ?_⟩
    intro writes frozen
    exact frozenAuthorized writes (by simpa using frozen)
  | executionSucceeded digest =>
    dsimp [apply, transitionStep] at made
    split at made
    · cases made
      rcases invariant with ⟨contextEq, stagedAuthorized, _⟩
      refine ⟨contextEq, ?_, ?_⟩
      · intro write member
        simp at member
      · intro writes frozen
        injection frozen with writesEq
        subst writes
        exact stagedAuthorized
    · split at made
      · cases made
        exact invariant
      · cases made
  | _ =>
    dsimp [apply, transitionStep] at made
    repeat' split at made
    all_goals
      cases step <;>
      cases made <;>
      simp_all [State.authorizedWritesFrom, AuthorizedWrites] <;>
      rcases invariant with ⟨contextEq, stagedAuthorized, frozenAuthorized⟩ <;>
      first
      | exact stagedAuthorized
      | exact frozenAuthorized
      | exact ⟨stagedAuthorized, frozenAuthorized⟩

private theorem run_preserves (P : State → Prop)
    (preserved : ∀ state event step, P state → apply state event = some step → P step.state)
    (state : State) (events : List Event) (result : State × Effect)
    (invariant : P state) (ran : run state events = some result) : P result.1 := by
  induction events generalizing state with
  | nil =>
    cases Option.some.inj ran
    exact invariant
  | cons event events ih =>
    cases applied : apply state event with
    | none => simp [run, applied] at ran
    | some step =>
      have next := preserved state event step invariant applied
      cases events with
      | nil =>
        have same : (step.state, step.effect) = result := by simpa [run, applied] using ran
        exact same ▸ next
      | cons _ _ => exact ih step.state next (by simpa [run, applied] using ran)

theorem run_preserves_authorizedWritesFrom (context : Context) (state : State)
    (events : List Event) (result : State × Effect)
    (invariant : state.authorizedWritesFrom context)
    (ran : run state events = some result) : result.1.authorizedWritesFrom context := by
  exact run_preserves (fun s => s.authorizedWritesFrom context)
    (apply_preserves_authorizedWritesFrom context) state events result invariant ran

theorem reachable_authorizedWritesFrom (context : Context) (state : State)
    (history : Reachable context state) : state.authorizedWritesFrom context := by
  rcases history with ⟨events, effect, ran⟩
  cases start : initial context with
  | none => simp [runFrom, start] at ran
  | some initialState =>
    have runEq : run initialState events = some (state, effect) := by
      simpa [runFrom, start] using ran
    exact run_preserves_authorizedWritesFrom context initialState events
      (state, effect) (initial_authorizedWritesFrom context initialState start) runEq

private def State.hasJournal (state : State) : Prop :=
  state.stagedWrites = [] ∧ state.successfulExecution = true ∧
  state.accepted = false ∧ state.terminalRevision = none ∧
  ∃ writes digest, state.frozenWrites = some writes ∧ state.journalDigest = some digest ∧
    canonicalHash digest = true

private def State.recoveryInvariant (state : State) : Prop :=
  (state.phase = .open → state.accepted = false ∧ state.terminalRevision = none) ∧
  (state.phase = .prepared → state.hasJournal) ∧
  (state.phase = .submitted ∨ state.phase = .uncertain ∨ state.phase = .partiallyAccepted →
    state.hasJournal ∧ state.persisted = true ∧ state.submitted = true ∧
    ∃ tx, state.transactionId = some tx ∧ canonicalHash tx = true)

private theorem recovery_step (state : State) (event : Event) (step : Step)
    (inv : state.recoveryInvariant) (made : apply state event = some step) :
    step.state.recoveryInvariant := by
  have pending := fun (p : state.phase = .submitted ∨ state.phase = .uncertain) =>
    inv.2.2 (p.imp_right Or.inl)
  cases event <;> dsimp [apply, transitionStep] at made
  all_goals
    repeat' split at made
    all_goals
      cases made <;> first
      | exact inv
      | simp_all [State.recoveryInvariant, State.hasJournal, State.identityMatches]

/-- A reachable partial outcome retains an authorized journal, even if no
private writes were needed. Host notices are trusted, not authenticated here. -/
theorem reachable_partial_recovery (context : Context) (state : State)
    (history : Reachable context state) (partialPhase : state.phase = .partiallyAccepted) :
    state.context = context ∧ state.stagedWrites = [] ∧ state.successfulExecution = true ∧
    state.persisted = true ∧ state.submitted = true ∧ state.accepted = false ∧
    state.terminalRevision = none ∧
    ∃ tx writes digest, state.transactionId = some tx ∧ canonicalHash tx = true ∧
      state.frozenWrites = some writes ∧ AuthorizedWrites context writes ∧
      state.journalDigest = some digest ∧ canonicalHash digest = true := by
  obtain ⟨same, _, granted⟩ := reachable_authorizedWritesFrom context state history
  obtain ⟨events, effect, ran⟩ := history
  cases init : initial context with
  | none => simp [runFrom, init] at ran
  | some start =>
    have ok : start.recoveryInvariant := by
      unfold initial at init
      split at init
      · cases init
        simp [State.recoveryInvariant]
      · contradiction
    have current := run_preserves State.recoveryInvariant recovery_step start events
      (state, effect) ok (by simpa [runFrom, init] using ran)
    obtain ⟨journal, persisted, submitted, tx, bound, canonical⟩ :=
      current.2.2 (Or.inr (Or.inr partialPhase))
    obtain ⟨empty, success, unaccepted, noRevision, writes, digest, frozen, recorded, valid⟩ := journal
    exact ⟨same, empty, success, persisted, submitted, unaccepted, noRevision, tx, writes,
      digest, bound, canonical, frozen, granted writes frozen, recorded, valid⟩

def State.evidence (state : State) : Evidence := {
  phaseAwaitingCas := state.phase == .awaitingCas
  successfulExecution := state.successfulExecution
  persisted := state.persisted
  submitted := state.submitted
  accepted := state.accepted
  commitCapabilityGranted := state.context.commitCapabilityGranted
}

def authorizesCasFlag (evidence : Evidence) : Bool :=
  evidence.phaseAwaitingCas && evidence.successfulExecution && evidence.persisted &&
    evidence.submitted && evidence.accepted && evidence.commitCapabilityGranted

theorem authorizesCas_of_flag (evidence : Evidence)
    (flags : authorizesCasFlag evidence = true) : evidence.authorizesCas := by
  simp only [authorizesCasFlag, Bool.and_eq_true] at flags
  rcases flags with ⟨⟨⟨⟨⟨phase, execution⟩, persisted⟩, submitted⟩, accepted⟩, capability⟩
  exact ⟨phase, execution, persisted, submitted, accepted, capability⟩

def State.journal (state : State) : Option Journal := do
  let transactionId ← state.transactionId
  let journalDigest ← state.journalDigest
  let writes ← state.frozenWrites
  pure {
    attemptId := state.context.attemptId
    transactionId
    namespaceName := state.context.namespaceName
    baseRevision := state.context.baseRevision
    contractAddress := state.context.contractAddress
    entrypoint := state.context.entrypoint
    journalDigest
    writes
  }

structure IssuedCas where
  runtimeState : State
  hostState : HostState
  pending : PendingCas
  journal : Journal
  deriving DecidableEq, Repr

def State.issuedCas (state : State) (requestId : Nat) : Option IssuedCas :=
  if state.phase != .awaitingCas || !state.casReady || !state.accepted then none
  else match state.transactionId, state.journalDigest, state.frozenWrites with
    | some transactionId, some journalDigest, some writes =>
      let journal : Journal := {
        attemptId := state.context.attemptId
        transactionId
        namespaceName := state.context.namespaceName
        baseRevision := state.context.baseRevision
        contractAddress := state.context.contractAddress
        entrypoint := state.context.entrypoint
        journalDigest
        writes
      }
      let pending : PendingCas := {
        protocolVersion := 1
        requestId
        operation := casOperation
        capability := state.context.commitCapability
        schema := casSchema
        attemptId := state.context.attemptId
        transactionId
        journalDigest
        baseRevision := state.context.baseRevision
      }
      let hostState : HostState := {
        evidence := state.evidence
        pending := some pending
        journalRetained := true
        completed := none
        consumedReplies := 0
      }
      some ⟨state, hostState, pending, journal⟩
    | _, _, _ => none

/-- A matching partial receipt changes only the phase. In particular, the
frozen writes and their digest stay available for recovery. -/
theorem partial_acceptance_keeps_journal (state : State) (transactionId : String)
    (pending : state.phase = .submitted ∨ state.phase = .uncertain)
    (bound : state.transactionId = some transactionId)
    (transaction : canonicalHash transactionId = true)
    (attempt : canonicalHash state.context.attemptId = true) :
    apply state (.partiallyAccepted transactionId state.context.attemptId) =
      some ⟨{state with phase := .partiallyAccepted}, .none⟩ := by
  rcases pending with phase | phase <;>
    simp [apply, State.identityMatches, transaction, bound, attempt, phase, transitionStep]

/-- Every successful notice after partial acceptance is a no-op, including
retries. Invalid notices return no step. -/
theorem partiallyAccepted_apply_is_final (state : State) (event : Event) (step : Step)
    (phase : state.phase = .partiallyAccepted) (made : apply state event = some step) :
    step = ⟨state, .none⟩ := by
  cases event <;> simp [apply, transitionStep, phase] at made
  all_goals
    repeat' split at made
    all_goals simp_all

/-- No sequence of successful follow-up events changes the retained state
or permits a compare-and-swap request. -/
theorem partiallyAccepted_run_is_final (state : State) (events : List Event)
    (result : State × Effect) (phase : state.phase = .partiallyAccepted)
    (ran : run state events = some result) :
    result = (state, .none) ∧ ∀ requestId, result.1.issuedCas requestId = none := by
  have unchanged : result = (state, .none) := by
    induction events with
    | nil => exact (Option.some.inj ran).symm
    | cons event events ih =>
      cases applied : apply state event with
      | none => simp [run, applied] at ran
      | some step =>
        rw [partiallyAccepted_apply_is_final state event step phase applied] at applied
        cases events with
        | nil => simpa [run, applied] using ran.symm
        | cons next rest => exact ih (by simpa [run, applied] using ran)
  exact ⟨unchanged, by simp [unchanged, State.issuedCas, phase]⟩

def journalCorrelation (pending : PendingCas) (journal : Journal) : Prop :=
  pending.attemptId = journal.attemptId ∧
  pending.transactionId = journal.transactionId ∧
  pending.journalDigest = journal.journalDigest ∧
  pending.baseRevision = journal.baseRevision

private theorem issuedCas_guard_constructs_authorized_evidence
    (state : State) (requestId : Nat) (issued : IssuedCas)
    (made : state.issuedCas requestId = some issued) :
    issued.hostState.evidence.authorizesCas := by
  cases issued with
  | mk runtimeState hostState pending journal =>
    unfold State.issuedCas at made
    split at made
    · simp at made
    · split at made
      · rcases made with ⟨rfl, rfl, rfl, rfl⟩
        simp_all [State.evidence, State.casReady, Context.commitCapabilityGranted,
          Evidence.authorizesCas]
      · simp at made

private theorem issuedCas_guard_binds_the_frozen_journal
    (state : State) (requestId : Nat) (issued : IssuedCas)
    (made : state.issuedCas requestId = some issued) :
    journalCorrelation issued.pending issued.journal := by
  cases issued with
  | mk runtimeState hostState pending journal =>
    unfold State.issuedCas at made
    split at made
    · simp at made
    · split at made
      · rcases made with ⟨rfl, rfl, rfl, rfl⟩
        simp [journalCorrelation]
      · simp at made

private theorem issuedCas_uses_frozenJournal
    (state : State) (requestId : Nat) (issued : IssuedCas)
    (made : state.issuedCas requestId = some issued) :
    state.frozenWrites = some issued.journal.writes ∧
    state.journalDigest = some issued.journal.journalDigest := by
  cases issued with
  | mk runtimeState hostState pending journal =>
    unfold State.issuedCas at made
    split at made
    · simp at made
    · split at made
      · rcases made with ⟨rfl, rfl, rfl, rfl⟩
        simp_all
      · simp at made

private def FrozenOrCleared (writes : List (String × String)) (digest : String)
    (state : State) : Prop :=
  state.phase ≠ .open ∧
    ((state.frozenWrites = some writes ∧ state.journalDigest = some digest) ∨
     (state.frozenWrites = none ∧ state.journalDigest = none))

private theorem frozen_step (writes : List (String × String)) (digest : String)
    (state : State) (event : Event) (step : Step) (inv : FrozenOrCleared writes digest state)
    (made : apply state event = some step) : FrozenOrCleared writes digest step.state := by
  cases event <;> dsimp [apply, transitionStep] at made
  all_goals
    repeat' split at made
    all_goals
      cases made <;> first
      | exact inv
      | simp_all [FrozenOrCleared]

/-- After preparation, the host may discard the journal. Every later CAS
request must carry the original ordered writes and the original digest. -/
theorem issued_after_freeze (initial : State) (writes : List (String × String))
    (digest : String) (events : List Event) (final : State) (effect : Effect)
    (requestId : Nat) (issued : IssuedCas) (prepared : initial.phase = .prepared)
    (frozen : initial.frozenWrites = some writes) (hashed : initial.journalDigest = some digest)
    (ran : run initial events = some (final, effect))
    (sent : final.issuedCas requestId = some issued) :
    issued.journal.writes = writes ∧ issued.journal.journalDigest = digest := by
  have start : FrozenOrCleared writes digest initial :=
    ⟨by simp [prepared], Or.inl ⟨frozen, hashed⟩⟩
  have kept : FrozenOrCleared writes digest final :=
    run_preserves _ (frozen_step writes digest) initial events (final, effect) start ran
  obtain ⟨entries, hash⟩ := issuedCas_uses_frozenJournal final requestId issued sent
  simpa [entries, hash] using kept.2

private theorem issuedCas_runtimeState_matches_source
    (state : State) (requestId : Nat) (issued : IssuedCas)
    (made : state.issuedCas requestId = some issued) :
    issued.runtimeState = state := by
  cases issued with
  | mk runtimeState hostState pending journal =>
    unfold State.issuedCas at made
    split at made
    · simp at made
    · split at made
      · rcases made with ⟨rfl, rfl, rfl, rfl⟩
        rfl
      · simp at made

theorem reachable_issuedCas_has_authorized_evidence
    (context : Context) (state : State) (requestId : Nat) (issued : IssuedCas)
    (history : Reachable context state)
    (made : state.issuedCas requestId = some issued) :
    Reachable context state ∧ issued.hostState.evidence.authorizesCas :=
  ⟨history, issuedCas_guard_constructs_authorized_evidence state requestId issued made⟩

theorem reachable_issuedCas_matches_journal
    (context : Context) (state : State) (requestId : Nat) (issued : IssuedCas)
    (history : Reachable context state)
    (made : state.issuedCas requestId = some issued) :
    Reachable context state ∧ journalCorrelation issued.pending issued.journal :=
  ⟨history, issuedCas_guard_binds_the_frozen_journal state requestId issued made⟩

theorem reachable_issuedCas_journal_entries_authorized
    (context : Context) (state : State) (requestId : Nat) (issued : IssuedCas)
    (history : Reachable context state)
    (made : state.issuedCas requestId = some issued) :
    AuthorizedWrites context issued.journal.writes := by
  rcases reachable_authorizedWritesFrom context state history with
    ⟨contextEq, stagedAuthorized, frozenAuthorized⟩
  have frozenEq := (issuedCas_uses_frozenJournal state requestId issued made).1
  exact frozenAuthorized issued.journal.writes frozenEq

structure CasCompletion where
  runtimeState : State
  correlatedFinish : HostCasCorrelation.Step
  deriving Repr

/-! Apply a lifecycle finality event only after `finishCas` validates and
consumes the full ABI reply, including request metadata and frozen digest. -/
def finishIssuedCas (state : State) (requestId : Nat) (issued : IssuedCas)
    (_issuedFromState : state.issuedCas requestId = some issued) (reply : CasReply) :
    Option CasCompletion :=
  let hostStep := finishCas issued.hostState reply
  match hostStep.effect, replyOutcome reply with
  | .dropJournal, some outcome =>
    match apply state (match outcome with
      | .committed => Event.casCommitted reply.transactionId reply.attemptId
          reply.baseRevision reply.revision
      | .conflict => Event.casConflict reply.transactionId reply.attemptId
          reply.baseRevision reply.revision) with
    | none => none
    | some runtimeStep => some ⟨runtimeStep.state, hostStep⟩
  | _, _ => none

def CasCompletion.hostState (completion : CasCompletion) : HostState :=
  completion.correlatedFinish.state

theorem finishIssuedCas_is_correlated_finish
    (state : State) (requestId : Nat) (issued : IssuedCas)
    (issuedFromState : state.issuedCas requestId = some issued)
    (reply : CasReply) (completion : CasCompletion)
    (finished : finishIssuedCas state requestId issued issuedFromState reply = some completion) :
    issued.runtimeState = state ∧
      completion.correlatedFinish = finishCas issued.hostState reply ∧
      completion.correlatedFinish.effect = .dropJournal := by
  cases finishResult : finishCas issued.hostState reply with
  | mk hostState result effect =>
    cases effect with
    | none => simp [finishIssuedCas, finishResult] at finished
    | dropJournal =>
      cases outcomeFound : replyOutcome reply with
      | none => simp [finishIssuedCas, finishResult, outcomeFound] at finished
      | some outcome =>
        cases outcome with
        | committed =>
          cases runtimeApplied : apply state
              (.casCommitted reply.transactionId reply.attemptId
                reply.baseRevision reply.revision) with
          | none => simp [finishIssuedCas, finishResult, outcomeFound,
              runtimeApplied] at finished
          | some runtimeStep =>
            have wrappedEq : some completion =
                some ⟨runtimeStep.state, ⟨hostState, result, .dropJournal⟩⟩ := by
              simpa [finishIssuedCas, finishResult, outcomeFound, runtimeApplied,
                Event.casCommitted] using finished.symm
            have completionEq : completion = ⟨runtimeStep.state, ⟨hostState, result, .dropJournal⟩⟩ :=
              Option.some.inj wrappedEq
            subst completion
            exact ⟨issuedCas_runtimeState_matches_source state requestId issued issuedFromState,
              rfl, rfl⟩
        | conflict =>
          cases runtimeApplied : apply state
              (.casConflict reply.transactionId reply.attemptId
                reply.baseRevision reply.revision) with
          | none => simp [finishIssuedCas, finishResult, outcomeFound,
              runtimeApplied] at finished
          | some runtimeStep =>
            have wrappedEq : some completion =
                some ⟨runtimeStep.state, ⟨hostState, result, .dropJournal⟩⟩ := by
              simpa [finishIssuedCas, finishResult, outcomeFound, runtimeApplied,
                Event.casConflict] using finished.symm
            have completionEq : completion = ⟨runtimeStep.state, ⟨hostState, result, .dropJournal⟩⟩ :=
              Option.some.inj wrappedEq
            subst completion
            exact ⟨issuedCas_runtimeState_matches_source state requestId issued issuedFromState,
              rfl, rfl⟩


/-! The successful trace below starts from a validated context and derives all
six `Evidence.authorizesCas` fields by applying events. The host supplies the
truth of persistence, submission, and acceptance notices. -/

def fixtureAttempt : String := String.ofList (List.replicate 64 'a')
def fixtureTransaction : String := String.ofList (List.replicate 64 'b')
def fixtureDigest : String := String.ofList (List.replicate 64 'c')

def fixtureContext : Context := {
  namespaceName := "wallet_A"
  attemptId := fixtureAttempt
  baseRevision := "r0"
  contractAddress := "contract"
  entrypoint := "mint"
  stageCapability := "stage"
  commitCapability := "store"
  capabilities := [
    { id := "stage", namespaceName := "wallet_A", keyPrefix := "claims/",
      operations := [stageOperation] },
    { id := "store", namespaceName := "wallet_A", keyPrefix := "claims/",
      operations := [casOperation] }
  ]
}

theorem fixture_context_is_valid : fixtureContext.valid = true := by decide
theorem fixture_commit_is_granted : fixtureContext.commitCapabilityGranted = true := by decide
theorem fixture_stage_key_is_authorized : fixtureContext.mayStage "claims/used" = true := by decide
theorem fixture_neighbor_key_is_denied : fixtureContext.mayStage "claims_evil/used" = false := by decide
theorem fixture_context_attempt_id : fixtureContext.attemptId = fixtureAttempt := rfl
theorem fixture_context_commit_id : fixtureContext.commitCapability = "store" := rfl
theorem fixture_context_base_revision : fixtureContext.baseRevision = "r0" := rfl
theorem fixture_attempt_is_canonical : canonicalHash fixtureAttempt = true := by decide
theorem fixture_transaction_is_canonical : canonicalHash fixtureTransaction = true := by decide
theorem fixture_digest_is_canonical : canonicalHash fixtureDigest = true := by decide
theorem fixture_other_attempt_is_canonical :
    canonicalHash "dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd" = true := by decide
theorem fixture_other_attempt_differs :
    fixtureAttempt ≠ "dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd" := by decide
theorem fixture_revisions_are_valid :
    validRevision "r0" = true ∧ validRevision "r1" = true := by decide
theorem fixture_base_revision_valid : validRevision "r0" = true := by decide
theorem fixture_next_revision_valid : validRevision "r1" = true := by decide
theorem fixture_digest_differs_from_crossed :
    fixtureDigest ≠ "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" := by decide
theorem fixture_crossed_digest_differs :
    "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" ≠ fixtureDigest := by decide

def acceptedAfterUncertainty : List Event := [
  .stage "claims/used" "8675309",
  .executionSucceeded fixtureDigest,
  .bind fixtureTransaction fixtureAttempt,
  .persisted fixtureTransaction fixtureAttempt,
  .submitted fixtureTransaction fixtureAttempt,
  .uncertain fixtureTransaction fixtureAttempt,
  .accepted fixtureTransaction fixtureAttempt
]

def acceptedTrace := runFrom fixtureContext acceptedAfterUncertainty

theorem accepted_trace_success_is_reachable
    (state : State) (issued : acceptedTrace = some (state, .requestCas)) :
    Reachable fixtureContext state := by
  exact ⟨acceptedAfterUncertainty, .requestCas, by
    simpa [acceptedTrace] using issued⟩

theorem accepted_trace_issues_authorized_cas :
    acceptedTrace.map (fun result =>
      result.2 == .requestCas && result.1.phase == .awaitingCas &&
      authorizesCasFlag result.1.evidence) = some true := by
  simp [acceptedTrace, acceptedAfterUncertainty, runFrom, run, initial,
    fixture_context_attempt_id,
    fixture_context_is_valid, fixture_commit_is_granted, fixture_stage_key_is_authorized,
    fixture_attempt_is_canonical, fixture_transaction_is_canonical,
    fixture_digest_is_canonical, apply, transitionStep,
    State.identityMatches, State.casReady, State.evidence, authorizesCasFlag]

theorem accepted_trace_runs_successfully : acceptedTrace.isSome = true := by
  cases runResult : acceptedTrace with
  | none =>
    have flags := accepted_trace_issues_authorized_cas
    simp [runResult] at flags
  | some result => simp

def acceptedState : Option State := acceptedTrace.map Prod.fst

theorem accepted_state_is_reachable
    (state : State) (found : acceptedState = some state) :
    Reachable fixtureContext state := by
  cases runResult : acceptedTrace with
  | none => simp [acceptedState, runResult] at found
  | some result =>
    cases result with
    | mk actual effect =>
      simp [acceptedState, runResult] at found
      subst state
      exact ⟨acceptedAfterUncertainty, effect, by
        simpa [acceptedTrace] using runResult⟩

theorem accepted_trace_exports_correlated_request :
    (acceptedState.bind (fun state => state.issuedCas 7)).map (fun issued =>
      issued.pending.protocolVersion == 1 &&
      issued.pending.operation == casOperation &&
      issued.pending.schema == casSchema &&
      issued.pending.requestId == 7 &&
      issued.pending.capability == fixtureContext.commitCapability &&
      issued.pending.attemptId == issued.journal.attemptId &&
      issued.pending.transactionId == issued.journal.transactionId &&
      issued.pending.journalDigest == issued.journal.journalDigest &&
      issued.pending.baseRevision == issued.journal.baseRevision &&
      issued.hostState.journalRetained) = some true := by
  simp [acceptedState, acceptedTrace, acceptedAfterUncertainty, runFrom, run, initial,
    fixture_context_attempt_id, fixture_context_commit_id,
    fixture_context_is_valid, fixture_commit_is_granted, fixture_stage_key_is_authorized,
    fixture_attempt_is_canonical, fixture_transaction_is_canonical,
    fixture_digest_is_canonical, apply, transitionStep,
    State.identityMatches, State.casReady, State.evidence, State.issuedCas]

def acceptedIssuedCas : Option IssuedCas :=
  acceptedState.bind (fun state => state.issuedCas 7)

theorem accepted_bundle_meets_reachable_cas_preconditions
    (issued : IssuedCas) (made : acceptedIssuedCas = some issued) :
    issued.hostState.evidence.authorizesCas ∧
      journalCorrelation issued.pending issued.journal ∧
      AuthorizedWrites fixtureContext issued.journal.writes := by
  cases runResult : acceptedTrace with
  | none => simp [acceptedIssuedCas, acceptedState, runResult] at made
  | some result =>
    cases result with
    | mk state effect =>
      have found : acceptedState = some state := by simp [acceptedState, runResult]
      have reachable := accepted_state_is_reachable state found
      have issuedHere : state.issuedCas 7 = some issued := by
        change acceptedState.bind (fun state => state.issuedCas 7) = some issued at made
        rw [found] at made
        exact made
      exact ⟨(reachable_issuedCas_has_authorized_evidence fixtureContext state 7 issued
          reachable issuedHere).2,
        (reachable_issuedCas_matches_journal fixtureContext state 7 issued
          reachable issuedHere).2,
        reachable_issuedCas_journal_entries_authorized fixtureContext state 7 issued
          reachable issuedHere⟩

def committedCasCompletion : Option CasCompletion := do
  let state ← acceptedState
  match issuedFromState : state.issuedCas 7 with
  | none => none
  | some issued =>
    finishIssuedCas state 7 issued issuedFromState
      (makeReply issued.pending issued.journal "committed" "r1")

theorem correlated_finishCas_reply_drives_terminal_finality :
    committedCasCompletion.map (fun completion =>
      completion.runtimeState.phase == .committed &&
      completion.runtimeState.frozenWrites.isNone &&
      completion.runtimeState.journalDigest.isNone &&
      completion.runtimeState.terminalRevision == some "r1" &&
      completion.hostState.completed == some ("committed", "r1") &&
      completion.hostState.pending.isNone &&
      !completion.hostState.journalRetained &&
      completion.hostState.consumedReplies == 1 &&
      completion.correlatedFinish.effect == .dropJournal) = some true := by
  simp [committedCasCompletion, acceptedState, acceptedTrace,
    CasCompletion.hostState,
    acceptedAfterUncertainty, runFrom, run, initial, fixture_context_is_valid,
    fixture_context_attempt_id, fixture_context_commit_id, fixture_commit_is_granted,
    fixture_stage_key_is_authorized, fixture_attempt_is_canonical,
    fixture_transaction_is_canonical, fixture_digest_is_canonical,
    fixture_context_base_revision, fixture_base_revision_valid, fixture_next_revision_valid,
    apply, transitionStep, State.identityMatches,
    State.casReady, State.evidence, State.issuedCas, finishIssuedCas, finishCas,
    complete, validReply, replyCorrelates, replyOutcome, makeReply, Outcome.abiValue,
    State.validCasResponse]

def crossedDigestCompletion : Option CasCompletion := do
  let state ← acceptedState
  match issuedFromState : state.issuedCas 7 with
  | none => none
  | some issued =>
    let reply := {makeReply issued.pending issued.journal "committed" "r1" with
      journalDigest := "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee"}
    finishIssuedCas state 7 issued issuedFromState reply

theorem crossed_digest_reply_cannot_finalize_lifecycle : crossedDigestCompletion = none := by
  simp [crossedDigestCompletion, acceptedState, acceptedTrace,
    acceptedAfterUncertainty, runFrom, run, initial, fixture_context_is_valid,
    fixture_context_attempt_id, fixture_context_commit_id, fixture_commit_is_granted,
    fixture_stage_key_is_authorized, fixture_attempt_is_canonical,
    fixture_transaction_is_canonical, fixture_digest_is_canonical,
    fixture_context_base_revision, fixture_base_revision_valid, fixture_next_revision_valid,
    fixture_crossed_digest_differs,
    apply, transitionStep, State.identityMatches,
    State.casReady, State.evidence, State.issuedCas, finishIssuedCas, finishCas,
    complete, validReply, replyCorrelates, replyOutcome, makeReply, Outcome.abiValue]

theorem partial_retry_retains_write :
    ∃ state, Reachable fixtureContext state ∧ state.phase = .partiallyAccepted ∧
      state.frozenWrites = some [("claims/used", "8675309")] ∧
      state.journalDigest = some fixtureDigest ∧
      apply state (.accepted fixtureTransaction fixtureAttempt) = none := by
  let events : List Event := [
    .stage "claims/used" "8675309", .executionSucceeded fixtureDigest,
    .bind fixtureTransaction fixtureAttempt, .persisted fixtureTransaction fixtureAttempt,
    .submitted fixtureTransaction fixtureAttempt, .uncertain fixtureTransaction fixtureAttempt,
    .partiallyAccepted fixtureTransaction fixtureAttempt,
    .partiallyAccepted fixtureTransaction fixtureAttempt]
  suffices ∃ state, runFrom fixtureContext events = some (state, .none) ∧
      state.phase = .partiallyAccepted ∧ state.frozenWrites = some [("claims/used", "8675309")] ∧
      state.journalDigest = some fixtureDigest ∧
      apply state (.accepted fixtureTransaction fixtureAttempt) = none by
    obtain ⟨state, ran, rest⟩ := this
    exact ⟨state, ⟨events, .none, ran⟩, rest⟩
  simp [events, runFrom, run, initial, fixture_context_is_valid,
    fixture_context_attempt_id, fixture_attempt_is_canonical, fixture_transaction_is_canonical,
    fixture_digest_is_canonical, fixture_stage_key_is_authorized, apply, transitionStep,
    State.identityMatches, upsertWrite]

def rejectedTrace := runFrom fixtureContext [
  .stage "claims/used" "8675309",
  .executionSucceeded fixtureDigest,
  .bind fixtureTransaction fixtureAttempt,
  .persisted fixtureTransaction fixtureAttempt,
  .submitted fixtureTransaction fixtureAttempt,
  .uncertain fixtureTransaction fixtureAttempt,
  .rejected fixtureTransaction fixtureAttempt
]

theorem rejected_trace_runs_successfully : rejectedTrace.isSome = true := by
  simp [rejectedTrace, runFrom, run, initial, fixture_context_is_valid,
    fixture_context_attempt_id, fixture_attempt_is_canonical, fixture_transaction_is_canonical,
    fixture_digest_is_canonical, fixture_stage_key_is_authorized,
    apply, transitionStep, State.identityMatches]

theorem rejected_trace_drops_journal_and_never_issues_cas :
    rejectedTrace.map (fun result =>
      result.1.phase == .rejected && result.1.frozenWrites.isNone &&
      result.1.journalDigest.isNone && result.2 == .dropJournal &&
      !authorizesCasFlag result.1.evidence &&
      (apply result.1 (.accepted fixtureTransaction fixtureAttempt)).isNone &&
      (result.1.issuedCas 7).isNone) = some true := by
  simp [rejectedTrace, runFrom, run, initial, fixture_context_is_valid,
    fixture_context_attempt_id, fixture_attempt_is_canonical, fixture_transaction_is_canonical,
    fixture_digest_is_canonical, fixture_stage_key_is_authorized,
    fixture_commit_is_granted, apply, transitionStep, State.identityMatches,
    State.casReady, State.evidence, authorizesCasFlag, State.issuedCas]

def cancelledTrace := runFrom fixtureContext [
  .stage "claims/used" "8675309",
  .executionSucceeded fixtureDigest,
  .bind fixtureTransaction fixtureAttempt,
  .cancel
]

theorem cancelled_trace_runs_successfully : cancelledTrace.isSome = true := by
  simp [cancelledTrace, runFrom, run, initial, fixture_context_is_valid,
    fixture_context_attempt_id, fixture_attempt_is_canonical, fixture_transaction_is_canonical,
    fixture_digest_is_canonical, fixture_stage_key_is_authorized, apply, transitionStep]

theorem cancelled_trace_drops_journal_and_cannot_submit :
    cancelledTrace.map (fun result =>
      result.1.phase == .cancelled && result.1.frozenWrites.isNone &&
      result.1.journalDigest.isNone && result.2 == .dropJournal &&
      !authorizesCasFlag result.1.evidence &&
      (apply result.1 (.submitted fixtureTransaction fixtureAttempt)).isNone &&
      (apply result.1 (.accepted fixtureTransaction fixtureAttempt)).isNone &&
      (result.1.issuedCas 7).isNone) = some true := by
  simp [cancelledTrace, runFrom, run, initial, fixture_context_is_valid,
    fixture_context_attempt_id, fixture_attempt_is_canonical, fixture_transaction_is_canonical,
    fixture_digest_is_canonical, fixture_stage_key_is_authorized,
    fixture_commit_is_granted, apply, transitionStep, State.identityMatches,
    State.casReady, State.evidence, authorizesCasFlag, State.issuedCas]

def crossedCallbackTrace := runFrom fixtureContext [
  .stage "claims/used" "8675309",
  .executionSucceeded fixtureDigest,
  .bind fixtureTransaction fixtureAttempt,
  .persisted fixtureTransaction fixtureAttempt,
  .submitted fixtureTransaction fixtureAttempt,
  .accepted fixtureTransaction (String.ofList (List.replicate 64 'd'))
]

theorem crossed_attempt_callback_is_rejected : crossedCallbackTrace = none := by
  simp [crossedCallbackTrace, runFrom, run, initial, fixture_context_is_valid,
    fixture_context_attempt_id, fixture_stage_key_is_authorized,
    fixture_attempt_is_canonical, fixture_transaction_is_canonical,
    fixture_digest_is_canonical, fixture_other_attempt_is_canonical,
    fixture_other_attempt_differs, apply, transitionStep,
    State.identityMatches, State.casReady]

/-- Execution failure retains the validated context and no journal data. -/
def failedState (context : Context) : State :=
  ⟨context, .failed, [], none, none, none, false, false, false, false, none⟩

/-- A successful freeze has a path to issuance given the corresponding
host notices. Authenticating the notices is a separate obligation. -/
theorem prepared_can_issue (context : Context) (writes : List (String × String))
    (digest tx : String) (requestId : Nat) (valid : context.valid = true)
    (canonical : canonicalHash tx = true) :
    let state := {failedState context with
      phase := .prepared
      frozenWrites := some writes
      journalDigest := some digest
      successfulExecution := true}
    ∃ final issued, run state [.bind tx context.attemptId, .persisted tx context.attemptId,
      .submitted tx context.attemptId, .accepted tx context.attemptId] =
        some (final, Effect.requestCas) ∧ final.issuedCas requestId = some issued := by
  simp [Context.valid] at valid
  simp [failedState, run, apply, transitionStep, State.identityMatches, State.casReady,
    canonical, valid.1.1.1, valid.2, State.issuedCas]

private def cleanBeforeBinding (context : Context) (state : State) : Prop :=
  (state.phase = .open →
    state.context = context ∧ state.frozenWrites = none ∧ state.transactionId = none ∧
    state.journalDigest = none ∧ state.successfulExecution = false ∧ state.persisted = false ∧
    state.submitted = false ∧ state.accepted = false ∧ state.terminalRevision = none) ∧
  (state.phase = .failed → state = failedState context)

private theorem clean_step (context : Context) (state : State) (event : Event) (step : Step)
    (inv : cleanBeforeBinding context state) (made : apply state event = some step) :
    cleanBeforeBinding context step.state := by
  cases event <;> dsimp [apply, transitionStep] at made
  all_goals
    repeat' split at made
    all_goals
      cases made <;> first
      | exact inv
      | simp_all [cleanBeforeBinding, failedState]

theorem reachable_failed_state (context : Context) (state : State)
    (history : Reachable context state) (failed : state.phase = .failed) :
    state = failedState context := by
  obtain ⟨events, effect, ran⟩ := history
  cases init : initial context with
  | none => simp [runFrom, init] at ran
  | some start =>
    have ok : cleanBeforeBinding context start := by
      unfold initial at init
      split at init
      · cases init
        simp [cleanBeforeBinding, failedState]
      · contradiction
    exact (run_preserves _ (clean_step context) start events (state, effect) ok
      (by simpa [runFrom, init] using ran)).2 failed

private theorem failed_step (context : Context) (event : Event) :
    apply (failedState context) event =
      if event = .executionFailed then some ⟨failedState context, .none⟩ else none := by
  cases event <;> simp [apply, failedState, State.identityMatches,
    State.validCasResponse, transitionStep]

/-- Retrying failure is idempotent. Every other event is refused, including
a fresh write, a late bind, a receipt or a host commit response. -/
theorem failed_suffix (context : Context) (events : List Event) :
    run (failedState context) events =
      if ∀ event ∈ events, event = .executionFailed then some (failedState context, .none)
      else none := by
  induction events with
  | nil => simp [run]
  | cons event events ih =>
    cases events <;> by_cases h : event = .executionFailed <;> simp [run, failed_step, h] at *
    exact ih

theorem failed_two_run (context : Context) (left right : State) (events : List Event)
    (leftHistory : Reachable context left) (rightHistory : Reachable context right)
    (failedLeft : left.phase = .failed) (failedRight : right.phase = .failed) :
    left = right ∧ run left events = run right events ∧
      ∀ requestId, left.issuedCas requestId = none := by
  rw [reachable_failed_state context left leftHistory failedLeft,
      reachable_failed_state context right rightHistory failedRight]
  simp [State.issuedCas, failedState]

private theorem stage_then_fail (context : Context) (staged writes : List (String × String))
    (authorized : AuthorizedWrites context writes) :
    run {failedState context with phase := .open, stagedWrites := staged}
      (writes.map (fun w => Event.stage w.1 w.2) ++ [.executionFailed]) =
      some (failedState context, .dropJournal) := by
  induction writes generalizing staged with
  | nil => rfl
  | cons write rest ih =>
    have allowed := authorized write List.mem_cons_self
    have tail := ih (upsertWrite staged write.1 write.2)
      (fun entry member => authorized entry (List.mem_cons_of_mem _ member))
    cases rest with
    | nil => simp [run, apply, failedState, transitionStep, allowed]
    | cons _ _ => simpa [run, apply, failedState, transitionStep, allowed] using tail

/-- Any authorized write list, including repeated keys, reaches the same
failed state and requests a journal drop exactly on the failure step. -/
theorem failure_drops_writes (context : Context) (writes : List (String × String))
    (valid : context.valid = true) (authorized : AuthorizedWrites context writes) :
    runFrom context (writes.map (fun w => Event.stage w.1 w.2) ++ [.executionFailed]) =
      some (failedState context, .dropJournal) := by
  simpa [runFrom, initial, valid, failedState] using stage_then_fail context [] writes authorized


def unsuccessfulTrace := runFrom fixtureContext [
  .stage "claims/used" "8675309",
  .executionFailed,
  .bind fixtureTransaction fixtureAttempt
]

theorem unsuccessful_execution_cannot_bind_or_issue_cas : unsuccessfulTrace = none := by
  simp [unsuccessfulTrace, runFrom, run, initial, fixture_context_is_valid,
    fixture_context_attempt_id, fixture_stage_key_is_authorized,
    fixture_attempt_is_canonical, fixture_transaction_is_canonical,
    apply, transitionStep]

def outOfScopeTrace := runFrom fixtureContext [
  .stage "claims_evil/used" "8675309"
]

theorem out_of_scope_write_is_rejected : outOfScopeTrace = none := by
  simp [outOfScopeTrace, runFrom, run, initial, fixture_context_is_valid,
    fixture_neighbor_key_is_denied, apply, transitionStep]

#print axioms reachable_failed_state
#print axioms failed_suffix
#print axioms failed_two_run
#print axioms failure_drops_writes
#print axioms partial_retry_retains_write
#print axioms reachable_partial_recovery
#print axioms partial_acceptance_keeps_journal
#print axioms partiallyAccepted_apply_is_final
#print axioms partiallyAccepted_run_is_final
#print axioms issued_after_freeze
#print axioms reachable_issuedCas_has_authorized_evidence
#print axioms reachable_issuedCas_matches_journal
#print axioms reachable_authorizedWritesFrom
#print axioms reachable_issuedCas_journal_entries_authorized
#print axioms accepted_trace_issues_authorized_cas
#print axioms accepted_state_is_reachable
#print axioms accepted_bundle_meets_reachable_cas_preconditions
#print axioms issuedCas_runtimeState_matches_source
#print axioms finishIssuedCas_is_correlated_finish
#print axioms correlated_finishCas_reply_drives_terminal_finality
#print axioms crossed_digest_reply_cannot_finalize_lifecycle
#print axioms rejected_trace_runs_successfully
#print axioms rejected_trace_drops_journal_and_never_issues_cas
#print axioms cancelled_trace_runs_successfully
#print axioms cancelled_trace_drops_journal_and_cannot_submit

end Noctium.Witness.JournalLifecycle
