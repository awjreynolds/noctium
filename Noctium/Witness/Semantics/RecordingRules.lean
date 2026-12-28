import Noctium.Witness.Semantics.HostBoundary

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal

/-- A source evaluator step leaves every previously recorded invocation in
order and appends a finite suffix. The path stays fixed within one call. -/
def RecordStep (before after : MachineState) : Prop :=
  after.mode = .record ∧ after.cursor = after.tape.length ∧
    after.path = before.path ∧ ∃ suffix, after.tape = before.tape ++ suffix ∧
      ∃ rejected, after.boundaryRejections = before.boundaryRejections ++ rejected

/-- A computation preserves the recorder prefix invariant for every valid
recording state, including when the computation returns an error. -/
def RecordSafe {α : Type} (computation : MachineM α) : Prop :=
  ∀ state, state.mode = .record → state.cursor = state.tape.length →
    RecordStep state (computation state).2

/-- Pure evaluator work leaves the recorder state byte-for-byte unchanged. -/
def StatePreserving {α : Type} (computation : MachineM α) : Prop :=
  ∀ state, (computation state).2 = state

theorem RecordStep.refl (state : MachineState)
    (mode : state.mode = .record) (cursor : state.cursor = state.tape.length) :
    RecordStep state state := by
  exact ⟨mode, cursor, rfl, ⟨[], by simp, ⟨[], by simp⟩⟩⟩

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers

private theorem recordStep_providerReplyState (program : Program) (context : EvalContext)
    (signature : WitnessSignature) (reply : WitnessReply) (state : MachineState)
    (mode : state.mode = .record) (cursor : state.cursor = state.tape.length) :
    RecordStep state (providerReplyState program context signature reply state) := by
  cases reply with
  | failure message =>
      simp only [providerReplyState]
      exact RecordStep.refl state mode cursor
  | value value =>
      by_cases valid : runtimeMatches program context signature.result value
      · simp [providerReplyState, valid]
        exact RecordStep.refl state mode cursor
      · simp only [providerReplyState, valid]
        exact ⟨mode, cursor, rfl, ⟨[], by simp, ⟨[.providerCallback], by simp⟩⟩⟩

end Noctium.Witness.Semantics.Internal

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal

theorem RecordStep.trans {first middle last : MachineState}
    (hm : RecordStep first middle) (hl : RecordStep middle last) :
    RecordStep first last := by
  rcases hm with ⟨hmMode, hmCursor, hmPath, ⟨middleSuffix, hmTape, ⟨middleRejected, hmRejected⟩⟩⟩
  rcases hl with ⟨hlMode, hlCursor, hlPath, ⟨lastSuffix, hlTape, ⟨lastRejected, hlRejected⟩⟩⟩
  refine ⟨hlMode, hlCursor, ?_, ⟨middleSuffix ++ lastSuffix, ?_,
    ⟨middleRejected ++ lastRejected, ?_⟩⟩⟩
  · exact hlPath.trans hmPath
  · rw [hlTape, hmTape, List.append_assoc]
  · rw [hlRejected, hmRejected, List.append_assoc]

theorem recordSafe_bind {α β : Type} (first : MachineM α) (next : α → MachineM β)
    (hfirst : RecordSafe first) (hnext : ∀ value, RecordSafe (next value)) :
    RecordSafe (first >>= next) := by
  intro state hmode hcursor
  cases firstResult : first state with
  | mk result middle =>
      have hmiddle : RecordStep state middle := by
        simpa [firstResult] using hfirst state hmode hcursor
      cases result with
      | error message =>
          simpa [machineMMonad, Monad.toBind, Bind.bind, firstResult] using hmiddle
      | ok value =>
          have hlast := hnext value middle hmiddle.1 hmiddle.2.1
          simpa [machineMMonad, Monad.toBind, Bind.bind, firstResult] using
            RecordStep.trans hmiddle hlast

@[simp] theorem recordSafe_pure {α : Type} (value : α) : RecordSafe (pure value : MachineM α) := by
  intro state hmode hcursor
  exact RecordStep.refl state hmode hcursor

@[simp] theorem recordSafe_fail {α : Type} (message : String) : RecordSafe (fail message : MachineM α) := by
  intro state hmode hcursor
  exact RecordStep.refl state hmode hcursor

@[simp] theorem recordSafe_liftResult {α : Type} (result : Except String α) :
    RecordSafe (liftResult result) := by
  intro state hmode hcursor
  exact RecordStep.refl state hmode hcursor

theorem recordSafe_get : RecordSafe get := by
  intro state hmode hcursor
  exact RecordStep.refl state hmode hcursor

@[simp] theorem statePreserving_bind {α β : Type} (first : MachineM α) (next : α → MachineM β)
    (hfirst : StatePreserving first) (hnext : ∀ value, StatePreserving (next value)) :
    StatePreserving (first >>= next) := by
  intro state
  cases hrun : first state with
  | mk result middle =>
      have hmiddle : middle = state := by simpa [hrun] using hfirst state
      cases result with
      | error message => simpa [machineMMonad, Monad.toBind, Bind.bind, hrun] using hmiddle
      | ok value =>
          simpa [machineMMonad, Monad.toBind, Bind.bind, hrun, hmiddle] using hnext value state

@[simp] theorem statePreserving_pure {α : Type} (value : α) : StatePreserving (pure value : MachineM α) := by
  intro state
  rfl

@[simp] theorem statePreserving_fail {α : Type} (message : String) : StatePreserving (fail message : MachineM α) := by
  intro state
  rfl

@[simp] theorem statePreserving_liftResult {α : Type} (result : Except String α) :
    StatePreserving (liftResult result) := by
  intro state
  rfl

@[simp] theorem statePreserving_get : StatePreserving get := by
  intro state
  rfl

@[simp] theorem recordSafe_ofStatePreserving {α : Type} (computation : MachineM α)
    (preserving : StatePreserving computation) : RecordSafe computation := by
  intro state hmode hcursor
  rw [preserving state]
  exact RecordStep.refl state hmode hcursor

@[simp] theorem recordSafe_if {α : Type} (condition : Bool)
    (yes no : MachineM α) (hy : RecordSafe yes) (hn : RecordSafe no) :
    RecordSafe (if condition then yes else no) := by
  cases condition <;> simp_all

@[simp] theorem statePreserving_if {α : Type} (condition : Bool)
    (yes no : MachineM α) (hy : StatePreserving yes) (hn : StatePreserving no) :
    StatePreserving (if condition then yes else no) := by
  cases condition <;> simp_all

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers

theorem statePreserving_ite {α : Type} (condition : Prop) [Decidable condition]
    (yes no : MachineM α) (hy : StatePreserving yes) (hn : StatePreserving no) :
    StatePreserving (if condition then yes else no) := by
  by_cases h : condition <;> simp [h, hy, hn]

private theorem statePreserving_exceptMatch {α β : Type} (result : Except String α)
    (onError : String → MachineM β) (onOk : α → MachineM β)
    (herror : ∀ message, StatePreserving (onError message))
    (hok : ∀ value, StatePreserving (onOk value)) :
    StatePreserving (match result with
      | .error message => onError message
      | .ok value => onOk value) := by
  cases result with
  | error message => exact herror message
  | ok value => exact hok value

private theorem statePreserving_optionMatch {α β : Type} (result : Option α)
    (onNone : MachineM β) (onSome : α → MachineM β)
    (hnone : StatePreserving onNone) (hsome : ∀ value, StatePreserving (onSome value)) :
    StatePreserving (match result with
      | none => onNone
      | some value => onSome value) := by
  cases result with
  | none => exact hnone
  | some value => exact hsome value

private theorem statePreserving_listForIn {α β : Type}
    (values : List α) (initial : β)
    (step : α → β → MachineM (ForInStep β))
    (safeStep : ∀ value accumulator, StatePreserving (step value accumulator)) :
    StatePreserving (forIn values initial step) := by
  induction values generalizing initial with
  | nil => simp only [List.forIn_nil]; exact statePreserving_pure initial
  | cons head tail ih =>
      simp only [List.forIn_cons]
      apply statePreserving_bind
      · exact safeStep head initial
      · intro result
        cases result with
        | done final => exact statePreserving_pure final
        | yield next => exact ih next

end Noctium.Witness.Semantics.Internal

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal

theorem recordSafe_modify (update : MachineState → MachineState)
    (preserves : ∀ state, state.mode = .record → state.cursor = state.tape.length →
      RecordStep state (update state)) :
    RecordSafe (modify update) := by
  intro state hmode hcursor
  simpa [Noctium.Witness.Semantics.Internal.modify] using preserves state hmode hcursor

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers

private theorem recordEvent_recordSafe (event : WitnessInvocation) :
    RecordSafe (recordEvent event) := by
  intro state hmode hcursor
  unfold recordEvent
  simp only [modify]
  refine ⟨?_, ?_, rfl, ⟨[event], ?_, ⟨[], ?_⟩⟩⟩
  · exact hmode
  · simp [hcursor]
  · simp
  · simp

private theorem recordEvent_finalState (event : WitnessInvocation) (state : MachineState) :
    (recordEvent event state).2 =
      {state with tape := state.tape ++ [event], cursor := state.cursor + 1} := by
  rfl

private theorem recordEvent_resultPair (event : WitnessInvocation) (state : MachineState) :
    recordEvent event state =
      (.ok (), {state with tape := state.tape ++ [event], cursor := state.cursor + 1}) := by
  rfl

private theorem witnessValue_finalState (program : Program) (context : EvalContext)
    (signature : WitnessSignature) (reply : WitnessReply) (state : MachineState) :
    (witnessValue program context signature reply state).2 = state := by
  cases h : normalizedReply program context signature reply <;>
    simp [witnessValue, h, fail, Pure.pure]

private theorem recordStep_recordWitnessCall (program : Program) (context : EvalContext)
    (provider : Provider) (site name : String) (signature : WitnessSignature)
    (arguments : List RuntimeValue) (state : MachineState)
    (hmode : state.mode = .record) (hcursor : state.cursor = state.tape.length) :
    RecordStep state (recordWitnessCall program context provider site name signature arguments state state).2 := by
  let request : ProviderRequest := {
    name := signature.name, operation := signature.operation, capability := signature.capability,
    privateKey := signature.privateKey, stagedState := state.stagedState, arguments}
  cases hprovider : providerReply provider signature request with
  | error message =>
      have hrun :
          (recordWitnessCall program context provider site name signature arguments state state).2 =
            {state with boundaryRejections := state.boundaryRejections ++ [.providerCallback]} := by
        simp [recordWitnessCall, sourceProviderReply, request, hprovider, Bind.bind]
      rw [hrun]
      exact ⟨hmode, hcursor, rfl, ⟨[], by simp, ⟨[.providerCallback], by simp⟩⟩⟩
  | ok reply =>
      let normalized := normalizedReply program context signature reply
      let replyState := providerReplyState program context signature reply state
      let event : WitnessInvocation := {
        ordinal := state.cursor, site, name, path := state.path,
        operation := signature.operation, capability := signature.capability,
        privateKey := signature.privateKey, resultType := signature.result, arguments,
        reply := normalized}
      have hcall :
          (recordWitnessCall program context provider site name signature arguments state state).2 =
            (recordEvent event replyState).2 := by
        simp [recordWitnessCall, sourceProviderReply, request, event, normalized, replyState,
          hprovider, Bind.bind,
          recordEvent_resultPair, witnessValue_finalState]
      rw [hcall]
      have replyStateMode : replyState.mode = .record := by
        cases reply with
        | failure message => simpa [replyState, providerReplyState] using hmode
        | value value =>
            by_cases valid : runtimeMatches program context signature.result value = true
            · simp [replyState, providerReplyState, valid, hmode]
            · simp [replyState, providerReplyState, valid, hmode]
      have replyStateCursor : replyState.cursor = replyState.tape.length := by
        cases reply with
        | failure message => simpa [replyState, providerReplyState] using hcursor
        | value value =>
            by_cases valid : runtimeMatches program context signature.result value = true
            · simp [replyState, providerReplyState, valid, hcursor]
            · simp [replyState, providerReplyState, valid, hcursor]
      exact RecordStep.trans
        (recordStep_providerReplyState program context signature reply state hmode hcursor)
        (recordEvent_recordSafe event replyState replyStateMode replyStateCursor)

theorem recordSafe_authorizeSignature (grants : HostGrants) (signature : WitnessSignature) :
    RecordSafe (authorizeSignature grants signature) := by
  intro state hmode hcursor
  cases hallowed : authorizedProvider grants signature <;>
    simp [authorizeSignature, hallowed, hmode, hcursor, RecordStep, fail, Pure.pure]

private theorem recordSafe_witnessValue (program : Program) (context : EvalContext)
    (signature : WitnessSignature) (reply : WitnessReply) :
    RecordSafe (witnessValue program context signature reply) := by
  intro state hmode hcursor
  cases hnormalized : normalizedReply program context signature reply <;>
    simp [witnessValue, hnormalized, hmode, hcursor, RecordStep, fail, Pure.pure]

theorem recordSafe_withCallPath {α : Type} (path : List DeclarationId)
    (computation : MachineM α) (safe : RecordSafe computation) :
    RecordSafe (withCallPath path computation) := by
  intro state hmode hcursor
  let entered := {state with path := path}
  have henteredMode : entered.mode = .record := by simp [entered, hmode]
  have henteredCursor : entered.cursor = entered.tape.length := by simp [entered, hcursor]
  rcases safe entered henteredMode henteredCursor with
    ⟨hmode', hcursor', hpath', ⟨suffix, htape⟩⟩
  refine ⟨hmode', hcursor', rfl, ⟨suffix, ?_⟩⟩
  simpa [withCallPath, entered] using htape

private theorem recordSafe_bind_get {α : Type} (next : MachineState → MachineM α)
    (safe : ∀ state, state.mode = .record → state.cursor = state.tape.length →
      RecordStep state (next state state).2) :
    RecordSafe (get >>= next) := by
  intro state hmode hcursor
  change RecordStep state ((next state) state).2
  exact safe state hmode hcursor

private theorem recordStep_stageContinue (grants : HostGrants) (capability key : String)
    (value : RuntimeValue) (state : MachineState) (continuation : MachineM RuntimeValue)
    (hmode : state.mode = .record) (hcursor : state.cursor = state.tape.length)
    (hcontinuation : RecordSafe continuation) :
    RecordStep state (stageContinue grants capability key value state continuation state).2 := by
  let updated : MachineState := {state with
    stagedState := writeState state.stagedState key value,
    journal := state.journal ++ [(key, value)]}
  have hupdated : RecordStep state updated := by
    refine ⟨?_, ?_, rfl, ⟨[], ?_, ⟨[], ?_⟩⟩⟩
    · simpa [updated] using hmode
    · simpa [updated] using hcursor
    · simp [updated]
    · simp [updated]
  cases hstateMode : state.mode with
  | replay => cases hmode.symm.trans hstateMode
  | record =>
      by_cases hauthorised : authorizedWrite grants capability key
      · have hcontinued := hcontinuation updated hupdated.1 hupdated.2.1
        have hrun :
            (stageContinue grants capability key value state continuation state).2 =
              (continuation updated).2 := by
          simp [stageContinue, hstateMode, hauthorised, updated, modify, Bind.bind]
        rw [hrun]
        exact RecordStep.trans hupdated hcontinued
      · have hrun :
            (stageContinue grants capability key value state continuation state).2 =
              {state with boundaryRejections := state.boundaryRejections ++ [.stageWrite]} := by
          simp [stageContinue, hstateMode, hauthorised, rejectBoundary, Bind.bind]
        rw [hrun]
        exact ⟨hmode, hcursor, rfl, ⟨[], by simp, ⟨[.stageWrite], by simp⟩⟩⟩

theorem recordSafe_getStageContinue (grants : HostGrants) (capability key : String)
    (value : RuntimeValue) (continuation : MachineM RuntimeValue)
    (hcontinuation : RecordSafe continuation) :
    RecordSafe (get >>= fun state => stageContinue grants capability key value state continuation) := by
  apply recordSafe_bind_get
  intro state hmode hcursor
  exact recordStep_stageContinue grants capability key value state continuation
    hmode hcursor hcontinuation

theorem recordSafe_stageCast (program : Program) (context : EvalContext)
    (type : ResultType) (value : RuntimeValue) :
    RecordSafe (stageCast program context type value) := by
  intro state hmode hcursor
  cases hcast : stageConversion program context type value with
  | ok result =>
      simp only [stageCast, hcast]
      exact RecordStep.refl state hmode hcursor
  | error message =>
      simp only [stageCast, hcast, rejectBoundary]
      exact ⟨hmode, hcursor, rfl, ⟨[], by simp, ⟨[.stageCast], by simp⟩⟩⟩

theorem recordSafe_executeWitnessCallMode (program : Program) (context : EvalContext)
    (provider : Provider) (site name : String) (signature : WitnessSignature)
    (arguments : List RuntimeValue) :
    RecordSafe (executeWitnessCallMode program context provider site name signature arguments) := by
  unfold executeWitnessCallMode
  apply recordSafe_bind_get
  intro current hcurrentMode hcurrentCursor
  simp only [hcurrentMode]
  exact recordStep_recordWitnessCall program context provider site name
    signature arguments current hcurrentMode hcurrentCursor

theorem recordSafe_executeWitnessCall (program : Program) (context : EvalContext)
    (grants : HostGrants) (provider : Provider) (site name : String)
    (arguments : List RuntimeValue) :
    RecordSafe (executeWitnessCall program context grants provider site name arguments) := by
  unfold executeWitnessCall
  apply recordSafe_bind
  · exact recordSafe_liftResult ((Helpers.witnessSignature program name).mapError (·.message))
  · intro signature
    apply recordSafe_bind
    · exact recordSafe_authorizeSignature grants signature
    · intro _
      apply recordSafe_bind
      · exact recordSafe_liftResult (coerceArguments program context signature.parameters arguments)
      · intro coerced
        by_cases hvalid : validateWitnessArguments program context signature coerced
        · simp only [hvalid]
          exact recordSafe_executeWitnessCallMode program context provider site name signature coerced
        · simp only [hvalid]
          exact recordSafe_fail "typed witness argument binding mismatch"

private theorem recordSafe_testMonad (input : Except String Nat) :
    RecordSafe (do
      let value ← liftResult input
      pure value) := by
  repeat' first
  | exact recordSafe_pure _
  | exact recordSafe_fail _
  | exact recordSafe_liftResult _
  | apply recordSafe_bind
  | intro _

end Noctium.Witness.Semantics.Internal

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal

macro "recorder_safe" : tactic => `(tactic|
  repeat' first
  | assumption
  | exact recordSafe_pure _
  | exact recordSafe_fail _
  | exact recordSafe_liftResult _
  | apply termSafe
  | apply termsSafe
  | apply bodySafe
  | apply recordSafe_bind
  | apply recordSafe_if
  | apply recordSafe_executeWitnessCall
  | apply recordSafe_withCallPath
  | apply recordSafe_getStageContinue)

macro "state_preserving" : tactic => `(tactic|
  repeat' first
  | exact statePreserving_pure _
  | exact statePreserving_fail _
  | exact statePreserving_liftResult _
  | exact statePreserving_get
  | apply statePreserving_bind
  | apply statePreserving_if
  | apply statePreserving_ite
  | apply statePreserving_exceptMatch
  | apply statePreserving_optionMatch
  | apply statePreserving_listForIn
  | intro _
  | split
  | simp [fail, machineMMonad, runtimeScalarOfPolicy])

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers

theorem equalityPost_frame (composites : Types.CompositeEnv) (context : EvalContext)
    (values : List RuntimeValue) : StatePreserving (equalityPost composites context values) := by
  intro state
  unfold equalityPost
  cases hleft : values[0]? with
  | none => simp [fail]
  | some left =>
    cases hright : values[1]? with
    | none => simp [fail]
    | some right =>
      simp only
      state_preserving

end Noctium.Witness.Semantics.Internal
