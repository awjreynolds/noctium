import Noctium.Witness.Semantics
import Noctium.Witness.Semantics.FailedReplay.Evaluator

namespace Noctium.Witness.Semantics.Internal
open Helpers

theorem entrypoint_eraseProgram (program : Program) (entryName : String) :
    entrypoint (Noctium.Witness.eraseProgram program) entryName =
      (entrypoint program entryName).map fun (exportItem, declaration) =>
        (exportItem, {declaration with body := Noctium.Witness.eraseStages declaration.body}) := by
  unfold entrypoint Noctium.Witness.eraseProgram
  have hExports : (Helpers.mapDeclarationBodies Noctium.Witness.eraseStages program).exports =
      program.exports := rfl
  rw [hExports]
  cases hExport : program.exports.find? (·.name == entryName) with
  | none => simp [Except.map]
  | some foundEntry =>
      simp only [Helpers.mapDeclarationBodies_findDeclarationById]
      cases hDeclaration : program.declarations.find? (fun declaration => declaration.id == foundEntry.target) with
      | none => simp [Except.map]
      | some declaration => rfl

theorem entryEnvironment_eraseProgram (program : Program) (context : EvalContext)
    (entryName : String) (inputs : List (String × RuntimeValue)) :
    entryEnvironment (Noctium.Witness.eraseProgram program) context entryName inputs =
      entryEnvironment program context entryName inputs := by
  unfold entryEnvironment
  rw [entrypoint_eraseProgram]
  cases h : entrypoint program entryName with
  | error message =>
      simp [Except.map, Except.bind, Bind.bind]
  | ok result =>
      cases result with
      | mk exportItem declaration =>
          simp only [Except.map]
          cases declaration <;> rfl

end Noctium.Witness.Semantics.Internal

namespace Noctium.Witness.Semantics
open Helpers Internal

deriving instance ReflBEq for WitnessReply, WitnessInvocation, ExecutionResult

/-- Admission is a property of the actual source run selected by the existing
compiler/input/entrypoint checks. It mentions no replay result. -/
def InvocationBoundaryAdmission (limits : Helpers.Limits) (fuel : Nat)
    (context : EvalContext) (program : Program) (entryName : String)
    (originalInputs initialState : List (String × RuntimeValue))
    (grants : HostGrants) (provider : Provider) : Prop :=
  ∀ admission normalized exportItem declaration environment,
    admitNativeReplay limits program entryName = .ok admission →
    normalizeExternalInputs context admission.externalInputs originalInputs = .ok normalized →
    entrypoint program entryName = .ok (exportItem, declaration) →
    entryEnvironment program context entryName normalized = .ok environment →
    ((evalBody fuel program context grants provider declaration environment declaration.body)
      {mode := .record, stagedState := initialState, path := [declaration.id]}).2.boundaryRejections = []

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers

private theorem replay_recorded_body (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (provider : Provider)
    (declaration : Declaration) (environment : List (String × RuntimeValue))
    (initialState : List (String × RuntimeValue))
    (sourceResult : Except String RuntimeValue) (sourceFinal : MachineState)
    (sourcePreflight : Helpers.syntacticPreflight {} program = .ok ())
    (erasedPreflight : Helpers.syntacticPreflight {} (Noctium.Witness.eraseProgram program) = .ok ())
    (sourceRun : evalBody fuel program context grants provider declaration environment declaration.body
      {mode := .record, stagedState := initialState, path := [declaration.id]} = (sourceResult, sourceFinal))
    (admitted : sourceFinal.boundaryRejections = []) :
    ∃ replayFinal,
      evalBody fuel (Noctium.Witness.eraseProgram program) context grants
        (fun _ => .failure "replay attempted to rerun a host provider")
        {declaration with body := Noctium.Witness.eraseStages declaration.body}
        environment (Noctium.Witness.eraseStages declaration.body)
        {mode := .replay, stagedState := initialState, tape := sourceFinal.tape,
          path := [declaration.id]} = (sourceResult, replayFinal) ∧
      ReplayStateRelation sourceFinal.tape sourceFinal replayFinal ∧
      replayFinal.stagedState = initialState ∧ replayFinal.journal = [] := by
  let initial : MachineState := {mode := .record, stagedState := initialState, path := [declaration.id]}
  let replay : MachineState := {mode := .replay, stagedState := initialState, tape := sourceFinal.tape, path := [declaration.id]}
  have initialRelation : ReplayStateRelation sourceFinal.tape initial replay := by
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨sourceFinal.tape, rfl⟩⟩
  cases sourceResult with
  | ok value =>
      exact (eraseProgram_evaluator_successSim program context grants provider
        (fun _ => .failure "replay attempted to rerun a host provider") sourcePreflight erasedPreflight
        fuel).2.2 declaration environment declaration.body initial replay value sourceFinal sourceFinal.tape
          initialRelation sourceRun ⟨[], by simp⟩
  | error message =>
      exact (eraseProgram_evaluator_failureSim program context grants provider
        (fun _ => .failure "replay attempted to rerun a host provider") sourcePreflight erasedPreflight
        fuel).2.2 declaration environment declaration.body initial replay message sourceFinal sourceFinal.tape
          initialRelation rfl sourceRun admitted ⟨[], by simp⟩

#print axioms replay_recorded_body

private theorem recordInvocation_body (limits : Helpers.Limits) (fuel : Nat)
    (context : EvalContext) (program : Program) (entryName : String)
    (originalInputs initialState : List (String × RuntimeValue))
    (grants : HostGrants) (provider : Provider) (invocation : RecordedInvocation)
    (recorded : recordInvocation limits fuel context program entryName originalInputs initialState grants provider = .ok invocation) :
    ∃ admission normalized exportItem declaration environment result finalState,
      admitNativeReplay limits program entryName = .ok admission ∧
      normalizeExternalInputs context admission.externalInputs originalInputs = .ok normalized ∧
      entrypoint program entryName = .ok (exportItem, declaration) ∧
      entryEnvironment program context entryName normalized = .ok environment ∧
      evalBody fuel program context grants provider declaration environment declaration.body
        {mode := .record, stagedState := initialState, path := [declaration.id]} = (result, finalState) ∧
      invocation = {source := program, entryName, originalInputs := normalized, initialState, grants, observation := executionObservation result finalState} := by
  cases modulus : context.modulus == Field.modulus with
  | false => simp [bind, Except.bind, recordInvocation, modulus] at recorded
  | true =>
    by_cases bounded : fuel > limits.maxExecutionSteps
    · simp [bind, Except.bind, recordInvocation, modulus, bounded] at recorded
    · cases admissionResult : admitNativeReplay limits program entryName with
      | error message => simp [bind, Except.bind, recordInvocation, modulus, bounded, admissionResult] at recorded
      | ok admission =>
        cases normalizedResult : normalizeExternalInputs context admission.externalInputs originalInputs with
        | error message => simp [bind, Except.bind, recordInvocation, modulus, bounded, admissionResult, normalizedResult] at recorded
        | ok normalized =>
          cases canonical : canonicalInitialState program context initialState with
          | false => simp [bind, Except.bind, recordInvocation, modulus, bounded, admissionResult, normalizedResult, canonical] at recorded
          | true =>
            cases environmentResult : entryEnvironment program context entryName normalized with
            | error message => simp [bind, Except.bind, recordInvocation, modulus, bounded, admissionResult, normalizedResult, canonical, environmentResult] at recorded
            | ok environment =>
              cases entryResult : entrypoint program entryName with
              | error message => simp [bind, Except.bind, recordInvocation, modulus, bounded, admissionResult, normalizedResult, canonical, environmentResult, entryResult] at recorded
              | ok pair =>
                rcases pair with ⟨exportItem, declaration⟩
                cases bodyResult : evalBody fuel program context grants provider declaration environment declaration.body
                    {mode := .record, stagedState := initialState, path := [declaration.id]} with
                | mk result finalState =>
                  refine ⟨admission, normalized, exportItem, declaration, environment, result, finalState,
                    (by first | rfl | exact admissionResult), (by first | rfl | exact normalizedResult), (by first | rfl | exact entryResult), (by first | rfl | exact environmentResult), (by first | rfl | exact bodyResult), ?_⟩
                  simpa [bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
                    recordInvocation, modulus, bounded, admissionResult, normalizedResult,
                    canonical, environmentResult, entryResult, bodyResult] using recorded.symm

#print axioms recordInvocation_body

private theorem runReplay_matches (limits : Helpers.Limits) (fuel : Nat)
    (context : EvalContext) (program : Program) (entryName : String)
    (originalInputs suppliedInputs initialState : List (String × RuntimeValue))
    (grants : HostGrants) (provider : Provider)
    (invocation : RecordedInvocation) (report : ReplayReport)
    (sourcePreflight : Helpers.syntacticPreflight {} program = .ok ())
    (erasedPreflight : Helpers.syntacticPreflight {} (Noctium.Witness.eraseProgram program) = .ok ())
    (admitted : InvocationBoundaryAdmission limits fuel context program entryName originalInputs initialState grants provider)
    (recorded : recordInvocation limits fuel context program entryName originalInputs initialState grants provider = .ok invocation)
    (replayed : runReplay limits fuel context invocation suppliedInputs = .ok report) :
    report.execution.result = invocation.observation.result ∧
      report.execution.cursor = invocation.observation.cursor ∧
      report.execution.tape = invocation.observation.tape ∧
      report.execution.stagedState = initialState ∧ report.execution.journal = [] := by
  obtain ⟨admission, normalized, exportItem, declaration, environment, result, finalState,
    hAdmission, hNormalized, hEntry, hEnvironment, hBody, hInvocation⟩ :=
    recordInvocation_body limits fuel context program entryName originalInputs initialState grants provider invocation recorded
  have boundary : finalState.boundaryRejections = [] := by
    have accepted := admitted admission normalized exportItem declaration environment hAdmission hNormalized hEntry hEnvironment
    rw [hBody] at accepted
    exact accepted
  obtain ⟨replayFinal, hReplayBody, relation, storeFrame, journalFrame⟩ :=
    replay_recorded_body fuel program context grants provider declaration environment initialState result finalState
      sourcePreflight erasedPreflight hBody boundary
  have sourceCursor : finalState.cursor = finalState.tape.length := relation.2.2.1
  have cursorEq : replayFinal.cursor = finalState.cursor := relation.2.2.2.1
  have tapeEq : replayFinal.tape = finalState.tape := relation.2.2.2.2.2.1
  have completeCursor : replayFinal.cursor = finalState.tape.length := cursorEq.trans sourceCursor
  have hErasedEntry : entrypoint (Noctium.Witness.eraseProgram program) entryName =
      .ok (exportItem, {declaration with body := Noctium.Witness.eraseStages declaration.body}) := by
    rw [entrypoint_eraseProgram, hEntry]
    rfl
  have hErasedEnvironment : entryEnvironment (Noctium.Witness.eraseProgram program) context entryName normalized = .ok environment := by
    rw [entryEnvironment_eraseProgram, hEnvironment]
  subst invocation
  cases modulus : context.modulus == Field.modulus with
  | false => simp [bind, Except.bind, runReplay, modulus] at replayed
  | true =>
    by_cases bounded : fuel > limits.maxExecutionSteps
    · simp [bind, Except.bind, runReplay, modulus, bounded] at replayed
    · cases supplied : normalizeExternalInputs context admission.externalInputs suppliedInputs with
      | error message => simp [bind, Except.bind, runReplay, modulus, bounded, hAdmission, supplied] at replayed
      | ok suppliedValues =>
        cases same : sameRuntimeBindings suppliedValues normalized with
        | false => simp [bind, Except.bind, runReplay, modulus, bounded, hAdmission, supplied, same] at replayed
        | true =>
          cases result with
          | error message =>
            cases callTape : replayTapeInputs program context normalized admission.host.calls finalState.tape false with
            | error message => simp [bind, Except.bind, runReplay, executionObservation, modulus, bounded, hAdmission, supplied, same, callTape] at replayed
            | ok fresh =>
              simp [bind, Except.bind, pure, Except.pure, runReplay, executionObservation, modulus, bounded, hAdmission, supplied, same, callTape,
                hErasedEntry, hErasedEnvironment, hReplayBody, completeCursor, tapeEq] at replayed
              cases replayed
              simp [executionObservation, sourceCursor, storeFrame, journalFrame]
          | ok value =>
            cases callTape : replayTapeInputs program context normalized admission.host.calls finalState.tape true with
            | error message => simp [bind, Except.bind, runReplay, executionObservation, modulus, bounded, hAdmission, supplied, same, callTape] at replayed
            | ok fresh =>
              cases completeMap : validateCompleteInputMap context admission normalized fresh with
              | error message => simp [bind, Except.bind, runReplay, executionObservation, modulus, bounded, hAdmission, supplied, same, callTape, completeMap] at replayed
              | ok completeValues =>
                simp [bind, Except.bind, pure, Except.pure, runReplay, executionObservation, modulus, bounded, hAdmission, supplied, same, callTape,
                  completeMap, hErasedEntry, hErasedEnvironment, hReplayBody, completeCursor, tapeEq] at replayed
                cases replayed
                simp [executionObservation, sourceCursor, storeFrame, journalFrame]

end Noctium.Witness.Semantics.Internal

namespace Noctium.Witness.Semantics
open Helpers Internal

theorem replayInvocation_ok (limits : Helpers.Limits) (fuel : Nat) (context : EvalContext)
    (invocation : RecordedInvocation) (suppliedInputs : List (String × RuntimeValue))
    (report : ReplayReport) :
    replayInvocation limits fuel context invocation suppliedInputs = .ok report ↔
      runReplay limits fuel context invocation suppliedInputs = .ok report ∧
        sameExecution report.execution invocation.observation = true := by
  unfold replayInvocation
  cases runReplay limits fuel context invocation suppliedInputs with
  | error message => simp [bind, Except.bind]
  | ok found =>
    cases same : sameExecution found.execution invocation.observation with
    | false =>
      simp only [bind, Except.bind, same, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
        Except.ok.injEq, not_and]
      rintro rfl
      simp [same]
    | true =>
      simp only [bind, Except.bind, same, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
      constructor
      · rintro rfl
        exact ⟨rfl, same⟩
      · exact And.left

theorem recordInvocation_replayInvocation_matches (limits : Helpers.Limits) (fuel : Nat)
    (context : EvalContext) (program : Program) (entryName : String)
    (originalInputs suppliedInputs initialState : List (String × RuntimeValue))
    (grants : HostGrants) (provider : Provider)
    (invocation : RecordedInvocation)
    (sourcePreflight : Helpers.syntacticPreflight {} program = .ok ())
    (erasedPreflight : Helpers.syntacticPreflight {} (Noctium.Witness.eraseProgram program) = .ok ())
    (admitted : InvocationBoundaryAdmission limits fuel context program entryName originalInputs initialState grants provider)
    (recorded : recordInvocation limits fuel context program entryName originalInputs initialState grants provider = .ok invocation) :
    replayInvocation limits fuel context invocation suppliedInputs =
        runReplay limits fuel context invocation suppliedInputs ∧
      ∀ report, replayInvocation limits fuel context invocation suppliedInputs = .ok report →
        report.execution.result = invocation.observation.result ∧
        report.execution.cursor = invocation.observation.cursor ∧
        report.execution.tape = invocation.observation.tape ∧
        report.execution.stagedState = initialState ∧ report.execution.journal = [] := by
  have matching := fun report => runReplay_matches limits fuel context program entryName originalInputs
    suppliedInputs initialState grants provider invocation report sourcePreflight erasedPreflight admitted recorded
  constructor
  · cases run : runReplay limits fuel context invocation suppliedInputs with
    | error message => simp [replayInvocation, run, bind, Except.bind]
    | ok report =>
      obtain ⟨result, cursor, tape, _⟩ := matching report run
      exact (replayInvocation_ok ..).mpr ⟨run, by simp [sameExecution, result, cursor, tape]⟩
  · intro report replayed
    exact matching report ((replayInvocation_ok ..).mp replayed).1

#print axioms recordInvocation_replayInvocation_matches

end Noctium.Witness.Semantics
