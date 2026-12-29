import Noctium.Witness.Semantics.ErasedProgram
import Noctium.Witness.Semantics.FailedReplay.Relation

namespace Noctium.Witness.Semantics.Internal
open Helpers

private theorem failureSim_of_frames {α : Type} (left right : MachineM α)
    (leftFrame : StatePreserving left) (rightFrame : StatePreserving right)
    (stable : ResultsStableTogether left right) : FailureSim left right := by
  intro source replay message sourceFinal frozen relation initialAdmitted sourceRun finalAdmitted _
  have sourceFinalEq : sourceFinal = source := by
    have stateEq := congrArg Prod.snd sourceRun
    simpa [leftFrame source] using stateEq.symm
  subst sourceFinal
  have resultEq := stable source replay
  have replayResult : (right replay).1 = .error message := by
    simpa [sourceRun] using resultEq.symm
  refine ⟨replay, ?_, relation, rfl, rfl⟩
  exact Prod.ext replayResult (rightFrame replay)

theorem evalTerms_failureSim_step (fuel : Nat) (program replayProgram : Program)
    (context : EvalContext) (grants : HostGrants)
    (sourceProvider replayProvider : Provider)
    (scope : Nat) (environment : List (String × RuntimeValue))
    (termSafe : ∀ term, RecordSafe
      (evalTerm fuel program context grants sourceProvider scope environment term))
    (termsSafe : ∀ terms, RecordSafe
      (evalTerms fuel program context grants sourceProvider scope environment terms))
    (termSuccess : ∀ term, SuccessSim
      (evalTerm fuel program context grants sourceProvider scope environment term)
      (evalTerm fuel replayProgram context grants replayProvider scope environment term))
    (termsSuccess : ∀ terms, SuccessSim
      (evalTerms fuel program context grants sourceProvider scope environment terms)
      (evalTerms fuel replayProgram context grants replayProvider scope environment terms))
    (termFailure : ∀ term, FailureSim
      (evalTerm fuel program context grants sourceProvider scope environment term)
      (evalTerm fuel replayProgram context grants replayProvider scope environment term))
    (termsFailure : ∀ terms, FailureSim
      (evalTerms fuel program context grants sourceProvider scope environment terms)
      (evalTerms fuel replayProgram context grants replayProvider scope environment terms)) :
    ∀ terms, FailureSim
      (evalTerms (fuel + 1) program context grants sourceProvider scope environment terms)
      (evalTerms (fuel + 1) replayProgram context grants replayProvider scope environment terms) := by
  intro terms
  cases terms with
  | nil =>
      simp only [evalTerms]
      exact failureSim_pure []
  | cons term rest =>
      simp only [evalTerms]
      apply failureSim_bind
      · exact termSafe term
      · intro value
        exact recordSafe_bind _ _ (termsSafe rest)
          (fun values => recordSafe_pure (value :: values))
      · exact termFailure term
      · exact termSuccess term
      · intro value
        apply failureSim_bind
        · exact termsSafe rest
        · intro values
          exact recordSafe_pure (value :: values)
        · exact termsFailure rest
        · exact termsSuccess rest
        · intro values
          exact failureSim_pure (value :: values)

theorem evalTerm_failureSim_step (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (termSafe : ∀ scope environment term, RecordSafe
      (evalTerm fuel program context grants sourceProvider scope environment term))
    (termsSafe : ∀ scope environment terms, RecordSafe
      (evalTerms fuel program context grants sourceProvider scope environment terms))
    (termSuccess : ∀ scope environment term, SuccessSim
      (evalTerm fuel program context grants sourceProvider scope environment term)
      (evalTerm fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment term))
    (termsSuccess : ∀ scope environment terms, SuccessSim
      (evalTerms fuel program context grants sourceProvider scope environment terms)
      (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms))
    (termFailure : ∀ scope environment term, FailureSim
      (evalTerm fuel program context grants sourceProvider scope environment term)
      (evalTerm fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment term))
    (termsFailure : ∀ scope environment terms, FailureSim
      (evalTerms fuel program context grants sourceProvider scope environment terms)
      (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms))
    (callFailure : ∀ scope environment name arguments, FailureSim
      (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.call name arguments))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.call name arguments)))
    (witnessCallFailure : ∀ scope environment site name arguments, FailureSim
      (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.witnessCall site name arguments))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.witnessCall site name arguments))) :
    ∀ scope environment term, FailureSim
      (evalTerm (fuel + 1) program context grants sourceProvider scope environment term)
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment term) := by
  intro scope environment term
  cases term with
  | unit =>
      simp only [evalTerm]
      exact failureSim_pure RuntimeValue.unit
  | native number =>
      simp only [evalTerm]
      by_cases canonical : number < context.modulus
      · simp [canonical]
        exact failureSim_pure (RuntimeValue.scalar (Noctium.Value.native number))
      · simp [canonical]
        exact failureSim_fail "noncanonical native constant"
  | bool value =>
      simp only [evalTerm]
      exact failureSim_pure (RuntimeValue.scalar (Noctium.Value.bool value))
  | uint maximum number =>
      simp only [evalTerm]
      cases canonical : canonicalScalar context (.uint maximum number) with
      | false => simp; exact failureSim_fail "noncanonical bounded unsigned constant"
      | true => simp; exact failureSim_pure (RuntimeValue.scalar (Noctium.Value.uint maximum number))
  | ref name =>
      simp only [evalTerm]
      cases found : environment.lookup name with
      | some value => simp; exact failureSim_pure value
      | none => simp; exact failureSim_fail s!"unbound source value '{name}'"
  | binary operation left right =>
      simp only [evalTerm]
      apply failureSim_bind
      · exact termsSafe scope environment [left, right]
      · intro values
        exact recordSafe_ofStatePreserving _ (binaryPost_frame context operation values)
      · exact termsFailure scope environment [left, right]
      · exact termsSuccess scope environment [left, right]
      · intro values
        have stable : ResultsStableTogether (binaryPost context operation values)
            (binaryPost context operation values) := by
          intro sourceState replayState
          exact binaryPost_stable context operation values sourceState replayState
        exact failureSim_of_frames (binaryPost context operation values)
          (binaryPost context operation values) (binaryPost_frame context operation values)
          (binaryPost_frame context operation values) stable
  | ult left right =>
      simp only [evalTerm]
      apply failureSim_bind
      · exact termsSafe scope environment [left, right]
      · exact fun values => recordSafe_liftResult (unsignedOrder values)
      · exact termsFailure scope environment [left, right]
      · exact termsSuccess scope environment [left, right]
      · exact fun values => failureSim_liftResult (unsignedOrder values)
  | eq left right =>
      have compositesEq : (Noctium.Witness.eraseProgram program).composites = program.composites := rfl
      simp only [evalTerm]
      apply failureSim_bind
      · exact termsSafe scope environment [left, right]
      · intro values
        exact recordSafe_ofStatePreserving _ (equalityPost_frame program.composites context values)
      · exact termsFailure scope environment [left, right]
      · exact termsSuccess scope environment [left, right]
      · intro values
        have stable : ResultsStableTogether (equalityPost program.composites context values)
            (equalityPost (Noctium.Witness.eraseProgram program).composites context values) := by
          intro sourceState replayState
          rw [compositesEq]
          exact equalityPost_resultStable program.composites context values sourceState replayState
        exact failureSim_of_frames (equalityPost program.composites context values)
          (equalityPost (Noctium.Witness.eraseProgram program).composites context values)
          (equalityPost_frame program.composites context values)
          (by rw [compositesEq]; exact equalityPost_frame program.composites context values) stable
  | cast target value =>
      simp only [evalTerm]
      apply failureSim_bind
      · exact termSafe scope environment value
      · intro _
        exact recordSafe_liftResult _
      · exact termFailure scope environment value
      · exact termSuccess scope environment value
      · intro result
        exact failureSim_liftResult (castRuntime context target result)
  | castNominalUInt target value =>
      simp only [evalTerm]
      apply failureSim_bind
      · exact termSafe scope environment value
      · intro _
        exact recordSafe_liftResult _
      · exact termFailure scope environment value
      · exact termSuccess scope environment value
      · intro result
        exact failureSim_liftResult (castRuntime context (.uint target.maximum) result)
  | castNominalField _ value =>
      simp only [evalTerm]
      apply failureSim_bind
      · exact termSafe scope environment value
      · intro _
        exact recordSafe_liftResult _
      · exact termFailure scope environment value
      · exact termSuccess scope environment value
      · intro result
        exact failureSim_liftResult (castRuntime context .native result)
  | disclose span value | «at» span value =>
      simp only [evalTerm]
      exact termFailure scope environment value
  | select condition yes no =>
      simp only [evalTerm]
      apply failureSim_bind
      · exact termsSafe scope environment [condition, yes, no]
      · intro values
        exact recordSafe_ofStatePreserving _ (selectPost_frame context values)
      · exact termsFailure scope environment [condition, yes, no]
      · exact termsSuccess scope environment [condition, yes, no]
      · intro values
        have stable : ResultsStableTogether (selectPost context values)
            (selectPost context values) := by
          intro sourceState replayState
          exact selectPost_resultStable context values sourceState replayState
        exact failureSim_of_frames (selectPost context values) (selectPost context values)
          (selectPost_frame context values) (selectPost_frame context values) stable
  | ite condition yes no | andThen condition yes | orElse condition yes =>
      simp only [evalTerm]
      exact failureSim_fail "source term is outside the bounded native replay semantics"
  | witness name type =>
      simp only [evalTerm]
      exact failureSim_fail "source term is outside the bounded native replay semantics"
  | witnessCall site name arguments =>
      exact witnessCallFailure scope environment site name arguments
  | poseidon2 domain left right =>
      simp only [evalTerm]
      apply failureSim_bind
      · exact termsSafe scope environment [left, right]
      · intro values
        exact recordSafe_ofStatePreserving _ (poseidonPost_frame context domain values)
      · exact termsFailure scope environment [left, right]
      · exact termsSuccess scope environment [left, right]
      · intro values
        have stable : ResultsStableTogether (poseidonPost context domain values)
            (poseidonPost context domain values) := by
          intro sourceState replayState
          exact poseidonPost_resultStable context domain values sourceState replayState
        exact failureSim_of_frames (poseidonPost context domain values)
          (poseidonPost context domain values) (poseidonPost_frame context domain values)
          (poseidonPost_frame context domain values) stable
  | call name arguments =>
      exact callFailure scope environment name arguments
  | composite type leaves =>
      simp only [evalTerm]
      have compositesEq : (Noctium.Witness.eraseProgram program).composites = program.composites := rfl
      rw [compositesEq]
      apply failureSim_bind
      · exact recordSafe_liftResult ((Types.compileType program.composites type).mapError (·.message))
      · intro compiled
        exact recordSafe_bind _ _ (termsSafe scope environment leaves)
          (fun values => recordSafe_ofStatePreserving _ (compositePost_frame program context type compiled values))
      · exact failureSim_liftResult ((Types.compileType program.composites type).mapError (·.message))
      · exact successSim_liftResult ((Types.compileType program.composites type).mapError (·.message))
      · intro compiled
        apply failureSim_bind
        · exact termsSafe scope environment leaves
        · intro values
          exact recordSafe_ofStatePreserving _ (compositePost_frame program context type compiled values)
        · exact termsFailure scope environment leaves
        · exact termsSuccess scope environment leaves
        · intro values
          change FailureSim (compositePost program context type compiled values)
            (compositePost (Noctium.Witness.eraseProgram program) context type compiled values)
          have erasedPost : compositePost (Noctium.Witness.eraseProgram program)
              context type compiled values = compositePost program context type compiled values := rfl
          rw [erasedPost]
          have stable : ResultsStableTogether (compositePost program context type compiled values)
              (compositePost program context type compiled values) := by
            intro sourceState replayState
            exact compositePost_resultsStable program context type compiled values sourceState replayState
          exact failureSim_of_frames (compositePost program context type compiled values)
            (compositePost program context type compiled values)
            (compositePost_frame program context type compiled values)
            (compositePost_frame program context type compiled values) stable
  | project value projection =>
      simp only [evalTerm]
      apply failureSim_bind
      · exact termSafe scope environment value
      · intro result
        exact recordSafe_ofStatePreserving _ (projectPost_frame program result projection)
      · exact termFailure scope environment value
      · exact termSuccess scope environment value
      · intro result
        change FailureSim (projectPost program result projection)
          (projectPost (Noctium.Witness.eraseProgram program) result projection)
        rw [projectPost_eraseProgram]
        have stable : ResultsStableTogether (projectPost program result projection)
            (projectPost program result projection) := by
          intro sourceState replayState
          exact projectPost_resultStable program result projection sourceState replayState
        exact failureSim_of_frames (projectPost program result projection)
          (projectPost program result projection) (projectPost_frame program result projection)
          (projectPost_frame program result projection) stable
  | index value selectedIndex =>
      simp only [evalTerm]
      apply failureSim_bind
      · exact termsSafe scope environment [value, selectedIndex]
      · intro values
        exact recordSafe_ofStatePreserving _ (indexPost_frame program values)
      · exact termsFailure scope environment [value, selectedIndex]
      · exact termsSuccess scope environment [value, selectedIndex]
      · intro values
        change FailureSim (indexPost program values)
          (indexPost (Noctium.Witness.eraseProgram program) values)
        rw [indexPost_eraseProgram]
        have stable : ResultsStableTogether (indexPost program values) (indexPost program values) := by
          intro sourceState replayState
          exact indexPost_resultStable program values sourceState replayState
        exact failureSim_of_frames (indexPost program values) (indexPost program values)
          (indexPost_frame program values) (indexPost_frame program values) stable
  | effect kind label result =>
      simp only [evalTerm]
      exact failureSim_fail "source term is outside the bounded native replay semantics"
  | boolAnd _ _ | boolOr _ _ | boolXor _ _ | curve _ _ | bytes _ _ | bytes32Literal _
  | opaqueBytesEmpty | opaqueStringEmpty | foreignConstant _ _ | bytesAt _ _ =>
      simp only [evalTerm]
      exact failureSim_fail "source term is outside the bounded native replay semantics"

end Noctium.Witness.Semantics.Internal
