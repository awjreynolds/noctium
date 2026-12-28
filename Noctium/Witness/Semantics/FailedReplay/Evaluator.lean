import Noctium.Witness.Semantics.FailedReplay.Body
import Noctium.Witness.Semantics.FailedReplay.HelperCall
import Noctium.Witness.Semantics.FailedReplay.Term
import Noctium.Witness.Semantics.FailedReplay.WitnessCall
import Noctium.Witness.Semantics.SuccessfulReplay.Evaluator

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal

/-- Failed source executions replay the same error and ordered witness cursor after
stage erasure, provided both programs pass syntactic preflight and the actual
source execution starts and ends with an empty rejected-boundary trace. The proof
relates interpreter semantics. It does not prove provider honesty or host state
transitions. -/
theorem eraseProgram_evaluator_failureSim (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (sourceAdmitted : Helpers.syntacticPreflight {} program = .ok ())
    (replayAdmitted : Helpers.syntacticPreflight {} (Noctium.Witness.eraseProgram program) = .ok ()) :
    ∀ fuel,
      (∀ scope environment term, FailureSim
        (evalTerm fuel program context grants sourceProvider scope environment term)
        (evalTerm fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment term)) ∧
      (∀ scope environment terms, FailureSim
        (evalTerms fuel program context grants sourceProvider scope environment terms)
        (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms)) ∧
      (∀ declaration environment body, FailureSim
        (evalBody fuel program context grants sourceProvider declaration environment body)
        (evalBody fuel (Noctium.Witness.eraseProgram program) context grants replayProvider
          {declaration with body := Noctium.Witness.eraseStages declaration.body}
          environment (Noctium.Witness.eraseStages body))) := by
  intro fuel
  induction fuel with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro scope environment term
        simp only [evalTerm]
        exact failureSim_fail "native witness execution fuel exhausted"
      · intro scope environment terms
        cases terms with
        | nil => simp only [evalTerms]; exact failureSim_pure []
        | cons term rest => simp only [evalTerms]; exact failureSim_fail "native witness execution fuel exhausted"
      · intro declaration environment body
        cases body with
        | nil => simp only [evalBody, Noctium.Witness.eraseStages]; exact failureSim_pure RuntimeValue.unit
        | cons statement rest =>
            cases statement <;> simp [evalBody, Noctium.Witness.eraseStages] <;>
              exact failureSim_fail "native witness execution fuel exhausted"
  | succ fuel ih =>
      have recorder := evaluator_recordSafe fuel
      have termSafe : ∀ scope environment term, RecordSafe
          (evalTerm fuel program context grants sourceProvider scope environment term) :=
        fun scope environment term => recorder.1 program context grants sourceProvider scope environment term
      have termsSafe : ∀ scope environment terms, RecordSafe
          (evalTerms fuel program context grants sourceProvider scope environment terms) :=
        fun scope environment terms => recorder.2.1 program context grants sourceProvider scope environment terms
      have bodySafe : ∀ declaration environment body, RecordSafe
          (evalBody fuel program context grants sourceProvider declaration environment body) :=
        fun declaration environment body => recorder.2.2 program context grants sourceProvider declaration environment body
      have lowerSuccess := eraseProgram_evaluator_successSim program context grants
        sourceProvider replayProvider sourceAdmitted replayAdmitted fuel
      have termsFailure : ∀ scope environment terms, FailureSim
          (evalTerms fuel program context grants sourceProvider scope environment terms)
          (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms) :=
        fun scope environment terms => ih.2.1 scope environment terms
      have callFailure : ∀ scope environment name arguments, FailureSim
          (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.call name arguments))
          (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.call name arguments)) := by
        intro scope environment name arguments
        exact evalTerm_call_failureSim_step fuel program context grants sourceProvider replayProvider
          scope environment name arguments sourceAdmitted replayAdmitted
          (fun terms => termsSafe scope environment terms)
          (fun terms => lowerSuccess.2.1 scope environment terms)
          (fun terms => termsFailure scope environment terms)
          bodySafe (fun declaration callEnvironment body => ih.2.2 declaration callEnvironment body)
      have witnessCallFailure : ∀ scope environment site name arguments, FailureSim
          (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.witnessCall site name arguments))
          (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.witnessCall site name arguments)) := by
        intro scope environment site name arguments
        exact evalTerm_witnessCall_failureSim_step fuel program context grants sourceProvider replayProvider
          scope environment site name arguments
          (termsSafe scope environment arguments)
          (lowerSuccess.2.1 scope environment arguments)
          (termsFailure scope environment arguments)
      have termFailureNow : ∀ scope environment term, FailureSim
          (evalTerm (fuel + 1) program context grants sourceProvider scope environment term)
          (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment term) := by
        intro scope environment term
        exact evalTerm_failureSim_step fuel program context grants sourceProvider replayProvider
          termSafe termsSafe lowerSuccess.1 lowerSuccess.2.1 ih.1 termsFailure
          callFailure witnessCallFailure scope environment term
      have termsFailureNow : ∀ scope environment terms, FailureSim
          (evalTerms (fuel + 1) program context grants sourceProvider scope environment terms)
          (evalTerms (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms) := by
        intro scope environment terms
        exact evalTerms_failureSim_step fuel program (Noctium.Witness.eraseProgram program)
          context grants sourceProvider replayProvider scope environment
          (fun term => termSafe scope environment term)
          (fun items => termsSafe scope environment items)
          (fun term => lowerSuccess.1 scope environment term)
          (fun items => lowerSuccess.2.1 scope environment items)
          (fun term => ih.1 scope environment term)
          (fun items => ih.2.1 scope environment items) terms
      have bodyFailureNow : ∀ declaration environment body, FailureSim
          (evalBody (fuel + 1) program context grants sourceProvider declaration environment body)
          (evalBody (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider
            {declaration with body := Noctium.Witness.eraseStages declaration.body}
            environment (Noctium.Witness.eraseStages body)) := by
        intro declaration environment body
        exact evalBody_failureSim_step fuel program context grants sourceProvider replayProvider
          termSafe bodySafe lowerSuccess.1 (fun scope environment term => ih.1 scope environment term)
          lowerSuccess.2.2
          (fun declaration environment body => ih.2.2 declaration environment body)
          declaration environment body
      exact ⟨termFailureNow, termsFailureNow, bodyFailureNow⟩

set_option pp.explicit true in
#print axioms eraseProgram_evaluator_failureSim

end Noctium.Witness.Semantics
