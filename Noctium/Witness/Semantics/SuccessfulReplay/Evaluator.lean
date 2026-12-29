import Noctium.Witness.Semantics.RecordingSafety
import Noctium.Witness.Semantics.SuccessfulReplay.Body
import Noctium.Witness.Semantics.SuccessfulReplay.HelperCall
import Noctium.Witness.Semantics.SuccessfulReplay.Term

namespace Noctium.Witness.Semantics.Internal
open Helpers

private theorem evaluator_successSim_of_termRules (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (sourceAdmitted : Helpers.syntacticPreflight {} program = .ok ())
    (replayAdmitted : Helpers.syntacticPreflight {} (Noctium.Witness.eraseProgram program) = .ok ())
    (callRule : ∀ fuel
      (_ : ∀ scope environment term, RecordSafe
        (evalTerm fuel program context grants sourceProvider scope environment term))
      (_ : ∀ scope environment terms, RecordSafe
        (evalTerms fuel program context grants sourceProvider scope environment terms))
      (_ : ∀ declaration environment body, RecordSafe
        (evalBody fuel program context grants sourceProvider declaration environment body))
      (_ : ∀ scope environment term, SuccessSim
        (evalTerm fuel program context grants sourceProvider scope environment term)
        (evalTerm fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment term))
      (_ : ∀ scope environment terms, SuccessSim
        (evalTerms fuel program context grants sourceProvider scope environment terms)
        (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms))
      (_ : ∀ declaration environment body, SuccessSim
        (evalBody fuel program context grants sourceProvider declaration environment body)
        (evalBody fuel (Noctium.Witness.eraseProgram program) context grants replayProvider
          {declaration with body := Noctium.Witness.eraseStages declaration.body}
          environment (Noctium.Witness.eraseStages body))),
      ∀ scope environment name arguments, SuccessSim
        (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.call name arguments))
        (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.call name arguments)))
    (compositeRule : ∀ fuel
      (_ : ∀ scope environment term, RecordSafe
        (evalTerm fuel program context grants sourceProvider scope environment term))
      (_ : ∀ scope environment terms, RecordSafe
        (evalTerms fuel program context grants sourceProvider scope environment terms))
      (_ : ∀ scope environment term, SuccessSim
        (evalTerm fuel program context grants sourceProvider scope environment term)
        (evalTerm fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment term))
      (_ : ∀ scope environment terms, SuccessSim
        (evalTerms fuel program context grants sourceProvider scope environment terms)
        (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms)),
      ∀ scope environment type leaves, SuccessSim
        (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.composite type leaves))
        (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.composite type leaves))) :
    ∀ fuel,
      (∀ scope environment term, SuccessSim
        (evalTerm fuel program context grants sourceProvider scope environment term)
        (evalTerm fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment term)) ∧
      (∀ scope environment terms, SuccessSim
        (evalTerms fuel program context grants sourceProvider scope environment terms)
        (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms)) ∧
      (∀ declaration environment body, SuccessSim
        (evalBody fuel program context grants sourceProvider declaration environment body)
        (evalBody fuel (Noctium.Witness.eraseProgram program) context grants replayProvider
          {declaration with body := Noctium.Witness.eraseStages declaration.body}
          environment (Noctium.Witness.eraseStages body))) := by
  have _ := sourceAdmitted
  have _ := replayAdmitted
  intro fuel
  induction fuel with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro scope environment term
        simp only [evalTerm]
        exact successSim_fail _
      · intro scope environment terms
        cases terms with
        | nil => simp only [evalTerms]; exact successSim_pure []
        | cons term rest => simp only [evalTerms]; exact successSim_fail _
      · intro declaration environment body
        cases body with
        | nil => simp only [evalBody, Noctium.Witness.eraseStages]; exact successSim_pure RuntimeValue.unit
        | cons statement rest =>
            cases statement <;> simp only [evalBody, Noctium.Witness.eraseStages] <;> exact successSim_fail _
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
      have callSim := callRule fuel termSafe termsSafe bodySafe ih.1 ih.2.1 ih.2.2
      have compositeSim := compositeRule fuel termSafe termsSafe ih.1 ih.2.1
      refine ⟨?_, ?_, ?_⟩
      · exact evalTerm_successSim_step fuel program context grants sourceProvider replayProvider
          termSafe termsSafe ih.1 ih.2.1 callSim compositeSim
      · intro scope environment terms
        exact evalTerms_successSim_step fuel program (Noctium.Witness.eraseProgram program)
          context grants sourceProvider replayProvider scope environment
          (fun term => termSafe scope environment term)
          (fun values => termsSafe scope environment values)
          (fun term => ih.1 scope environment term)
          (fun values => ih.2.1 scope environment values) terms
      · intro declaration environment body
        exact evalBody_successSim_step fuel program context grants sourceProvider replayProvider
          termSafe bodySafe ih.1 ih.2.2 declaration environment body

end Noctium.Witness.Semantics.Internal

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal

theorem eraseProgram_evaluator_successSim (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (sourceAdmitted : Helpers.syntacticPreflight {} program = .ok ())
    (replayAdmitted : Helpers.syntacticPreflight {} (Noctium.Witness.eraseProgram program) = .ok ()) :
    ∀ fuel,
      (∀ scope environment term, SuccessSim
        (evalTerm fuel program context grants sourceProvider scope environment term)
        (evalTerm fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment term)) ∧
      (∀ scope environment terms, SuccessSim
        (evalTerms fuel program context grants sourceProvider scope environment terms)
        (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms)) ∧
      (∀ declaration environment body, SuccessSim
        (evalBody fuel program context grants sourceProvider declaration environment body)
        (evalBody fuel (Noctium.Witness.eraseProgram program) context grants replayProvider
          {declaration with body := Noctium.Witness.eraseStages declaration.body}
          environment (Noctium.Witness.eraseStages body))) := by
  apply evaluator_successSim_of_termRules program context grants sourceProvider replayProvider
    sourceAdmitted replayAdmitted
  · intro fuel termSafe termsSafe bodySafe termSim termsSim bodySim scope environment name arguments
    exact evalTerm_call_successSim_step fuel program context grants sourceProvider replayProvider
      scope environment name arguments sourceAdmitted replayAdmitted
      (fun terms => termsSafe scope environment terms)
      (fun terms => termsSim scope environment terms)
      bodySafe bodySim
  · intro fuel termSafe termsSafe termSim termsSim scope environment type leaves
    exact evalComposite_successSim fuel program context grants sourceProvider replayProvider
      scope environment type leaves
      (termsSafe scope environment leaves)
      (termsSim scope environment leaves)

set_option pp.explicit true in
#print axioms eraseProgram_evaluator_successSim

end Noctium.Witness.Semantics
