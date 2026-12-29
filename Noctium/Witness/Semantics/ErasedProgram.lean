import Noctium.Witness.Semantics.Evaluator
import Noctium.Witness.Semantics.OperationResults

namespace Noctium.Witness.Semantics.Internal
open Helpers

theorem resolve_eraseProgram (limits : Helpers.Limits) (program : Program)
    (scope : Nat) (name : String) (arguments : List ResultType) (span : SourceSpan)
    (sourceAdmitted : Helpers.syntacticPreflight limits program = .ok ())
    (mappedAdmitted : Helpers.syntacticPreflight limits (Noctium.Witness.eraseProgram program) = .ok ()) :
    Helpers.resolveWithLimits limits (Noctium.Witness.eraseProgram program) scope name arguments span =
      (Helpers.resolveWithLimits limits program scope name arguments span).map
        (fun declaration => {declaration with body := Noctium.Witness.eraseStages declaration.body}) := by
  simpa [Noctium.Witness.eraseProgram] using
    Helpers.resolveWithLimits_mapDeclarationBodies limits Noctium.Witness.eraseStages
      program scope name arguments span sourceAdmitted mappedAdmitted

theorem helperEnvironment_eraseProgram (program : Program) (context : EvalContext)
    (declaration : Declaration) (arguments : List RuntimeValue) :
    helperEnvironment (Noctium.Witness.eraseProgram program) context
      {declaration with body := Noctium.Witness.eraseStages declaration.body} arguments =
    helperEnvironment program context declaration arguments := by
  cases declaration <;> rfl

theorem validateWitnessArguments_eraseProgram (program : Program) (context : EvalContext)
    (signature : WitnessSignature) (arguments : List RuntimeValue) :
    validateWitnessArguments (Noctium.Witness.eraseProgram program) context signature arguments =
      validateWitnessArguments program context signature arguments := by
  unfold validateWitnessArguments
  simp [Noctium.Witness.eraseProgram, Helpers.mapDeclarationBodies, runtimeMatches]

theorem projectPost_eraseProgram (program : Program) (value : RuntimeValue)
    (projection : Types.Projection) :
    projectPost (Noctium.Witness.eraseProgram program) value projection = projectPost program value projection := by
  rfl

theorem indexPost_eraseProgram (program : Program) (values : List RuntimeValue) :
    indexPost (Noctium.Witness.eraseProgram program) values = indexPost program values := by
  rfl

theorem coerceRuntime_eraseProgram_body (program : Program) (context : EvalContext)
    (type : ResultType) (value : RuntimeValue) :
    coerceRuntime (Noctium.Witness.eraseProgram program) context type value =
      coerceRuntime program context type value := by
  rfl

end Noctium.Witness.Semantics.Internal
