import Noctium.Witness.Semantics.SuccessfulReplay.WitnessCall

namespace Noctium.Witness.Semantics.Internal
open Helpers

private theorem successSim_of_frameResultStable {α : Type} (computation : MachineM α)
    (frame : StatePreserving computation) (stable : ResultStable computation) :
    SuccessSim computation computation := by
  intro source replay value sourceFinal frozen relation sourceRun _
  have sourceFrame := frame source
  have sourceResult := congrArg Prod.fst sourceRun
  have finalEq : sourceFinal = source := by
    have h := congrArg Prod.snd sourceRun
    simpa [sourceFrame] using h.symm
  subst sourceFinal
  have replayResult := stable replay source
  have replayOutput : (computation replay).1 = .ok value := by
    simpa [sourceRun] using replayResult
  refine ⟨replay, ?_, relation, rfl, rfl⟩
  exact Prod.ext replayOutput (frame replay)

private theorem evalTerm_unit_successSim (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (scope : Nat) (environment : List (String × RuntimeValue)) :
    SuccessSim (evalTerm (fuel + 1) program context grants sourceProvider scope environment .unit)
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment .unit) := by
  simp only [evalTerm]
  exact successSim_pure RuntimeValue.unit

private theorem evalTerm_native_successSim (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (scope number : Nat) (environment : List (String × RuntimeValue)) :
    SuccessSim (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.native number))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.native number)) := by
  simp only [evalTerm]
  by_cases h : number < context.modulus
  · simp only [ite_eq_left h]
    exact successSim_pure _
  · simp only [ite_eq_right h]
    exact successSim_fail _

private theorem evalTerm_bool_successSim (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (scope : Nat) (value : Bool) (environment : List (String × RuntimeValue)) :
    SuccessSim (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.bool value))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.bool value)) := by
  simp only [evalTerm]
  exact successSim_pure _

private theorem evalTerm_uint_successSim (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (scope maximum number : Nat) (environment : List (String × RuntimeValue)) :
    SuccessSim (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.uint maximum number))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.uint maximum number)) := by
  simp only [evalTerm]
  by_cases h : canonicalScalar context (.uint maximum number) = true
  · simp only [ite_eq_left h]
    exact successSim_pure _
  · simp only [ite_eq_right h]
    exact successSim_fail _

private theorem evalTerm_ref_successSim (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (scope : Nat) (environment : List (String × RuntimeValue)) (name : String) :
    SuccessSim (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.ref name))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.ref name)) := by
  simp only [evalTerm]
  cases found : environment.lookup name with
  | some value => simp only; exact successSim_pure value
  | none => simp only; exact successSim_fail s!"unbound source value '{name}'"

private theorem evalTerm_cast_successSim_step (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (scope : Nat) (environment : List (String × RuntimeValue))
    (term : Term) (target : Ty)
    (termSafe : RecordSafe (evalTerm fuel program context grants sourceProvider scope environment term))
    (termSim : SuccessSim
      (evalTerm fuel program context grants sourceProvider scope environment term)
      (evalTerm fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment term)) :
    SuccessSim (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.cast target term))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.cast target term)) := by
  simp only [evalTerm]
  apply successSim_bind
  · exact termSafe
  · intro _
    exact recordSafe_liftResult _
  · exact termSim
  · intro value
    exact successSim_liftResult (castRuntime context target value)

private theorem evalTerm_binary_successSim_step (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (scope : Nat) (environment : List (String × RuntimeValue))
    (left right : Term) (operation : ScalarPolicy.Binary)
    (termsSafe : ∀ terms, RecordSafe (evalTerms fuel program context grants sourceProvider scope environment terms))
    (termsSim : ∀ terms, SuccessSim
      (evalTerms fuel program context grants sourceProvider scope environment terms)
      (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms)) :
    SuccessSim (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.binary operation left right))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.binary operation left right)) := by
  simp only [evalTerm]
  apply successSim_bind
  · exact termsSafe [left, right]
  · intro values
    exact recordSafe_ofStatePreserving _ (binaryPost_frame context operation values)
  · exact termsSim [left, right]
  · intro values
    change SuccessSim (binaryPost context operation values) (binaryPost context operation values)
    apply successSim_of_frameResultStable
    · exact binaryPost_frame context operation values
    · exact binaryPost_stable context operation values

private theorem equalityPost_successSim (composites : Types.CompositeEnv) (context : EvalContext)
    (values : List RuntimeValue) :
    SuccessSim (equalityPost composites context values) (equalityPost composites context values) := by
  apply successSim_of_frameResultStable
  · exact equalityPost_frame composites context values
  · exact equalityPost_resultStable composites context values

private theorem selectPost_successSim (context : EvalContext) (values : List RuntimeValue) :
    SuccessSim (selectPost context values) (selectPost context values) := by
  apply successSim_of_frameResultStable
  · exact selectPost_frame context values
  · exact selectPost_resultStable context values

private theorem evalTerm_eq_successSim_step (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (scope : Nat) (environment : List (String × RuntimeValue))
    (left right : Term)
    (termsSafe : ∀ terms, RecordSafe (evalTerms fuel program context grants sourceProvider scope environment terms))
    (termsSim : ∀ terms, SuccessSim
      (evalTerms fuel program context grants sourceProvider scope environment terms)
      (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms)) :
    SuccessSim (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.eq left right))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.eq left right)) := by
  have compositesEq : (Noctium.Witness.eraseProgram program).composites = program.composites := rfl
  simp only [evalTerm]
  apply successSim_bind
  · exact termsSafe [left, right]
  · intro values
    exact recordSafe_ofStatePreserving _ (equalityPost_frame program.composites context values)
  · exact termsSim [left, right]
  · intro values
    change SuccessSim (equalityPost program.composites context values)
      (equalityPost (Noctium.Witness.eraseProgram program).composites context values)
    rw [compositesEq]
    exact equalityPost_successSim program.composites context values

private theorem evalTerm_select_successSim_step (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (scope : Nat) (environment : List (String × RuntimeValue))
    (condition yes no : Term)
    (termsSafe : ∀ terms, RecordSafe (evalTerms fuel program context grants sourceProvider scope environment terms))
    (termsSim : ∀ terms, SuccessSim
      (evalTerms fuel program context grants sourceProvider scope environment terms)
      (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms)) :
    SuccessSim (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.select condition yes no))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.select condition yes no)) := by
  simp only [evalTerm]
  apply successSim_bind
  · exact termsSafe [condition, yes, no]
  · intro values
    exact recordSafe_ofStatePreserving _ (selectPost_frame context values)
  · exact termsSim [condition, yes, no]
  · intro values
    change SuccessSim (selectPost context values) (selectPost context values)
    exact selectPost_successSim context values

private theorem poseidonPost_successSim (context : EvalContext) (domain : Nat)
    (values : List RuntimeValue) : SuccessSim (poseidonPost context domain values) (poseidonPost context domain values) := by
  apply successSim_of_frameResultStable
  · exact poseidonPost_frame context domain values
  · exact poseidonPost_resultStable context domain values

private theorem evalTerm_poseidon_successSim_step (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (scope : Nat) (environment : List (String × RuntimeValue))
    (domain : Nat) (left right : Term)
    (termsSafe : ∀ terms, RecordSafe (evalTerms fuel program context grants sourceProvider scope environment terms))
    (termsSim : ∀ terms, SuccessSim
      (evalTerms fuel program context grants sourceProvider scope environment terms)
      (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms)) :
    SuccessSim
      (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.poseidon2 domain left right))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.poseidon2 domain left right)) := by
  simp only [evalTerm]
  apply successSim_bind
  · exact termsSafe [left, right]
  · intro values
    exact recordSafe_ofStatePreserving _ (poseidonPost_frame context domain values)
  · exact termsSim [left, right]
  · intro values
    change SuccessSim (poseidonPost context domain values) (poseidonPost context domain values)
    exact poseidonPost_successSim context domain values

private theorem projectPost_successSim (program : Program) (value : RuntimeValue)
    (projection : Types.Projection) :
    SuccessSim (projectPost program value projection)
      (projectPost (Noctium.Witness.eraseProgram program) value projection) := by
  rw [projectPost_eraseProgram]
  apply successSim_of_frameResultStable
  · exact projectPost_frame program value projection
  · exact projectPost_resultStable program value projection

private theorem evalTerm_project_successSim_step (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (scope : Nat) (environment : List (String × RuntimeValue))
    (value : Term) (projection : Types.Projection)
    (termSafe : RecordSafe (evalTerm fuel program context grants sourceProvider scope environment value))
    (termSim : SuccessSim
      (evalTerm fuel program context grants sourceProvider scope environment value)
      (evalTerm fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment value)) :
    SuccessSim
      (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.project value projection))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.project value projection)) := by
  simp only [evalTerm]
  apply successSim_bind
  · exact termSafe
  · intro result
    exact recordSafe_ofStatePreserving _ (projectPost_frame program result projection)
  · exact termSim
  · intro result
    change SuccessSim (projectPost program result projection)
      (projectPost (Noctium.Witness.eraseProgram program) result projection)
    exact projectPost_successSim program result projection

private theorem indexPost_successSim (program : Program) (values : List RuntimeValue) :
    SuccessSim (indexPost program values)
      (indexPost (Noctium.Witness.eraseProgram program) values) := by
  rw [indexPost_eraseProgram]
  apply successSim_of_frameResultStable
  · exact indexPost_frame program values
  · exact indexPost_resultStable program values

private theorem evalTerm_index_successSim_step (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (scope : Nat) (environment : List (String × RuntimeValue))
    (value index : Term)
    (termsSafe : ∀ terms, RecordSafe (evalTerms fuel program context grants sourceProvider scope environment terms))
    (termsSim : ∀ terms, SuccessSim
      (evalTerms fuel program context grants sourceProvider scope environment terms)
      (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms)) :
    SuccessSim
      (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.index value index))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.index value index)) := by
  simp only [evalTerm]
  apply successSim_bind
  · exact termsSafe [value, index]
  · intro values
    exact recordSafe_ofStatePreserving _ (indexPost_frame program values)
  · exact termsSim [value, index]
  · intro values
    change SuccessSim (indexPost program values)
      (indexPost (Noctium.Witness.eraseProgram program) values)
    exact indexPost_successSim program values

theorem evalTerm_successSim_step (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (termSafe : ∀ scope environment term, RecordSafe
      (evalTerm fuel program context grants sourceProvider scope environment term))
    (termsSafe : ∀ scope environment terms, RecordSafe
      (evalTerms fuel program context grants sourceProvider scope environment terms))
    (termSim : ∀ scope environment term, SuccessSim
      (evalTerm fuel program context grants sourceProvider scope environment term)
      (evalTerm fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment term))
    (termsSim : ∀ scope environment terms, SuccessSim
      (evalTerms fuel program context grants sourceProvider scope environment terms)
      (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms))
    (callSim : ∀ scope environment name arguments, SuccessSim
      (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.call name arguments))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.call name arguments)))
    (compositeSim : ∀ scope environment type leaves, SuccessSim
      (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.composite type leaves))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.composite type leaves))) :
    ∀ scope environment term, SuccessSim
      (evalTerm (fuel + 1) program context grants sourceProvider scope environment term)
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment term) := by
  intro scope environment term
  cases term with
  | unit => exact evalTerm_unit_successSim fuel program context grants sourceProvider replayProvider scope environment
  | native number => exact evalTerm_native_successSim fuel program context grants sourceProvider replayProvider scope number environment
  | bool value => exact evalTerm_bool_successSim fuel program context grants sourceProvider replayProvider scope value environment
  | uint maximum number => exact evalTerm_uint_successSim fuel program context grants sourceProvider replayProvider scope maximum number environment
  | ref name => exact evalTerm_ref_successSim fuel program context grants sourceProvider replayProvider scope environment name
  | binary operation left right =>
      exact evalTerm_binary_successSim_step fuel program context grants sourceProvider replayProvider scope environment
        left right operation (termsSafe scope environment) (termsSim scope environment)
  | ult left right =>
      simp only [evalTerm]
      apply successSim_bind
      · exact termsSafe scope environment [left, right]
      · exact fun values => recordSafe_liftResult (unsignedOrder values)
      · exact termsSim scope environment [left, right]
      · exact fun values => successSim_liftResult (unsignedOrder values)
  | eq left right =>
      exact evalTerm_eq_successSim_step fuel program context grants sourceProvider replayProvider scope environment
        left right (termsSafe scope environment) (termsSim scope environment)
  | cast target value =>
      exact evalTerm_cast_successSim_step fuel program context grants sourceProvider replayProvider scope environment
        value target (termSafe scope environment value) (termSim scope environment value)
  | castNominalUInt target value =>
      simp only [evalTerm]
      apply successSim_bind
      · exact termSafe scope environment value
      · intro _
        exact recordSafe_liftResult _
      · exact termSim scope environment value
      · intro result
        exact successSim_liftResult (castRuntime context (.uint target.maximum) result)
  | castNominalField _ value =>
      simp only [evalTerm]
      apply successSim_bind
      · exact termSafe scope environment value
      · intro _
        exact recordSafe_liftResult _
      · exact termSim scope environment value
      · intro result
        exact successSim_liftResult (castRuntime context .native result)
  | disclose span value =>
      simp only [evalTerm]
      exact termSim scope environment value
  | select condition yes no =>
      exact evalTerm_select_successSim_step fuel program context grants sourceProvider replayProvider scope environment
        condition yes no (termsSafe scope environment) (termsSim scope environment)
  | ite condition yes no =>
      simp only [evalTerm]
      exact successSim_fail _
  | andThen left right =>
      simp only [evalTerm]
      exact successSim_fail _
  | orElse left right =>
      simp only [evalTerm]
      exact successSim_fail _
  | witness name type =>
      simp only [evalTerm]
      exact successSim_fail _
  | witnessCall site name arguments =>
      exact evalTerm_witnessCall_successSim_step fuel program context grants sourceProvider replayProvider
        scope environment site name arguments (termsSafe scope environment) (termsSim scope environment)
  | poseidon2 domain left right =>
      exact evalTerm_poseidon_successSim_step fuel program context grants sourceProvider replayProvider scope environment
        domain left right (termsSafe scope environment) (termsSim scope environment)
  | boolAnd _ _ | boolOr _ _ | boolXor _ _ | curve _ _ | bytes _ _ | bytes32Literal _
  | opaqueBytesEmpty | opaqueStringEmpty | foreignConstant _ _ | bytesAt _ _ =>
      simp only [evalTerm]
      exact successSim_fail _
  | call name arguments => exact callSim scope environment name arguments
  | composite type leaves => exact compositeSim scope environment type leaves
  | project value projection =>
      exact evalTerm_project_successSim_step fuel program context grants sourceProvider replayProvider scope environment
        value projection (termSafe scope environment value) (termSim scope environment value)
  | index value selectedIndex =>
      exact evalTerm_index_successSim_step fuel program context grants sourceProvider replayProvider scope environment
        value selectedIndex (termsSafe scope environment) (termsSim scope environment)
  | effect kind label result =>
      simp only [evalTerm]
      exact successSim_fail _
  | «at» span value =>
      simp only [evalTerm]
      exact termSim scope environment value

theorem evalTerms_successSim_step (fuel : Nat) (program replayProgram : Program)
    (context : EvalContext) (grants : HostGrants)
    (sourceProvider replayProvider : Provider)
    (scope : Nat) (environment : List (String × RuntimeValue))
    (termSafe : ∀ term, RecordSafe
      (evalTerm fuel program context grants sourceProvider scope environment term))
    (termsSafe : ∀ terms, RecordSafe
      (evalTerms fuel program context grants sourceProvider scope environment terms))
    (termSim : ∀ term, SuccessSim
      (evalTerm fuel program context grants sourceProvider scope environment term)
      (evalTerm fuel replayProgram context grants replayProvider scope environment term))
    (termsSim : ∀ terms, SuccessSim
      (evalTerms fuel program context grants sourceProvider scope environment terms)
      (evalTerms fuel replayProgram context grants replayProvider scope environment terms)) :
    ∀ terms, SuccessSim
      (evalTerms (fuel + 1) program context grants sourceProvider scope environment terms)
      (evalTerms (fuel + 1) replayProgram context grants replayProvider scope environment terms) := by
  intro terms
  cases terms with
  | nil =>
    simp only [evalTerms]
    exact successSim_pure []
  | cons term rest =>
    simp only [evalTerms]
    apply successSim_bind
    · exact termSafe term
    · intro value
      exact recordSafe_bind _ _ (termsSafe rest) (fun values => recordSafe_pure (value :: values))
    · exact termSim term
    · intro value
      apply successSim_bind
      · exact termsSafe rest
      · intro values
        exact recordSafe_pure (value :: values)
      · exact termsSim rest
      · intro values
        exact successSim_pure (value :: values)

private theorem compositePost_successSim (program : Program) (context : EvalContext)
    (type : Types.CompositeType) (compiled : Types.CompiledType)
    (values : List RuntimeValue) :
    SuccessSim (compositePost program context type compiled values)
      (compositePost program context type compiled values) := by
  apply resultsStableTogether_of_frames
  · exact compositePost_frame program context type compiled values
  · exact compositePost_frame program context type compiled values
  · exact compositePost_resultsStable program context type compiled values

theorem evalComposite_successSim (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants)
    (sourceProvider replayProvider : Provider)
    (scope : Nat) (environment : List (String × RuntimeValue))
    (type : Types.CompositeType) (leaves : List Term)
    (leavesSafe : RecordSafe
      (evalTerms fuel program context grants sourceProvider scope environment leaves))
    (leavesSim : SuccessSim
      (evalTerms fuel program context grants sourceProvider scope environment leaves)
      (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment leaves)) :
    SuccessSim
      (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.composite type leaves))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program)
        context grants replayProvider scope environment (.composite type leaves)) := by
  have compositesEq : (Noctium.Witness.eraseProgram program).composites = program.composites := rfl
  simp only [evalTerm]
  rw [compositesEq]
  apply successSim_bind
  · exact recordSafe_liftResult _
  · intro compiled
    apply recordSafe_bind
    · exact leavesSafe
    · intro values
      exact recordSafe_ofStatePreserving _
        (compositePost_frame program context type compiled values)
  · exact successSim_liftResult _
  · intro compiled
    apply successSim_bind
    · exact leavesSafe
    · intro values
      exact recordSafe_ofStatePreserving _
        (compositePost_frame program context type compiled values)
    · exact leavesSim
    · intro values
      exact compositePost_successSim program context type compiled values

end Noctium.Witness.Semantics.Internal
