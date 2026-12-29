import Noctium.Witness.Semantics.Evaluator
import Noctium.Witness.Semantics.RecordingRules

namespace Noctium.Witness.Semantics.Internal
open Helpers

private theorem recordSafe_poseidonTail (context : EvalContext) (domain : Nat)
    (leftValue rightValue : RuntimeValue) :
    RecordSafe (do
      let left ← liftResult (castRuntime context .native leftValue)
      let right ← liftResult (castRuntime context .native rightValue)
      let left ← liftResult (runtimeScalar left)
      let right ← liftResult (runtimeScalar right)
      let .native left := left | fail "Poseidon left operand is not Native"
      let .native right := right | fail "Poseidon right operand is not Native"
      if domain >= context.modulus then fail "noncanonical Poseidon domain"
      else
        match context.poseidon2 domain left right with
        | .error message => fail message
        | .ok result =>
            if result < context.modulus then pure (RuntimeValue.scalar (Value.native result))
            else fail "Poseidon oracle returned noncanonical output") := by
  apply recordSafe_bind
  · exact recordSafe_liftResult _
  · intro left
    apply recordSafe_bind
    · exact recordSafe_liftResult _
    · intro right
      apply recordSafe_bind
      · exact recordSafe_liftResult (runtimeScalar left)
      · intro leftScalar
        apply recordSafe_bind
        · exact recordSafe_liftResult (runtimeScalar right)
        · intro rightScalar
          cases leftScalar with
          | native leftNumber =>
              cases rightScalar with
              | native rightNumber =>
                  by_cases hdomain : domain >= context.modulus
                  · simp only [ite_eq_left hdomain]
                    exact recordSafe_fail _
                  · simp only [ite_eq_right hdomain]
                    cases horacle : context.poseidon2 domain leftNumber rightNumber with
                    | error message =>
                        simp only
                        exact recordSafe_fail message
                    | ok result =>
                        simp only
                        by_cases hcanonical : result < context.modulus
                        · simp only [ite_eq_left hcanonical]
                          exact recordSafe_pure _
                        · simp only [ite_eq_right hcanonical]
                          exact recordSafe_fail _
              | bool _ => exact recordSafe_fail _
              | uint _ _ => exact recordSafe_fail _
              | bytes _ _ | opaqueBytes _ | opaqueString _ | jubjubScalar _ | jubjubPoint _ _
              | foreignBase _ _ | foreignScalar _ _ | foreignPoint _ _ | record _ => exact recordSafe_fail _
          | bool _ => exact recordSafe_fail _
          | uint _ _ => exact recordSafe_fail _
          | bytes _ _ | opaqueBytes _ | opaqueString _ | jubjubScalar _ | jubjubPoint _ _
          | foreignBase _ _ | foreignScalar _ _ | foreignPoint _ _ | record _ => exact recordSafe_fail _

private theorem body_recordSafe_step (fuel : Nat)
    (termSafe : ∀ program context grants provider scope environment term,
      RecordSafe (evalTerm fuel program context grants provider scope environment term))
    (bodySafe : ∀ program context grants provider declaration environment body,
      RecordSafe (evalBody fuel program context grants provider declaration environment body)) :
    ∀ program context grants provider declaration environment body,
      RecordSafe (evalBody (fuel + 1) program context grants provider declaration environment body) := by
  intro program context grants provider declaration environment body
  cases body with
  | nil => simp only [evalBody]; exact recordSafe_pure RuntimeValue.unit
  | cons statement rest =>
    cases statement with
    | bind name type term =>
      simp only [evalBody]
      apply recordSafe_bind
      · exact termSafe program context grants provider declaration.id.scope environment term
      · intro value
        apply recordSafe_bind
        · exact recordSafe_liftResult _
        · intro value
          exact bodySafe program context grants provider declaration ((name,value)::environment) rest
    | evaluate term =>
      simp only [evalBody]
      apply recordSafe_bind
      · change RecordSafe ((evalTerm fuel program context grants provider declaration.id.scope environment term) >>= fun _ => pure ())
        exact recordSafe_bind _ _ (termSafe program context grants provider declaration.id.scope environment term)
          (fun _ => recordSafe_pure ())
      · intro _
        exact bodySafe program context grants provider declaration environment rest
    | assert term message =>
      simp only [evalBody]
      apply recordSafe_bind
      · exact termSafe program context grants provider declaration.id.scope environment term
      · intro value
        apply recordSafe_bind
        · exact recordSafe_liftResult _
        · intro value
          cases value with
          | bool selected =>
            cases selected with
            | true => exact bodySafe program context grants provider declaration environment rest
            | false => exact recordSafe_fail _
          | native _ => exact recordSafe_fail _
          | uint _ _ => exact recordSafe_fail _
          | bytes _ _ | opaqueBytes _ | opaqueString _ | jubjubScalar _ | jubjubPoint _ _
          | foreignBase _ _ | foreignScalar _ _ | foreignPoint _ _ | record _ => exact recordSafe_fail _
    | «return» term =>
      cases term with
      | none => simp only [evalBody]; exact recordSafe_liftResult _
      | some term =>
        simp only [evalBody]
        apply recordSafe_bind
        · exact termSafe program context grants provider declaration.id.scope environment term
        · intro value
          exact recordSafe_liftResult _
    | stage capability key type term =>
      simp only [evalBody]
      apply recordSafe_bind
      · exact termSafe program context grants provider declaration.id.scope environment term
      · intro value
        apply recordSafe_bind
        · exact recordSafe_stageCast program context type value
        · intro value
          exact recordSafe_getStageContinue grants capability key value _
            (bodySafe program context grants provider declaration environment rest)
    | branch condition yes no =>
      simp only [evalBody]
      apply recordSafe_bind
      · exact termSafe program context grants provider declaration.id.scope environment condition
      · intro value
        apply recordSafe_bind
        · exact recordSafe_liftResult _
        · intro selected
          exact recordSafe_bind _ _
            (bodySafe program context grants provider declaration environment _)
            (fun _ => bodySafe program context grants provider declaration environment rest)
    | forRange index start stop loopBody =>
      simp only [evalBody]
      exact recordSafe_fail _
    | emitEvent kind payload =>
      simp only [evalBody]
      exact recordSafe_fail _
    | claimShielded kind digest =>
      simp only [evalBody]
      exact recordSafe_fail _
    | claimContractCall address entryPointHash commitment =>
      simp only [evalBody]
      exact recordSafe_fail _
    | readCell state destination ty =>
      simp only [evalBody]
      exact recordSafe_fail _
    | writeCell state ty value =>
      simp only [evalBody]
      exact recordSafe_fail _
    | readMap state destination keyTy valueTy key =>
      simp only [evalBody]
      exact recordSafe_fail _
    | readMember state destination keyTy valueTy key =>
      simp only [evalBody]
      exact recordSafe_fail _
    | writeMap state keyTy valueTy key value =>
      simp only [evalBody]
      exact recordSafe_fail _

set_option maxHeartbeats 1000000 in
theorem evaluator_recordSafe (fuel : Nat) :
    (∀ program context grants provider scope environment term,
      RecordSafe (evalTerm fuel program context grants provider scope environment term)) ∧
    (∀ program context grants provider scope environment terms,
      RecordSafe (evalTerms fuel program context grants provider scope environment terms)) ∧
    (∀ program context grants provider declaration environment body,
      RecordSafe (evalBody fuel program context grants provider declaration environment body)) := by
  induction fuel with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro program context grants provider scope environment term
        simp only [evalTerm]
        exact recordSafe_fail "native witness execution fuel exhausted"
      · intro program context grants provider scope environment terms
        cases terms with
        | nil => simp only [evalTerms]; exact recordSafe_pure []
        | cons term rest => simp only [evalTerms]; exact recordSafe_fail "native witness execution fuel exhausted"
      · intro program context grants provider declaration environment body
        cases body with
        | nil => simp only [evalBody]; exact recordSafe_pure RuntimeValue.unit
        | cons statement rest => simp only [evalBody]; exact recordSafe_fail "native witness execution fuel exhausted"
  | succ fuel ih =>
      refine ⟨?_, ?_, ?_⟩
      · intro program context grants provider scope environment term
        have termSafe : ∀ term, RecordSafe
            (evalTerm fuel program context grants provider scope environment term) :=
          ih.1 program context grants provider scope environment
        have termsSafe : ∀ terms, RecordSafe
            (evalTerms fuel program context grants provider scope environment terms) :=
          ih.2.1 program context grants provider scope environment
        have bodySafe : ∀ declaration environment body, RecordSafe
            (evalBody fuel program context grants provider declaration environment body) :=
          ih.2.2 program context grants provider
        cases term with
        | unit => simp only [evalTerm]; exact recordSafe_pure RuntimeValue.unit
        | native number =>
            simp only [evalTerm]
            by_cases h : number < context.modulus
            · simp only [ite_eq_left h]
              exact recordSafe_pure _
            · simp only [ite_eq_right h]
              exact recordSafe_fail _
        | bool value => simp only [evalTerm]; exact recordSafe_pure _
        | uint maximum number =>
            simp only [evalTerm]
            by_cases h : canonicalScalar context (Value.uint maximum number) = true
            · simp only [ite_eq_left h]
              exact recordSafe_pure _
            · simp only [ite_eq_right h]
              exact recordSafe_fail _
        | ref name =>
            simp only [evalTerm]
            cases hlookup : environment.lookup name with
            | some value => simp only; exact recordSafe_pure value
            | none => simp only; exact recordSafe_fail _
        | binary operation left right =>
            simp only [evalTerm]
            apply recordSafe_bind
            · exact termsSafe [left, right]
            · intro values
              cases hleft : values[0]? with
              | none => simp only; exact recordSafe_fail _
              | some leftValue =>
                  cases hright : values[1]? with
                  | none => simp only; exact recordSafe_fail _
                  | some rightValue =>
                      simp only
                      apply recordSafe_ofStatePreserving
                      state_preserving
        | ult left right =>
            simp only [evalTerm]
            apply recordSafe_bind
            · exact termsSafe [left, right]
            · exact fun values => recordSafe_liftResult (unsignedOrder values)
        | eq left right =>
            simp only [evalTerm]
            apply recordSafe_bind
            · exact termsSafe [left, right]
            · intro values
              exact recordSafe_ofStatePreserving _ (equalityPost_frame program.composites context values)
        | cast target value =>
            simp only [evalTerm]
            apply recordSafe_bind
            · exact termSafe value
            · intro result
              exact recordSafe_liftResult (castRuntime context target result)
        | castNominalUInt target value =>
            simp only [evalTerm]
            apply recordSafe_bind
            · exact termSafe value
            · intro result
              exact recordSafe_liftResult (castRuntime context (.uint target.maximum) result)
        | castNominalField _ value =>
            simp only [evalTerm]
            apply recordSafe_bind
            · exact termSafe value
            · intro result
              exact recordSafe_liftResult (castRuntime context .native result)
        | disclose span value => simp only [evalTerm]; exact termSafe value
        | select condition yes no =>
            simp only [evalTerm]
            apply recordSafe_bind
            · exact termsSafe [condition, yes, no]
            · intro values
              cases hcondition : values[0]? with
              | none => simp only; exact recordSafe_fail _
              | some conditionValue =>
                cases hyes : values[1]? with
                | none => simp only; exact recordSafe_fail _
                | some yesValue =>
                  cases hno : values[2]? with
                  | none => simp only; exact recordSafe_fail _
                  | some noValue =>
                    simp only
                    apply recordSafe_bind
                    · exact recordSafe_liftResult (runtimeScalar conditionValue)
                    · intro conditionScalar
                      cases conditionScalar with
                      | bool selected =>
                          apply recordSafe_ofStatePreserving
                          state_preserving
                      | native _ => exact recordSafe_fail _
                      | uint _ _ => exact recordSafe_fail _
                      | bytes _ _ | opaqueBytes _ | opaqueString _ | jubjubScalar _ | jubjubPoint _ _
                      | foreignBase _ _ | foreignScalar _ _ | foreignPoint _ _ | record _ => exact recordSafe_fail _
        | boolAnd _ _ | boolOr _ _ | boolXor _ _ =>
            simp only [evalTerm]; exact recordSafe_fail _
        | curve _ _ | bytes _ _ | bytes32Literal _ | opaqueBytesEmpty | opaqueStringEmpty
        | foreignConstant _ _ | bytesAt _ _ =>
            simp only [evalTerm]; exact recordSafe_fail _
        | ite _ _ _ => simp only [evalTerm]; exact recordSafe_fail _
        | andThen _ _ => simp only [evalTerm]; exact recordSafe_fail _
        | orElse _ _ => simp only [evalTerm]; exact recordSafe_fail _
        | witness _ _ => simp only [evalTerm]; exact recordSafe_fail _
        | witnessCall site name arguments =>
            simp only [evalTerm]
            apply recordSafe_bind
            · exact termsSafe arguments
            · intro values
              exact recordSafe_executeWitnessCall program context grants provider site name values
        | poseidon2 domain left right =>
            simp only [evalTerm]
            apply recordSafe_bind
            · exact termsSafe [left, right]
            · intro values
              cases hleft : values[0]? with
              | none => simp only; exact recordSafe_fail _
              | some leftValue =>
                cases hright : values[1]? with
                | none => simp only; exact recordSafe_fail _
                | some rightValue =>
                  simp only
                  exact recordSafe_poseidonTail context domain leftValue rightValue
        | call name arguments =>
            simp only [evalTerm]
            apply recordSafe_bind
            · exact termsSafe arguments
            · intro values
              apply recordSafe_bind
              · exact recordSafe_liftResult
                  ((Helpers.resolve program scope name (values.map resultTypeOfRuntime)).mapError (·.message))
              · intro target
                apply recordSafe_bind
                · exact recordSafe_liftResult (helperEnvironment program context target values)
                · intro helperEnv
                  apply recordSafe_bind
                  · exact recordSafe_get
                  · intro state
                    exact recordSafe_withCallPath (state.path ++ [target.id])
                      (evalBody fuel program context grants provider target helperEnv target.body)
                      (bodySafe target helperEnv target.body)
        | composite type leaves =>
            simp only [evalTerm]
            apply recordSafe_bind
            · exact recordSafe_liftResult
                ((Types.compileType program.composites type).mapError (·.message))
            · intro compiled
              apply recordSafe_bind
              · exact termsSafe leaves
              · intro values
                apply recordSafe_ofStatePreserving
                state_preserving
        | project value projection =>
            simp only [evalTerm]
            apply recordSafe_bind
            · exact termSafe value
            · intro aggregate
              cases aggregate with
              | unit => exact recordSafe_fail _
              | scalar _ => exact recordSafe_fail _
              | aggregate type fingerprint leaves =>
                  apply recordSafe_ofStatePreserving
                  state_preserving
        | index value index =>
            simp only [evalTerm]
            apply recordSafe_bind
            · exact termsSafe [value, index]
            · intro values
              cases hvalue : values[0]? with
              | none => simp only; exact recordSafe_fail _
              | some parent =>
                cases hindex : values[1]? with
                | none => simp only; exact recordSafe_fail _
                | some selectedIndex =>
                    simp only
                    cases parent with
                    | unit => exact recordSafe_fail _
                    | scalar _ => exact recordSafe_fail _
                    | aggregate type fingerprint leaves =>
                        cases type with
                        | unit => exact recordSafe_fail _
                        | scalar _ => exact recordSafe_fail _
                        | tuple _ => exact recordSafe_fail _
                        | «structure» _ => exact recordSafe_fail _
                        | vector length element =>
                            apply recordSafe_ofStatePreserving
                            state_preserving
                        | bytes _ => exact recordSafe_fail _
                        | enumeration _ => exact recordSafe_fail _
        | effect _ _ _ => simp only [evalTerm]; exact recordSafe_fail _
        | «at» span value => simp only [evalTerm]; exact termSafe value
      · intro program context grants provider scope environment terms
        have termSafe : ∀ term, RecordSafe
            (evalTerm fuel program context grants provider scope environment term) :=
          ih.1 program context grants provider scope environment
        have termsSafe : ∀ terms, RecordSafe
            (evalTerms fuel program context grants provider scope environment terms) :=
          ih.2.1 program context grants provider scope environment
        have bodySafe : ∀ declaration environment body, RecordSafe
            (evalBody fuel program context grants provider declaration environment body) :=
          ih.2.2 program context grants provider
        cases terms with
        | nil => simp only [evalTerms]; exact recordSafe_pure []
        | cons term rest =>
            simp only [evalTerms]
            apply recordSafe_bind
            · exact termSafe term
            · intro value
              apply recordSafe_bind
              · exact termsSafe rest
              · intro values
                exact recordSafe_pure (value :: values)
      · intro program context grants provider declaration environment body
        exact body_recordSafe_step fuel
          (fun program context grants provider scope environment term =>
            ih.1 program context grants provider scope environment term)
          (fun program context grants provider declaration environment body =>
            ih.2.2 program context grants provider declaration environment body)
          program context grants provider declaration environment body

set_option pp.explicit true in
#print axioms evaluator_recordSafe

set_option pp.explicit true in
#print authorizeSignature

set_option pp.explicit true in
#print executeWitnessCall

end Noctium.Witness.Semantics.Internal
