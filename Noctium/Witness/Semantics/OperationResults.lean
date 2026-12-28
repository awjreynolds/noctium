import Noctium.Witness.Semantics.SuccessfulReplay.Relation

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal

def ResultStable {α : Type} (computation : MachineM α) : Prop :=
  ∀ left right, (computation left).1 = (computation right).1

def ResultsStableTogether {α : Type} (left right : MachineM α) : Prop :=
  ∀ leftState rightState, (left leftState).1 = (right rightState).1

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers

theorem resultsStableTogether_of_frames {α : Type}
    (left right : MachineM α) (leftFrame : StatePreserving left)
    (rightFrame : StatePreserving right)
    (stable : ResultsStableTogether left right) : SuccessSim left right := by
  intro source replay value sourceFinal frozen relation sourceRun _
  have sourceFinalEq : sourceFinal = source := by
    have h := congrArg Prod.snd sourceRun
    simpa [leftFrame source] using h.symm
  subst sourceFinal
  have resultEq := stable source replay
  have replayResult : (right replay).1 = .ok value := by
    simpa [sourceRun] using resultEq.symm
  refine ⟨replay, ?_, relation, rfl, rfl⟩
  exact Prod.ext replayResult (rightFrame replay)

private theorem resultStable_bind {α β : Type} (first : MachineM α)
    (next : α → MachineM β) (firstStable : ResultStable first)
    (nextStable : ∀ value, ResultStable (next value)) :
    ResultStable (first >>= next) := by
  intro left right
  cases leftRun : first left with
  | mk leftResult leftState =>
    cases rightRun : first right with
    | mk rightResult rightState =>
      have resultEq : leftResult = rightResult := by
        have h := firstStable left right
        simpa [leftRun, rightRun] using h
      subst rightResult
      cases leftResult with
      | error message => simp [Bind.bind, leftRun, rightRun]
      | ok value =>
        have h := nextStable value leftState rightState
        simpa [machineMMonad, Monad.toBind, Bind.bind, leftRun, rightRun] using h

@[simp] private theorem resultStable_pure {α : Type} (value : α) :
    ResultStable (pure value : MachineM α) := by intro _ _; rfl

@[simp] private theorem resultStable_fail {α : Type} (message : String) :
    ResultStable (fail message : MachineM α) := by intro _ _; rfl

@[simp] private theorem resultStable_liftResult {α : Type} (result : Except String α) :
    ResultStable (liftResult result) := by intro _ _; rfl

private theorem resultStable_if {α : Type} (condition : Bool)
    (yes no : MachineM α) (hy : ResultStable yes) (hn : ResultStable no) :
    ResultStable (if condition then yes else no) := by
  cases condition <;> simp [hy, hn]

private theorem resultStable_ite {α : Type} (condition : Prop) [Decidable condition]
    (yes no : MachineM α) (hy : ResultStable yes) (hn : ResultStable no) :
    ResultStable (if condition then yes else no) := by
  by_cases h : condition <;> simp [h, hy, hn]

private theorem resultStable_exceptMatch {α β : Type} (result : Except String α)
    (onError : String → MachineM β) (onOk : α → MachineM β)
    (herror : ∀ message, ResultStable (onError message))
    (hok : ∀ value, ResultStable (onOk value)) :
    ResultStable (match result with
      | .error message => onError message
      | .ok value => onOk value) := by
  cases result with
  | error message => exact herror message
  | ok value => exact hok value

private theorem resultStable_optionMatch {α β : Type} (result : Option α)
    (onNone : MachineM β) (onSome : α → MachineM β)
    (hnone : ResultStable onNone) (hsome : ∀ value, ResultStable (onSome value)) :
    ResultStable (match result with
      | none => onNone
      | some value => onSome value) := by
  cases result with
  | none => exact hnone
  | some value => exact hsome value

end Noctium.Witness.Semantics.Internal

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal

macro "result_stable" : tactic => `(tactic|
  repeat' first
  | assumption
  | rfl
  | exact resultStable_pure _
  | exact resultStable_fail _
  | exact resultStable_liftResult _
  | apply resultStable_bind
  | apply resultStable_if
  | apply resultStable_ite
  | apply resultStable_exceptMatch
  | apply resultStable_optionMatch
  | intro _
  | split
  | simp [fail, liftResult, machineMMonad, runtimeScalarOfPolicy])

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers

def binaryPost (context : EvalContext) (operation : ScalarPolicy.Binary)
    (values : List RuntimeValue) : MachineM RuntimeValue := do
  let some left := values[0]? | fail "binary left operand missing"
  let some right := values[1]? | fail "binary right operand missing"
  let left ← liftResult (runtimeScalar left)
  let right ← liftResult (runtimeScalar right)
  let left ← liftResult (scalarPolicyValue left)
  let right ← liftResult (scalarPolicyValue right)
  let result ← liftResult (ScalarPolicy.evaluate operation left right)
  let value := runtimeScalarOfPolicy result
  match value with
  | .scalar scalar =>
      if canonicalScalar context scalar then pure value else fail "noncanonical arithmetic result"
  | _ => fail "invalid arithmetic result"

theorem binaryPost_frame (context : EvalContext) (operation : ScalarPolicy.Binary)
    (values : List RuntimeValue) : StatePreserving (binaryPost context operation values) := by
  intro state
  unfold binaryPost
  cases hleft : values[0]? with
  | none => simp [fail]
  | some left =>
    cases hright : values[1]? with
    | none => simp [fail]
    | some right =>
      simp only
      state_preserving
      all_goals
        split
        · exact statePreserving_fail _
        · apply statePreserving_ite
          · exact statePreserving_pure _
          · exact statePreserving_fail _

theorem binaryPost_stable (context : EvalContext) (operation : ScalarPolicy.Binary)
    (values : List RuntimeValue) : ResultStable (binaryPost context operation values) := by
  intro leftState rightState
  unfold binaryPost
  cases hleft : values[0]? with
  | none => simp [fail]
  | some left =>
    cases hright : values[1]? with
    | none => simp [fail]
    | some right =>
      simp only
      result_stable
      all_goals
        split
        · exact resultStable_fail _
        · apply resultStable_ite
          · exact resultStable_pure _
          · exact resultStable_fail _

theorem equalityPost_resultStable (composites : Types.CompositeEnv) (context : EvalContext)
    (values : List RuntimeValue) : ResultStable (equalityPost composites context values) := by
  intro left right
  unfold equalityPost
  cases hleft : values[0]? with
  | none => simp [fail]
  | some left =>
    cases hright : values[1]? with
    | none => simp [fail]
    | some right =>
      simp only
      result_stable

def selectPost (context : EvalContext) (values : List RuntimeValue) : MachineM RuntimeValue := do
  let some condition := values[0]? | fail "selection condition missing"
  let some yes := values[1]? | fail "selection true value missing"
  let some no := values[2]? | fail "selection false value missing"
  let condition ← liftResult (runtimeScalar condition)
  let .bool selected := condition | fail "selection condition is not Bool"
  let yesType := (runtimeTy yes).getD .native
  let noType := (runtimeTy no).getD .native
  let resultType ← liftResult (commonScalarType yesType noType)
  let yes ← liftResult (castRuntime context resultType yes)
  let no ← liftResult (castRuntime context resultType no)
  pure (if selected then yes else no)

theorem selectPost_frame (context : EvalContext) (values : List RuntimeValue) :
    StatePreserving (selectPost context values) := by
  intro state
  unfold selectPost
  cases hcondition : values[0]? with
  | none => simp [fail]
  | some condition =>
    cases hy : values[1]? with
    | none => simp [fail]
    | some yes =>
      cases hn : values[2]? with
      | none => simp [fail]
      | some no =>
        simp only
        state_preserving

theorem selectPost_resultStable (context : EvalContext) (values : List RuntimeValue) :
    ResultStable (selectPost context values) := by
  intro left right
  unfold selectPost
  cases hcondition : values[0]? with
  | none => simp [fail]
  | some condition =>
    cases hy : values[1]? with
    | none => simp [fail]
    | some yes =>
      cases hn : values[2]? with
      | none => simp [fail]
      | some no =>
        simp only
        result_stable

private def poseidonFinish (context : EvalContext) (domain left right : Nat) : MachineM RuntimeValue :=
  if domain >= context.modulus then fail "noncanonical Poseidon domain"
  else
    match context.poseidon2 domain left right with
    | .error message => fail message
    | .ok result =>
        if result < context.modulus then pure (.scalar (.native result))
        else fail "Poseidon oracle returned noncanonical output"

private theorem poseidonFinish_frame (context : EvalContext) (domain left right : Nat) :
    StatePreserving (poseidonFinish context domain left right) := by
  intro state
  by_cases hdomain : domain >= context.modulus
  · simp [poseidonFinish, hdomain, fail]
  · cases horacle : context.poseidon2 domain left right with
    | error message => simp [poseidonFinish, hdomain, horacle, fail]
    | ok result =>
        by_cases hresult : result < context.modulus
        · simp [poseidonFinish, hdomain, horacle, hresult, Pure.pure]
        · simp [poseidonFinish, hdomain, horacle, hresult, fail]

private theorem poseidonFinish_resultStable (context : EvalContext) (domain left right : Nat) :
    ResultStable (poseidonFinish context domain left right) := by
  intro leftState rightState
  by_cases hdomain : domain >= context.modulus
  · simp [poseidonFinish, hdomain, fail]
  · cases horacle : context.poseidon2 domain left right with
    | error message => simp [poseidonFinish, hdomain, horacle, fail]
    | ok result =>
        by_cases hresult : result < context.modulus
        · simp [poseidonFinish, hdomain, horacle, hresult, Pure.pure]
        · simp [poseidonFinish, hdomain, horacle, hresult, fail]

def poseidonPost (context : EvalContext) (domain : Nat)
    (values : List RuntimeValue) : MachineM RuntimeValue := do
  let some left := values[0]? | fail "Poseidon left operand missing"
  let some right := values[1]? | fail "Poseidon right operand missing"
  let left ← liftResult (castRuntime context .native left)
  let right ← liftResult (castRuntime context .native right)
  let left ← liftResult (runtimeScalar left)
  let right ← liftResult (runtimeScalar right)
  let .native left := left | fail "Poseidon left operand is not Native"
  let .native right := right | fail "Poseidon right operand is not Native"
  poseidonFinish context domain left right

theorem poseidonPost_frame (context : EvalContext) (domain : Nat)
    (values : List RuntimeValue) : StatePreserving (poseidonPost context domain values) := by
  intro state
  unfold poseidonPost
  cases hleft : values[0]? with
  | none => simp [fail]
  | some left =>
    cases hright : values[1]? with
    | none => simp [fail]
    | some right =>
      simp only
      apply statePreserving_bind
      · exact statePreserving_liftResult _
      · intro leftCast
        apply statePreserving_bind
        · exact statePreserving_liftResult _
        · intro rightCast
          apply statePreserving_bind
          · exact statePreserving_liftResult _
          · intro leftScalar
            apply statePreserving_bind
            · exact statePreserving_liftResult _
            · intro rightScalar
              cases leftScalar with
              | native leftNumber =>
                  cases rightScalar with
                  | native rightNumber => exact poseidonFinish_frame context domain leftNumber rightNumber
                  | bool _ => exact statePreserving_fail _
                  | uint _ _ => exact statePreserving_fail _
                  | bytes _ _ | opaqueBytes _ | opaqueString _ | jubjubScalar _ | jubjubPoint _ _
                  | foreignBase _ _ | foreignScalar _ _ | foreignPoint _ _ | record _ => exact statePreserving_fail _
              | bool _ => exact statePreserving_fail _
              | uint _ _ => exact statePreserving_fail _
              | bytes _ _ | opaqueBytes _ | opaqueString _ | jubjubScalar _ | jubjubPoint _ _
              | foreignBase _ _ | foreignScalar _ _ | foreignPoint _ _ | record _ => exact statePreserving_fail _

theorem poseidonPost_resultStable (context : EvalContext) (domain : Nat)
    (values : List RuntimeValue) : ResultStable (poseidonPost context domain values) := by
  intro leftState rightState
  unfold poseidonPost
  cases hleft : values[0]? with
  | none => simp [fail]
  | some left =>
    cases hright : values[1]? with
    | none => simp [fail]
    | some right =>
      simp only
      apply resultStable_bind
      · exact resultStable_liftResult _
      · intro leftCast
        apply resultStable_bind
        · exact resultStable_liftResult _
        · intro rightCast
          apply resultStable_bind
          · exact resultStable_liftResult _
          · intro leftScalar
            apply resultStable_bind
            · exact resultStable_liftResult _
            · intro rightScalar
              cases leftScalar with
              | native leftNumber =>
                  cases rightScalar with
                  | native rightNumber => exact poseidonFinish_resultStable context domain leftNumber rightNumber
                  | bool _ => exact resultStable_fail _
                  | uint _ _ => exact resultStable_fail _
                  | bytes _ _ | opaqueBytes _ | opaqueString _ | jubjubScalar _ | jubjubPoint _ _
                  | foreignBase _ _ | foreignScalar _ _ | foreignPoint _ _ | record _ => exact resultStable_fail _
              | bool _ => exact resultStable_fail _
              | uint _ _ => exact resultStable_fail _
              | bytes _ _ | opaqueBytes _ | opaqueString _ | jubjubScalar _ | jubjubPoint _ _
              | foreignBase _ _ | foreignScalar _ _ | foreignPoint _ _ | record _ => exact resultStable_fail _

def projectPost (program : Program) (value : RuntimeValue)
    (projection : Types.Projection) : MachineM RuntimeValue := do
  let .aggregate type _ leaves := value | fail "aggregate projection requires a checked value"
  let (compiled, _) ← liftResult (aggregateLeaves program type value)
  let typed ← liftResult ((Types.unflattenChecked compiled leaves).mapError id)
  let selected ← liftResult ((Types.project compiled typed projection).mapError id)
  pure (fromSomeTypedValue selected)

theorem projectPost_frame (program : Program) (value : RuntimeValue)
    (projection : Types.Projection) : StatePreserving (projectPost program value projection) := by
  intro state
  cases value with
  | unit => simp [projectPost, fail]
  | scalar scalar => simp [projectPost, fail]
  | aggregate type fingerprint leaves =>
      unfold projectPost
      state_preserving

theorem projectPost_resultStable (program : Program) (value : RuntimeValue)
    (projection : Types.Projection) : ResultStable (projectPost program value projection) := by
  intro leftState rightState
  cases value with
  | unit => simp [projectPost, fail]
  | scalar scalar => simp [projectPost, fail]
  | aggregate type fingerprint leaves =>
      unfold projectPost
      result_stable

def indexPost (program : Program) (values : List RuntimeValue) : MachineM RuntimeValue := do
  let some parent := values[0]? | fail "aggregate index base missing"
  let some selectedIndex := values[1]? | fail "aggregate index expression missing"
  let .aggregate type _ leaves := parent | fail "dynamic index base is not an aggregate"
  let .vector length _ := type | fail "dynamic index base is not a fixed vector"
  let index ← liftResult (runtimeScalar selectedIndex)
  let position ← liftResult (scalarNumber index)
  if position >= length then fail "aggregate vector index out of bounds"
  else
    let (compiled, _) ← liftResult (aggregateLeaves program type parent)
    let typed ← liftResult ((Types.unflattenChecked compiled leaves).mapError id)
    let selected ← liftResult ((Types.project compiled typed (.vectorIndex position)).mapError id)
    pure (fromSomeTypedValue selected)

theorem indexPost_frame (program : Program) (values : List RuntimeValue) :
    StatePreserving (indexPost program values) := by
  intro state
  unfold indexPost
  cases hparent : values[0]? with
  | none => simp [fail]
  | some parent =>
    cases hindex : values[1]? with
    | none => simp [fail]
    | some selectedIndex =>
      cases parent with
      | unit => simp [fail]
      | scalar scalar => simp [fail]
      | aggregate type fingerprint leaves =>
        cases type with
        | unit => simp [fail]
        | scalar ty => simp [fail]
        | tuple items => simp [fail]
        | «structure» id => simp [fail]
        | enumeration id => simp [fail]
        | bytes length => simp [fail]
        | vector length element =>
          simp only
          state_preserving

theorem indexPost_resultStable (program : Program) (values : List RuntimeValue) :
    ResultStable (indexPost program values) := by
  intro leftState rightState
  unfold indexPost
  cases hparent : values[0]? with
  | none => simp [fail]
  | some parent =>
    cases hindex : values[1]? with
    | none => simp [fail]
    | some selectedIndex =>
      cases parent with
      | unit => simp [fail]
      | scalar scalar => simp [fail]
      | aggregate type fingerprint leaves =>
        cases type with
        | unit => simp [fail]
        | scalar ty => simp [fail]
        | tuple items => simp [fail]
        | «structure» id => simp [fail]
        | enumeration id => simp [fail]
        | bytes length => simp [fail]
        | vector length element =>
          simp only
          result_stable

private theorem resultStable_listForIn {α β : Type}
    (values : List α) (initial : β) (step : α → β → MachineM (ForInStep β))
    (stepStable : ∀ value accumulator, ResultStable (step value accumulator)) :
    ResultStable (forIn values initial step) := by
  induction values generalizing initial with
  | nil => simp only [List.forIn_nil]; exact resultStable_pure initial
  | cons head tail ih =>
      simp only [List.forIn_cons]
      apply resultStable_bind
      · exact stepStable head initial
      · intro result
        cases result with
        | done final => exact resultStable_pure final
        | yield next => exact ih next

def compositePost (program : Program) (context : EvalContext)
    (type : Types.CompositeType) (compiled : Types.CompiledType)
    (values : List RuntimeValue) : MachineM RuntimeValue := do
  let expected := Helpers.sourceLeafTypes compiled.checked.value
  unless values.length == expected.length do fail "composite source leaf count mismatch"
  let mut numbers := []
  for (expectedTy, value) in expected.zip values do
    let value ← liftResult (castRuntime context expectedTy value)
    let value ← liftResult (runtimeScalar value)
    let number ← liftResult (scalarNumber value)
    numbers := numbers ++ [number]
  liftResult (makeAggregateRuntime program type numbers)

theorem compositePost_frame (program : Program) (context : EvalContext)
    (type : Types.CompositeType) (compiled : Types.CompiledType)
    (values : List RuntimeValue) : StatePreserving (compositePost program context type compiled values) := by
  intro state
  unfold compositePost
  state_preserving

theorem compositePost_resultsStable (program : Program) (context : EvalContext)
    (type : Types.CompositeType) (compiled : Types.CompiledType)
    (values : List RuntimeValue) :
    ResultsStableTogether (compositePost program context type compiled values)
      (compositePost program context type compiled values) := by
  change ResultStable (compositePost program context type compiled values)
  unfold compositePost
  apply resultStable_ite
  · apply resultStable_bind
    · apply resultStable_listForIn
      intro pair numbers
      cases pair with
      | mk expectedTy value => result_stable
    · intro numbers
      exact resultStable_liftResult _
  · exact resultStable_fail _

end Noctium.Witness.Semantics.Internal
