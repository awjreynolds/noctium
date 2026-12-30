import Noctium.Verification.ScalarAllocationOutputFrame
import Noctium.Verification.ScalarNativeWitnessSteps
import Noctium.Verification.ScalarLowering

namespace Noctium.Verification.ScalarWitnessConstruction

open Lean Backend NativeRelation NativeRelationJson ScalarNormalization ScalarLowering
open ScalarAllocationOutputFrame ScalarInstructionEncoding ScalarWitness

private def lessThan (width : Nat) (left right : String) : StateM Zkir.LowerState String := do
  let output ← Zkir.fresh
  Zkir.emit (.lessThan left right width output)
  pure output

private def lessThanState (state : Zkir.LowerState) (width : Nat) (left right : String) :
    Zkir.LowerState :=
  {state with
    next := state.next + 1
    rows := state.rows.push (.row (.lessThan left right width (freshName state.next)))}

private theorem lessThan_run (state : Zkir.LowerState) (width : Nat) (left right : String) :
    (lessThan width left right).run state =
      (freshName state.next, lessThanState state width left right) := rfl

private theorem lower_ult {m n : Nat} (left : Expr (.uint m)) (right : Expr (.uint n)) :
    Zkir.lowerExpr (.ult left right) = (do
      let leftText ← Zkir.lowerExpr left
      let rightText ← Zkir.lowerExpr right
      lessThan ((max m n).log2 + 1) leftText rightText) := by
  simp only [Zkir.lowerExpr, lessThan]

private theorem reserve_name (hash : Hash) (witness : NativeRelation.Assignment)
    (state : Zkir.LowerState) (value : Scalar) (meaning : LowerStateMeaning hash witness state) :
    LowerStateMeaning hash (assign witness (freshName state.next) value)
      {state with next := state.next + 1} := by
  refine ⟨meaning.decoded, ?_, ?_, ?_, meaning.cacheTrace⟩
  · intro instructions decoded instruction member
    exact (Instruction.Holds.assign_frame hash witness _ value instruction
      (Instruction.independent_of_scope state.next instruction
        (meaning.scope instructions decoded instruction member))).mpr
      (meaning.holds instructions decoded instruction member)
  · intro instructions decoded instruction member name inside
    exact InScope.mono (Nat.le_succ _) (meaning.scope instructions decoded instruction member name inside)
  · intro name text member
    exact TextScope.mono (Nat.le_succ _) (meaning.aliases name text member)

private theorem lessThan_step (hash : Hash) (inputs witness : NativeRelation.Assignment)
    (state : Zkir.LowerState) (width : Nat) (left right : String) (leftTerm rightTerm : Native.Term)
    (positive : 0 < width) (bounded : width ≤ ScalarPolicy.maxBits)
    (stateMeaning : LowerStateMeaning hash witness state)
    (leftMeaning : OperandMeaning hash inputs witness left leftTerm)
    (rightMeaning : OperandMeaning hash inputs witness right rightTerm)
    (leftRange : ∀ value, interpret hash inputs leftTerm = some value → value.val < 2 ^ width)
    (rightRange : ∀ value, interpret hash inputs rightTerm = some value → value.val < 2 ^ width)
    (leftScope : TextScope state.next left) (rightScope : TextScope state.next right)
    (budget : ((lessThan width left right).run state).2.next ≤
      Native.maxInstructions * Native.maxVectorLength) :
    Nonempty (NativeStepResult hash inputs witness state (lessThan width left right)
      (.binary s!"less_than:{width}" leftTerm rightTerm)) := by
  rcases leftMeaning with ⟨leftOperand, leftDecoded, leftValue⟩
  rcases rightMeaning with ⟨rightOperand, rightDecoded, rightValue⟩
  have leftNames := TextScope.identifiers leftScope leftDecoded
  have rightNames := TextScope.identifiers rightScope rightDecoded
  have counter : state.next + 1 ≤ Native.maxInstructions * Native.maxVectorLength := budget
  have valid : validIdentifier (freshName state.next) = true :=
    generatedIdentifier_fits_output_capacity state.next (by omega)
  let value := bit (decide ((leftOperand.read witness).val < (rightOperand.read witness).val))
  have names : ∀ name ∈ operandIdentifiers leftOperand ++ operandIdentifiers rightOperand ++
      [freshName state.next], InScope (state.next + 1) name := by
    intro name member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with (member | member) | rfl
    · exact InScope.mono (Nat.le_succ _) (leftNames name member)
    · exact InScope.mono (Nat.le_succ _) (rightNames name member)
    · exact Or.inr ⟨state.next, Nat.lt_succ_self _, rfl⟩
  exact ⟨{
    text := freshName state.next
    finalState := lessThanState state width left right
    finalWitness := assign witness (freshName state.next) value
    run := lessThan_run state width left right
    operandMeaning := ⟨.reference (freshName state.next),
      (OperandEncoding.reference _ valid).decode, by
        rw [interpret_lessThan, leftValue, rightValue]
        change some value = some (assign witness (freshName state.next) value (freshName state.next))
        rw [assign_same]⟩
    textScope := ⟨.reference (freshName state.next),
      (OperandEncoding.reference _ valid).decode, by
        intro name member
        have equal : name = freshName state.next := by
          simpa only [operandIdentifiers, List.mem_singleton] using member
        exact equal ▸ Or.inr ⟨state.next, Nat.lt_succ_self _, rfl⟩⟩
    stateMeaning := LowerStateMeaning.append hash _ _
      (reserve_name hash witness state value stateMeaning) _
      (.lessThan leftOperand rightOperand width (freshName state.next))
      (decode_lessThan_instruction width leftDecoded rightDecoded valid positive bounded)
      (lessThan_output_holds hash witness (freshName state.next) leftOperand rightOperand width
        (Operand.independent_of_scope state.next leftOperand leftNames)
        (Operand.independent_of_scope state.next rightOperand rightNames)
        (leftRange _ leftValue) (rightRange _ rightValue))
      names
    budget := counter
    aliasesPreserved := rfl
    frame := by
      intro name inScope
      apply assign_other
      intro equal
      exact fresh_not_inScope state.next (equal ▸ inScope)
  }⟩

private theorem comparison_width {maximum : Nat} (admitted : maximum ≤ ScalarPolicy.maxUint) :
    maximum.log2 + 1 ≤ ScalarPolicy.maxBits := by
  by_cases isZero : maximum = 0
  · subst maximum
    decide
  · exact (ScalarRangeLowering.unsigned_width maximum isZero admitted).2.1

private theorem represented_range {hash : Hash} {inputs : NativeRelation.Assignment}
    {maximum limit value : Nat} {normalized : Native.Normalized}
    (represents : Represents hash inputs (.uint maximum) normalized value)
    (within : maximum ≤ limit) :
    ∀ found, interpret hash inputs normalized.term = some found →
      found.val < 2 ^ (limit.log2 + 1) := by
  intro found same
  have equal : some found = some (scalar value) := same.symm.trans represents.2.2
  cases equal
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _)
    (Nat.le_trans represents.1.2.2 within)) Nat.lt_log2_self

theorem complete_ult {m n : Nat} (left : Expr (.uint m)) (right : Expr (.uint n))
    (leftAdmitted : ScalarExpression left) (rightAdmitted : ScalarExpression right)
    (completeLeft : ExprComplete left) (completeRight : ExprComplete right) :
    ExprComplete (.ult left right) := by
  intro ctx hash implementation inputs witness state normalAliases values types result
    valid success aliasAgreement lowerAliasAgreement lowerStateMeaning budget
  let width := (max m n).log2 + 1
  have validChildren : (do
      Ty.bool.validate Capabilities.crypto
      left.validate Capabilities.crypto types
      right.validate Capabilities.crypto types) = .ok () := by
    simpa [Expr.validate, Capabilities.crypto] using valid
  obtain ⟨_, _, validChildren⟩ := ScalarValidationMeaning.bind_ok.mp validChildren
  obtain ⟨_, leftValid, rightValid⟩ := ScalarValidationMeaning.bind_ok.mp validChildren
  obtain ⟨leftValue, rightValue, leftEval, rightEval⟩ :
      ∃ a b, left.eval ctx values = .ok a ∧ right.eval ctx values = .ok b := by
    cases evaluatedLeft : left.eval ctx values with
    | error message => simp [Expr.eval, evaluatedLeft, Bind.bind, Except.bind] at success
    | ok leftValue =>
      cases evaluatedRight : right.eval ctx values with
      | error message =>
        simp [Expr.eval, evaluatedLeft, evaluatedRight, Bind.bind, Except.bind] at success
      | ok rightValue => exact ⟨leftValue, rightValue, rfl, rfl⟩
  have leftFrame := lowerExpr_admitted_preservesOutputCapacityFrame left leftAdmitted
  have rightFrame := lowerExpr_admitted_preservesOutputCapacityFrame right rightAdmitted
  have grows (leftText rightText : String) (before : Zkir.LowerState) :
      before.next ≤ ((lessThan width leftText rightText).run before).2.next := Nat.le_succ _
  rw [lower_ult left right, StateT.run_bind] at budget
  change ((do
    let rightText ← Zkir.lowerExpr right
    lessThan width ((Zkir.lowerExpr left).run state).1 rightText).run
      ((Zkir.lowerExpr left).run state).2).2.next ≤ _ at budget
  rw [StateT.run_bind] at budget
  have leftBudget : ((Zkir.lowerExpr left).run state).2.next ≤
      Native.maxInstructions * Native.maxVectorLength :=
    Nat.le_trans (rightFrame _).next (Nat.le_trans (grows _ _ _) budget)
  obtain ⟨first⟩ := completeLeft ctx hash implementation inputs witness state normalAliases values
    types leftValue leftValid leftEval aliasAgreement lowerAliasAgreement lowerStateMeaning leftBudget
  rw [first.run] at budget
  have rightBudget : ((Zkir.lowerExpr right).run first.finalState).2.next ≤
      Native.maxInstructions * Native.maxVectorLength := Nat.le_trans (grows _ _ _) budget
  obtain ⟨second⟩ := completeRight ctx hash implementation inputs first.finalWitness first.finalState
    normalAliases values types rightValue rightValid rightEval aliasAgreement first.aliasAgreement
    first.stateMeaning rightBudget
  rw [second.run] at budget
  have beforeSecond : state.next ≤ first.finalState.next := by
    simpa only [first.run] using (leftFrame state).next
  have beforeSuffix : first.finalState.next ≤ second.finalState.next := by
    simpa only [second.run] using (rightFrame first.finalState).next
  have leftBound : m ≤ ScalarPolicy.maxUint :=
    first.represents.1.2.1
  have rightBound : n ≤ ScalarPolicy.maxUint :=
    second.represents.1.2.1
  obtain ⟨emitted⟩ := lessThan_step hash inputs second.finalWitness second.finalState width
    first.text second.text first.normalized.term second.normalized.term (Nat.succ_pos _)
    (comparison_width (Nat.max_le.mpr ⟨leftBound, rightBound⟩)) second.stateMeaning
    (OperandMeaning.of_frame hash inputs first.finalWitness second.finalWitness
      first.finalState.next first.text first.normalized.term first.operandMeaning
      first.textScope second.frame)
    second.operandMeaning (represented_range first.represents (Nat.le_max_left m n))
    (represented_range second.represents (Nat.le_max_right m n))
    (TextScope.mono beforeSuffix first.textScope) second.textScope budget
  let term : Native.Term :=
    .binary s!"less_than:{width}" first.normalized.term second.normalized.term
  let normalized : Native.Normalized := {
    term := term
    bounds := first.normalized.bounds ++ second.normalized.bounds ++ [(term, 1)]
    assertions := first.normalized.assertions ++ second.normalized.assertions
  }
  have normalization : Native.normalize normalAliases (.ult left right) = .ok normalized := by
    simp only [Native.normalize, first.normalization, second.normalization, Bind.bind,
      Except.bind, Native.arithmetic_eq, Native.requireSourceType_eq]
    rfl
  obtain ⟨actual, actualNormalization, represents⟩ := normalize_success ctx hash
    implementation inputs normalAliases values aliasAgreement (.ult left right)
    (.ult left right leftAdmitted rightAdmitted) result success
  rw [normalization] at actualNormalization
  cases actualNormalization
  have secondAliases : second.finalState.aliases = state.aliases := by
    rw [second.aliasesPreserved, first.aliasesPreserved]
  have aliasesPreserved : emitted.finalState.aliases = state.aliases := by
    rw [emitted.aliasesPreserved, secondAliases]
  exact ⟨{
    text := emitted.text
    finalState := emitted.finalState
    finalWitness := emitted.finalWitness
    normalized := normalized
    run := by
      rw [lower_ult left right, StateT.run_bind, first.run]
      change ((do
        let rightText ← Zkir.lowerExpr right
        lessThan width first.text rightText).run first.finalState) = _
      rw [StateT.run_bind, second.run]
      exact emitted.run
    normalization := normalization
    represents := represents
    operandMeaning := emitted.operandMeaning
    textScope := emitted.textScope
    stateMeaning := emitted.stateMeaning
    budget := emitted.budget
    aliasAgreement := by
      rw [aliasesPreserved, ← secondAliases]
      exact LowerAliasAgreement.of_frame hash inputs second.finalWitness emitted.finalWitness
        second.finalState.next normalAliases second.finalState.aliases values second.aliasAgreement
        second.stateMeaning.aliases emitted.frame
    aliasesPreserved := aliasesPreserved
    frame := by
      intro name inScope
      have leftScope : InScope first.finalState.next name := InScope.mono beforeSecond inScope
      exact (emitted.frame name (InScope.mono beforeSuffix leftScope)).trans
        ((second.frame name leftScope).trans (first.frame name inScope))
  }⟩

end Noctium.Verification.ScalarWitnessConstruction
