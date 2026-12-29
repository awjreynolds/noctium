import proofs.ConfidentialTokenMintProcessorStepSound

/-! Generic executable segment facts for the pinned mint processor. This
module keeps row execution, final assignments, and public tapes separate. -/

namespace OpenZeppelinPort.ConfidentialTokenMintProcessorRun

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintNativeSupply ConfidentialTokenMintProcessorScalar
open ConfidentialTokenMintProcessorTyped

def ScalarExtends (before after : ScalarState) : Prop :=
  ∀ name value, before.memory name = some value → after.memory name = some value

theorem scalar_extends_refl (s : ScalarState) : ScalarExtends s s := by
  intro name value found
  exact found

theorem scalar_extends_trans {a b c : ScalarState}
    (ab : ScalarExtends a b) (bc : ScalarExtends b c) : ScalarExtends a c := by
  intro name value found
  exact bc name value (ab name value found)

theorem put_extends {s next : ScalarState} {name : String} {value : Scalar}
    (accepted : put s name value = some next) : ScalarExtends s next := by
  obtain ⟨fresh, _, frame⟩ := put_preserves_existing accepted
  intro other old found
  by_cases same : other = name
  · subst other
    rw [fresh] at found
    cases found
  · rw [frame other same]
    exact found

theorem put_preserves_groups {s next : ScalarState} {name : String} {value : Scalar}
    (accepted : put s name value = some next) : next.groups = s.groups := by
  cases h : s.memory name with
  | some _ => simp [put, h] at accepted
  | none =>
    simp [put, h] at accepted
    cases accepted
    rfl

def assignment (s : ScalarState) : Assignment :=
  fun name => (s.memory name).getD zero

def scalarWitness (s : ScalarState) : Witness :=
  { native := assignment s,
    point := fun _ => (0, 0),
    exponent := fun _ => ⟨0, by decide⟩,
    digest := fun _ => [] }

theorem assigned_stable {s next : ScalarState} (hExt : ScalarExtends s next)
    {name : String} {value : Scalar} (stored : s.memory name = some value) :
    assignment next name = value := by
  simp [assignment, hExt name value stored]

theorem operand_stable {s next : ScalarState} (hExt : ScalarExtends s next)
    {operand : Operand} {value : Scalar} (hRead : readOperand s operand = some value) :
    operand.read (assignment next) = value := by
  cases operand with
  | immediate literal =>
    simp [readOperand] at hRead
    cases hRead
    rfl
  | reference name =>
    exact assigned_stable hExt hRead

theorem readMany_stable {s next : ScalarState} (hExt : ScalarExtends s next)
    {operands : List Operand} {values : List Scalar}
    (accepted : readMany s operands = some values) :
    operands.map (·.read (assignment next)) = values := by
  induction operands generalizing values with
  | nil =>
    simp [readMany] at accepted
    cases accepted
    rfl
  | cons operand rest ih =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨value, hRead, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨remaining, readRest, result⟩
    cases result
    simp [operand_stable hExt hRead, ih readRest]

theorem put_output {s next : ScalarState} {name : String} {value : Scalar}
    (accepted : put s name value = some next) : assignment next name = value := by
  obtain ⟨_, stored, _⟩ := put_preserves_existing accepted
  simp [assignment, stored]

theorem add_extends {s next : ScalarState} {a b : Operand} {dst : String}
    (accepted : step s (.scalar (.add a b dst)) = some next) :
    ScalarExtends s next := by
  simp only [step, bind, Option.bind_eq_some_iff] at accepted
  rcases accepted with ⟨left, _, right, _, written⟩
  exact put_extends written

theorem popInput_extends {s next : ScalarState} {visibility : Visibility} {name : String}
    (accepted : popInput s visibility name = some next) : ScalarExtends s next := by
  cases visibility with
  | «public» =>
    cases tape : s.publicTape with
    | nil => simp [popInput, tape] at accepted
    | cons value rest =>
      cases stored : put s name value with
      | none => simp [popInput, tape, stored] at accepted
      | some written =>
        simp [popInput, tape, stored] at accepted
        cases accepted
        simpa [ScalarExtends] using (put_extends stored)
  | «private» =>
    cases tape : s.privateTape with
    | nil => simp [popInput, tape] at accepted
    | cons value rest =>
      cases stored : put s name value with
      | none => simp [popInput, tape, stored] at accepted
      | some written =>
        simp [popInput, tape, stored] at accepted
        cases accepted
        simpa [ScalarExtends] using (put_extends stored)

theorem popInput_preserves_groups {s next : ScalarState}
    {visibility : Visibility} {name : String}
    (accepted : popInput s visibility name = some next) :
    next.groups = s.groups := by
  cases visibility with
  | «public» =>
    cases tape : s.publicTape with
    | nil => simp [popInput, tape] at accepted
    | cons value rest =>
      cases stored : put s name value with
      | none => simp [popInput, tape, stored] at accepted
      | some written =>
        simp [popInput, tape, stored] at accepted
        cases accepted
        simpa using (put_preserves_groups stored)
  | «private» =>
    cases tape : s.privateTape with
    | nil => simp [popInput, tape] at accepted
    | cons value rest =>
      cases stored : put s name value with
      | none => simp [popInput, tape, stored] at accepted
      | some written =>
        simp [popInput, tape, stored] at accepted
        cases accepted
        simpa using (put_preserves_groups stored)

theorem popInput_public_stores {s next : ScalarState} {name : String}
    {value : Scalar} {rest : List Scalar}
    (tape : s.publicTape = value :: rest)
    (accepted : popInput s .public name = some next) :
    next.memory name = some value := by
  cases stored : put s name value with
  | none => simp [popInput, tape, stored] at accepted
  | some written =>
    simp [popInput, tape, stored] at accepted
    cases accepted
    exact (put_preserves_existing stored).2.1

theorem emitImpact_extends {s next : ScalarState} {values : List Scalar}
    {active : _root_.Bool} (accepted : emitImpact s values active = some next) :
    ScalarExtends s next := by
  cases active
  ·
    simp [emitImpact] at accepted
    cases accepted
    intro name value stored
    exact stored
  ·
    by_cases mismatch : s.activeTape.take values.length != values
    · simp [emitImpact, mismatch] at accepted
    · by_cases exhausted : s.activeTape.length < values.length
      · simp [emitImpact, mismatch, exhausted] at accepted
      · simp [emitImpact, mismatch, exhausted] at accepted
        cases accepted
        intro name value stored
        exact stored

theorem emitImpact_active_groups {s next : ScalarState} {values : List Scalar}
    (accepted : emitImpact s values .true = some next) :
    next.groups = s.groups ++ [values] := by
  by_cases mismatch : s.activeTape.take values.length != values
  · simp [emitImpact, mismatch] at accepted
  · by_cases exhausted : s.activeTape.length < values.length
    · simp [emitImpact, mismatch, exhausted] at accepted
    · simp [emitImpact, mismatch, exhausted] at accepted
      cases accepted
      rfl

theorem emitImpact_inactive_groups {s next : ScalarState} {values : List Scalar}
    (accepted : emitImpact s values .false = some next) :
    next.groups = s.groups ++ [List.replicate values.length zero] := by
  simp [emitImpact] at accepted
  cases accepted
  rfl

theorem step_extends {s next : ScalarState} {row : Row}
    (accepted : step s row = some next) : ScalarExtends s next := by
  cases row with
  | scalar instruction =>
    cases instruction <;> simp only [step] at accepted
    case input visibility name => exact popInput_extends accepted
    case boolean operand =>
      rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, result⟩
      split at result
      · cases result; exact scalar_extends_refl s
      · cases result
    case bits operand width =>
      rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, result⟩
      split at result
      · cases result; exact scalar_extends_refl s
      · cases result
    case lessThan a b width name =>
      rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, rest⟩
      rcases Option.bind_eq_some_iff.mp rest with ⟨_, _, result⟩
      split at result
      · exact put_extends result
      · cases result
    case add a b name => exact add_extends accepted
    case mul a b name =>
      rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, rest⟩
      rcases Option.bind_eq_some_iff.mp rest with ⟨_, _, result⟩
      exact put_extends result
    case equal a b =>
      rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, rest⟩
      rcases Option.bind_eq_some_iff.mp rest with ⟨_, _, result⟩
      split at result
      · cases result; exact scalar_extends_refl s
      · cases result
    case testEq a b name =>
      rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, rest⟩
      rcases Option.bind_eq_some_iff.mp rest with ⟨_, _, result⟩
      exact put_extends result
    case select condition a b name =>
      rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, rest⟩
      rcases Option.bind_eq_some_iff.mp rest with ⟨_, _, tail⟩
      rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, result⟩
      split at result
      · exact put_extends result
      · split at result
        · exact put_extends result
        · cases result
    case «assert» condition =>
      rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, result⟩
      split at result
      · cases result; exact scalar_extends_refl s
      · cases result
    case impact guard inputs =>
      rcases Option.bind_eq_some_iff.mp accepted with ⟨value, _, rest⟩
      by_cases active : value = one
      · simp [active] at rest
        rcases Option.bind_eq_some_iff.mp rest with ⟨_, _, result⟩
        exact emitImpact_extends result
      · by_cases inactive : value = zero
        · simp [inactive] at rest
          have impact : emitImpact s (List.replicate inputs.length zero) .false =
              some next := by simpa [zero_ne_one] using rest
          exact emitImpact_extends impact
        · simp [active, inactive] at rest
    case «output» values =>
      cases values with
      | nil =>
        simp at accepted
        cases accepted
        exact scalar_extends_refl s
      | cons head tail => simp at accepted
    all_goals simp at accepted
  | guardedImpact guard inputs =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨value, _, rest⟩
    by_cases active : value = one
    · simp [active] at rest
      rcases Option.bind_eq_some_iff.mp rest with ⟨_, _, result⟩
      exact emitImpact_extends result
    · by_cases inactive : value = zero
      · simp [inactive] at rest
        have impact : emitImpact s (List.replicate inputs.length zero) .false =
            some next := by simpa [zero_ne_one] using rest
        exact emitImpact_extends impact
      · simp [active, inactive] at rest
  | fromCoordinates x y dst => simp [ConfidentialTokenMintProcessorScalar.step] at accepted
  | intoCoordinates point x y => simp [ConfidentialTokenMintProcessorScalar.step] at accepted
  | scalarFromNative value dst => simp [ConfidentialTokenMintProcessorScalar.step] at accepted
  | mulGenerator source dst => simp [ConfidentialTokenMintProcessorScalar.step] at accepted
  | pointMul point exponent dst => simp [ConfidentialTokenMintProcessorScalar.step] at accepted
  | pointAdd a b dst => simp [ConfidentialTokenMintProcessorScalar.step] at accepted
  | persistentHash alignment inputs dst => simp [ConfidentialTokenMintProcessorScalar.step] at accepted
  | bytesIntoNatives bytes low high => simp [ConfidentialTokenMintProcessorScalar.step] at accepted
  | encode source dst => simp [ConfidentialTokenMintProcessorScalar.step] at accepted

theorem runRows_extends {s next : ScalarState} {rows : List Row}
    (accepted : runRows s rows = some next) : ScalarExtends s next := by
  induction rows generalizing s with
  | nil =>
    simp [runRows] at accepted
    cases accepted
    exact scalar_extends_refl _
  | cons row rest ih =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨middle, head, tail⟩
    exact scalar_extends_trans (step_extends head) (ih tail)

theorem bits_step_same {s next : ScalarState} {operand : Operand} {width : Nat}
    (accepted : step s (.scalar (.bits operand width)) = some next) : next = s := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨value, _, result⟩
  by_cases bounded : value.val < 2 ^ width
  · simp [bounded] at result
    exact result.symm
  · simp [bounded] at result

theorem finish_exact_tapes {s next : ScalarState} (accepted : finish s = some next) :
    next = s ∧ s.publicTape = [] ∧ s.privateTape = [] ∧ s.activeTape = [] := by
  simp [finish] at accepted
  obtain ⟨⟨⟨pubEmpty, privEmpty⟩, activeEmpty⟩, same⟩ := accepted
  exact ⟨same.symm, pubEmpty, privEmpty, activeEmpty⟩

theorem finish_rejects_changed_active (s : ScalarState) (changed : s.activeTape ≠ []) :
    finish s = none := by
  simp [finish, changed]

theorem boolean_step_holds (ctx : EvalContext) (hash : Hash)
    {s next : ScalarState} {operand : Operand}
    (accepted : step s (.scalar (.boolean operand)) = some next) :
    Holds ctx hash (scalarWitness next) (.scalar (.boolean operand)) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨value, hRead, result⟩
  have hValue := operand_stable (step_extends accepted) hRead
  by_cases canonical : value = zero ∨ value = one
  · simpa [Holds, Instruction.Holds, scalarWitness, hValue] using canonical
  · simp [canonical] at result

theorem bits_step_holds (ctx : EvalContext) (hash : Hash)
    {s next : ScalarState} {operand : Operand} {width : Nat}
    (accepted : step s (.scalar (.bits operand width)) = some next) :
    Holds ctx hash (scalarWitness next) (.scalar (.bits operand width)) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨value, hRead, result⟩
  have hValue := operand_stable (step_extends accepted) hRead
  by_cases bounded : value.val < 2 ^ width
  · simpa [Holds, Instruction.Holds, scalarWitness, hValue] using bounded
  · simp [bounded] at result

theorem equal_step_holds (ctx : EvalContext) (hash : Hash)
    {s next : ScalarState} {a b : Operand}
    (accepted : step s (.scalar (.equal a b)) = some next) :
    Holds ctx hash (scalarWitness next) (.scalar (.equal a b)) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨left, hLeft, rest⟩
  rcases Option.bind_eq_some_iff.mp rest with ⟨right, hRight, result⟩
  have hExt := step_extends accepted
  have leftFinal := operand_stable hExt hLeft
  have rightFinal := operand_stable hExt hRight
  by_cases same : left = right
  · simpa [Holds, Instruction.Holds, scalarWitness, leftFinal, rightFinal] using same
  · simp [same] at result

theorem assert_step_holds (ctx : EvalContext) (hash : Hash)
    {s next : ScalarState} {condition : Operand}
    (accepted : step s (.scalar (.assert condition)) = some next) :
    Holds ctx hash (scalarWitness next) (.scalar (.assert condition)) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨value, hRead, result⟩
  have hValue := operand_stable (step_extends accepted) hRead
  by_cases acceptedValue : value = one
  · have nonzero : one ≠ zero := by decide
    simpa [Holds, Instruction.Holds, scalarWitness, hValue, acceptedValue] using nonzero
  · simp [acceptedValue] at result

theorem impact_step_holds (ctx : EvalContext) (hash : Hash)
    {s next : ScalarState} {guard : Operand} {inputs : List Operand}
    (accepted : step s (.scalar (.impact guard inputs)) = some next) :
    Holds ctx hash (scalarWitness next) (.scalar (.impact guard inputs)) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨value, hRead, rest⟩
  have hValue := operand_stable (step_extends accepted) hRead
  by_cases active : value = one
  · simpa [Holds, Instruction.Holds, scalarWitness, hValue] using Or.inr active
  · by_cases inactive : value = zero
    · simpa [Holds, Instruction.Holds, scalarWitness, hValue] using Or.inl inactive
    · simp [active, inactive] at rest

theorem add_step_holds (ctx : EvalContext) (hash : Hash)
    {s next : ScalarState} {a b : Operand} {dst : String}
    (accepted : step s (.scalar (.add a b dst)) = some next) :
    Holds ctx hash (scalarWitness next) (.scalar (.add a b dst)) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨left, hLeft, rest⟩
  rcases Option.bind_eq_some_iff.mp rest with ⟨right, hRight, hPut⟩
  have hExt := step_extends accepted
  have leftFinal := operand_stable hExt hLeft
  have rightFinal := operand_stable hExt hRight
  have outputFinal := put_output hPut
  simp [Holds, Instruction.Holds, scalarWitness, leftFinal, rightFinal, outputFinal]

theorem mul_step_holds (ctx : EvalContext) (hash : Hash)
    {s next : ScalarState} {a b : Operand} {dst : String}
    (accepted : step s (.scalar (.mul a b dst)) = some next) :
    Holds ctx hash (scalarWitness next) (.scalar (.mul a b dst)) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨left, hLeft, rest⟩
  rcases Option.bind_eq_some_iff.mp rest with ⟨right, hRight, hPut⟩
  have hExt := step_extends accepted
  have leftFinal := operand_stable hExt hLeft
  have rightFinal := operand_stable hExt hRight
  have outputFinal := put_output hPut
  simp [Holds, Instruction.Holds, scalarWitness, leftFinal, rightFinal, outputFinal]

theorem testEq_step_holds (ctx : EvalContext) (hash : Hash)
    {s next : ScalarState} {a b : Operand} {dst : String}
    (accepted : step s (.scalar (.testEq a b dst)) = some next) :
    Holds ctx hash (scalarWitness next) (.scalar (.testEq a b dst)) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨left, hLeft, rest⟩
  rcases Option.bind_eq_some_iff.mp rest with ⟨right, hRight, hPut⟩
  have hExt := step_extends accepted
  have leftFinal := operand_stable hExt hLeft
  have rightFinal := operand_stable hExt hRight
  have outputFinal := put_output hPut
  simp [Holds, Instruction.Holds, scalarWitness, leftFinal, rightFinal, outputFinal]

theorem input_step_holds (ctx : EvalContext) (hash : Hash)
    {s next : ScalarState} {visibility : Visibility} {name : String}
    (_accepted : step s (.scalar (.input visibility name)) = some next) :
    Holds ctx hash (scalarWitness next) (.scalar (.input visibility name)) := by
  trivial

theorem lessThan_step_holds (ctx : EvalContext) (hash : Hash)
    {s next : ScalarState} {a b : Operand} {width : Nat} {dst : String}
    (accepted : step s (.scalar (.lessThan a b width dst)) = some next) :
    Holds ctx hash (scalarWitness next) (.scalar (.lessThan a b width dst)) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨left, hLeft, rest⟩
  rcases Option.bind_eq_some_iff.mp rest with ⟨right, hRight, result⟩
  by_cases bounded : left.val < 2 ^ width && right.val < 2 ^ width
  · have hPut : put s dst (bit (decide (left.val < right.val))) = some next := by
      simpa [bounded] using result
    have hExt := step_extends accepted
    have leftFinal := operand_stable hExt hLeft
    have rightFinal := operand_stable hExt hRight
    have outputFinal := put_output hPut
    have ranges : left.val < 2 ^ width ∧ right.val < 2 ^ width := by simpa using bounded
    simp [Holds, Instruction.Holds, scalarWitness, leftFinal, rightFinal,
      outputFinal, comparison_bounded ranges.1, comparison_bounded ranges.2]
  · simp [bounded] at result

theorem output_step_holds (ctx : EvalContext) (hash : Hash)
    {s next : ScalarState} {values : List Operand}
    (_accepted : step s (.scalar (.output values)) = some next) :
    Holds ctx hash (scalarWitness next) (.scalar (.output values)) := by
  trivial

/-- The executable forms occurring in the fifteen-row supply projection. -/
def SupplyShape : Instruction → Prop
  | .input .. | .bits .. | .lessThan .. | .add .. | .assert .. |
    .impact .. | .output .. => True
  | _ => False

def supplyImpactFields (w : Assignment) : Instruction → List (List Scalar)
  | .impact guard inputs =>
    [if guard.read w = one then inputs.map (·.read w)
      else List.replicate inputs.length zero]
  | _ => []

theorem supply_step_groups_after
    {s middle final : ScalarState} {instruction : Instruction}
    (shape : SupplyShape instruction)
    (accepted : step s (.scalar instruction) = some middle)
    (later : ScalarExtends middle final) :
    middle.groups = s.groups ++ supplyImpactFields (assignment final) instruction := by
  cases instruction with
  | input visibility name =>
    simpa [supplyImpactFields] using (popInput_preserves_groups accepted)
  | bits operand width =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨value, _, result⟩
    by_cases bounded : value.val < 2 ^ width
    · simp [bounded] at result
      cases result
      simp [supplyImpactFields]
    · simp [bounded] at result
  | lessThan a b width dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨left, _, rest⟩
    rcases Option.bind_eq_some_iff.mp rest with ⟨right, _, result⟩
    by_cases bounded : left.val < 2 ^ width && right.val < 2 ^ width
    · have hPut : put s dst (bit (decide (left.val < right.val))) = some middle := by
        simpa [bounded] using result
      simpa [supplyImpactFields] using (put_preserves_groups hPut)
    · simp [bounded] at result
  | add a b dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, rest⟩
    rcases Option.bind_eq_some_iff.mp rest with ⟨_, _, hPut⟩
    simpa [supplyImpactFields] using (put_preserves_groups hPut)
  | «assert» condition =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨value, _, result⟩
    by_cases acceptedValue : value = one
    · simp [acceptedValue] at result
      cases result
      simp [supplyImpactFields]
    · simp [acceptedValue] at result
  | impact guard inputs =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨value, hGuard, rest⟩
    have hValue := operand_stable
      (scalar_extends_trans (step_extends accepted) later) hGuard
    by_cases active : value = one
    · rcases Option.bind_eq_some_iff.mp (by simpa [active] using rest) with
        ⟨fields, hFields, hEmit⟩
      have sameFields := readMany_stable
        (scalar_extends_trans (step_extends accepted) later) hFields
      simpa [supplyImpactFields, hValue, active, sameFields] using
        (emitImpact_active_groups hEmit)
    · by_cases inactive : value = zero
      · have hEmit : emitImpact s (List.replicate inputs.length zero) .false =
            some middle := by simpa [active, inactive, zero_ne_one] using rest
        have zeroNotOne : (zero : Scalar) ≠ one := by decide
        simpa [supplyImpactFields, hValue, inactive, zeroNotOne] using
          (emitImpact_inactive_groups hEmit)
      · simp [active, inactive] at rest
  | «output» values =>
    cases values with
    | nil =>
      simp [step] at accepted
      cases accepted
      simp [supplyImpactFields]
    | cons head tail => simp [step] at accepted
  | boolean operand => simp [SupplyShape] at shape
  | mul a b dst => simp [SupplyShape] at shape
  | neg a dst => simp [SupplyShape] at shape
  | equal a b => simp [SupplyShape] at shape
  | testEq a b dst => simp [SupplyShape] at shape
  | not a dst => simp [SupplyShape] at shape
  | select condition a b dst => simp [SupplyShape] at shape
  | hash values dst => simp [SupplyShape] at shape

/-- A successful row still holds in a later write-once memory. This is the
bridge from a local processor step to one final circuit assignment. -/
theorem supply_step_holds_after (ctx : EvalContext) (hash : Hash)
    {s middle final : ScalarState} {instruction : Instruction}
    (shape : SupplyShape instruction)
    (accepted : step s (.scalar instruction) = some middle)
    (later : ScalarExtends middle final) :
    Holds ctx hash (scalarWitness final) (.scalar instruction) := by
  cases instruction with
  | input visibility name => trivial
  | bits operand width =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨value, hRead, result⟩
    have hValue := operand_stable (scalar_extends_trans (step_extends accepted) later) hRead
    by_cases bounded : value.val < 2 ^ width
    · simpa [Holds, Instruction.Holds, scalarWitness, hValue] using bounded
    · simp [bounded] at result
  | lessThan a b width dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨left, hLeft, rest⟩
    rcases Option.bind_eq_some_iff.mp rest with ⟨right, hRight, result⟩
    by_cases bounded : left.val < 2 ^ width && right.val < 2 ^ width
    · have hPut : put s dst (bit (decide (left.val < right.val))) = some middle := by
        simpa [bounded] using result
      have hExt := scalar_extends_trans (step_extends accepted) later
      have leftFinal := operand_stable hExt hLeft
      have rightFinal := operand_stable hExt hRight
      have outputFinal := assigned_stable later (put_preserves_existing hPut).2.1
      have ranges : left.val < 2 ^ width ∧ right.val < 2 ^ width := by simpa using bounded
      simp [Holds, Instruction.Holds, scalarWitness, leftFinal, rightFinal,
        outputFinal, comparison_bounded ranges.1, comparison_bounded ranges.2]
    · simp [bounded] at result
  | add a b dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨left, hLeft, rest⟩
    rcases Option.bind_eq_some_iff.mp rest with ⟨right, hRight, hPut⟩
    have hExt := scalar_extends_trans (step_extends accepted) later
    have leftFinal := operand_stable hExt hLeft
    have rightFinal := operand_stable hExt hRight
    have outputFinal := assigned_stable later (put_preserves_existing hPut).2.1
    simp [Holds, Instruction.Holds, scalarWitness, leftFinal, rightFinal, outputFinal]
  | «assert» condition =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨value, hRead, result⟩
    have hValue := operand_stable (scalar_extends_trans (step_extends accepted) later) hRead
    by_cases acceptedValue : value = one
    · have nonzero : one ≠ zero := by decide
      simpa [Holds, Instruction.Holds, scalarWitness, hValue, acceptedValue] using nonzero
    · simp [acceptedValue] at result
  | impact guard inputs =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨value, hRead, rest⟩
    have hValue := operand_stable (scalar_extends_trans (step_extends accepted) later) hRead
    by_cases active : value = one
    · simpa [Holds, Instruction.Holds, scalarWitness, hValue] using Or.inr active
    · by_cases inactive : value = zero
      · simpa [Holds, Instruction.Holds, scalarWitness, hValue] using Or.inl inactive
      · simp [active, inactive] at rest
  | «output» values => trivial
  | boolean operand => simp [SupplyShape] at shape
  | mul a b dst => simp [SupplyShape] at shape
  | neg a dst => simp [SupplyShape] at shape
  | equal a b => simp [SupplyShape] at shape
  | testEq a b dst => simp [SupplyShape] at shape
  | not a dst => simp [SupplyShape] at shape
  | select condition a b dst => simp [SupplyShape] at shape
  | hash values dst => simp [SupplyShape] at shape

theorem runRows_supply_holds (ctx : EvalContext) (hash : Hash)
    {s final : ScalarState} {instructions : List Instruction}
    (accepted : runRows s (instructions.map Row.scalar) = some final)
    (supported : ∀ instruction ∈ instructions, SupplyShape instruction) :
    ∀ instruction ∈ instructions,
      Holds ctx hash (scalarWitness final) (.scalar instruction) := by
  induction instructions generalizing s with
  | nil => simp
  | cons instruction rest ih =>
    change (step s (.scalar instruction)).bind
      (fun middle => runRows middle (rest.map Row.scalar)) = some final at accepted
    rcases Option.bind_eq_some_iff.mp accepted with ⟨middle, head, tail⟩
    intro selected hMem
    rcases List.mem_cons.mp hMem with hEq | inRest
    · subst selected
      exact supply_step_holds_after ctx hash (supported instruction (by simp))
        head (runRows_extends tail)
    · exact ih tail (fun i hi => supported i (by simp [hi])) selected inRest

theorem runRows_supply_groups
    {s final : ScalarState} {instructions : List Instruction}
    (accepted : runRows s (instructions.map Row.scalar) = some final)
    (supported : ∀ instruction ∈ instructions, SupplyShape instruction) :
    final.groups = s.groups ++
      instructions.flatMap (supplyImpactFields (assignment final)) := by
  induction instructions generalizing s with
  | nil =>
    simp [runRows] at accepted
    cases accepted
    simp
  | cons instruction rest ih =>
    change (step s (.scalar instruction)).bind
      (fun middle => runRows middle (rest.map Row.scalar)) = some final at accepted
    rcases Option.bind_eq_some_iff.mp accepted with ⟨middle, head, tail⟩
    have headGroups := supply_step_groups_after (supported instruction (by simp))
      head (runRows_extends tail)
    have tailGroups := ih tail (fun i hi => supported i (by simp [hi]))
    rw [tailGroups, headGroups]
    simp [List.append_assoc]

theorem supplyProgram_shape :
    ∀ instruction ∈ supplyProgram.instructions, SupplyShape instruction := by
  intro instruction hMem
  simp only [supplyProgram, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals trivial

/-- Successful execution of the pinned scalar projection supplies every
independent circuit constraint on one final assignment. -/
theorem runSupply_constraints (ctx : EvalContext) (hash : Hash)
    {old amount : Scalar} {tape : List Scalar} {final : ScalarState}
    (accepted : runSupply old amount tape = some final) :
    ∀ instruction ∈ supplyProgram.instructions,
      Holds ctx hash (scalarWitness final) (.scalar instruction) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨endState, rows, finished⟩
  obtain ⟨same, _, _, _⟩ := finish_exact_tapes finished
  subst final
  exact runRows_supply_holds ctx hash rows supplyProgram_shape

theorem runSupply_groups
    {old amount : Scalar} {tape : List Scalar} {final : ScalarState}
    (accepted : runSupply old amount tape = some final) :
    final.groups = supplyProgram.groups (assignment final) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨endState, rows, finished⟩
  obtain ⟨same, _, _, _⟩ := finish_exact_tapes finished
  subst final
  have groups := runRows_supply_groups rows supplyProgram_shape
  simpa [startSupply, supplyProgram, supplyImpactFields, Program.groups] using groups

theorem runSupply_public_input
    {old amount : Scalar} {tape : List Scalar} {final : ScalarState}
    (accepted : runSupply old amount tape = some final) :
    assignment final "%input_oldSupply" = old := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨endState, rows, finished⟩
  obtain ⟨same, _, _, _⟩ := finish_exact_tapes finished
  subst final
  change (step (startSupply old amount tape)
      (.scalar (.bits (.reference "%input_value") 128))).bind
      (fun first => runRows first
        ((supplyProgram.instructions.drop 1).map Row.scalar)) = some endState at rows
  rcases Option.bind_eq_some_iff.mp rows with ⟨first, firstStep, tail⟩
  have firstSame := bits_step_same firstStep
  subst first
  change (step (startSupply old amount tape)
      (.scalar (.input .public "%input_oldSupply"))).bind
      (fun afterInput => runRows afterInput
        ((supplyProgram.instructions.drop 2).map Row.scalar)) = some endState at tail
  rcases Option.bind_eq_some_iff.mp tail with ⟨afterInput, inputStep, afterRows⟩
  have inputPop : popInput (startSupply old amount tape) .public "%input_oldSupply" =
      some afterInput := by simpa only [step] using inputStep
  have stored : afterInput.memory "%input_oldSupply" = some old :=
    popInput_public_stores (s := startSupply old amount tape) (rest := [])
      (by rfl) inputPop
  exact assigned_stable (runRows_extends afterRows) stored

/-- The accepted scalar projection yields an independent circuit relation,
with its public read and all Impact groups taken from the final processor
state. The public tape and active tape are both exhausted by finish. -/
theorem runSupply_circuit (ctx : EvalContext) (hash : Hash)
    {old amount : Scalar} {tape : List Scalar} {final : ScalarState}
    (accepted : runSupply old amount tape = some final) :
    CircuitSatisfies hash supplyProgram ⟨[old], []⟩
      (assignment final) final.groups := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro instruction hMem
    exact runSupply_constraints ctx hash accepted instruction hMem
  · change [assignment final "%input_oldSupply"] = [old]
    simp [runSupply_public_input accepted]
  · change ([] : List Scalar) = []
    rfl
  · exact (runSupply_groups accepted).symm

theorem runSupply_consumes_tapes
    {old amount : Scalar} {tape : List Scalar} {final : ScalarState}
    (accepted : runSupply old amount tape = some final) :
    final.publicTape = [] ∧ final.privateTape = [] ∧ final.activeTape = [] := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, finished⟩
  obtain ⟨same, publicEmpty, privateEmpty, activeEmpty⟩ :=
    finish_exact_tapes finished
  subst final
  exact ⟨publicEmpty, privateEmpty, activeEmpty⟩

end OpenZeppelinPort.ConfidentialTokenMintProcessorRun
