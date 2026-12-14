import proofs.ConfidentialTokenMintProcessorWhole

/-! Accepted processor steps are checked against the independent mint row
relation on one later write-once witness. The EvalContext oracles used by the
processor remain explicit. No source interpreter or Rust VM is assumed. -/

namespace OpenZeppelinPort.ConfidentialTokenMintProcessorSound

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintProcessorScalar ConfidentialTokenMintProcessorTyped
open ConfidentialTokenMintProcessorStepSound ConfidentialTokenMintProcessorRun
open ConfidentialTokenMintProcessorWhole

theorem observe_native (s : TypedState) : (observe s).native = assignment s.scalar := rfl

theorem native_stable {s final : TypedState} (later : TypedExtends s final)
    {name : String} {value : Scalar} (stored : s.scalar.memory name = some value) :
    (observe final).native name = value :=
  assigned_stable later.scalar stored

theorem exponent_stable {s final : TypedState} (later : TypedExtends s final)
    {name : String} {value : Fin Jubjub.scalarOrder}
    (stored : s.exponent name = some value) :
    (observe final).exponent name = value := by
  simp [observe, later.exponent name value stored]

theorem point_stable {s final : TypedState} (later : TypedExtends s final)
    {name : String} {value : Nat × Nat} (stored : s.point name = some value) :
    (observe final).point name = value := by
  simp [observe, later.point name value stored]

theorem digest_stable {s final : TypedState} (later : TypedExtends s final)
    {name : String} {value : List Nat} (stored : s.digest name = some value) :
    (observe final).digest name = value := by
  simp [observe, later.digest name value stored]

theorem typed_operand_stable {s final : TypedState} (later : TypedExtends s final)
    {operand : Operand} {value : Scalar}
    (hRead : readOperand s.scalar operand = some value) :
    operand.read (observe final).native = value := by
  simpa [observe_native] using
    (operand_stable later.scalar hRead)

theorem putExponent_stores {s middle : TypedState} {name : String}
    {value : Fin Jubjub.scalarOrder}
    (accepted : putExponent s name value = some middle) :
    middle.exponent name = some value := by
  cases h : s.exponent name with
  | some _ => simp [putExponent, h] at accepted
  | none =>
    simp [putExponent, h] at accepted
    cases accepted
    simp

theorem putDigest_stores {s middle : TypedState} {name : String}
    {value : List Nat}
    (accepted : putDigest s name value = some middle) :
    middle.digest name = some value := by
  cases h : s.digest name with
  | some _ => simp [putDigest, h] at accepted
  | none =>
    simp [putDigest, h] at accepted
    cases accepted
    simp

theorem toOption_ok {ε α : Type} {result : Except ε α} {value : α}
    (accepted : result.toOption = some value) : result = .ok value := by
  cases result with
  | error _ => simp [Except.toOption] at accepted
  | ok found =>
    simp [Except.toOption] at accepted
    cases accepted
    rfl

theorem scalar_step_holds_after (ctx : EvalContext) (hash : Hash)
    {s middle final : ScalarState} {instruction : Instruction}
    (accepted : step s (.scalar instruction) = some middle)
    (later : ScalarExtends middle final) :
    Holds ctx hash (scalarWitness final) (.scalar instruction) := by
  cases instruction with
  | input visibility name =>
    exact supply_step_holds_after ctx hash (by trivial) accepted later
  | bits operand width =>
    exact supply_step_holds_after ctx hash (by trivial) accepted later
  | lessThan a b width dst =>
    exact supply_step_holds_after ctx hash (by trivial) accepted later
  | add a b dst =>
    exact supply_step_holds_after ctx hash (by trivial) accepted later
  | «assert» condition =>
    exact supply_step_holds_after ctx hash (by trivial) accepted later
  | impact guard inputs =>
    exact supply_step_holds_after ctx hash (by trivial) accepted later
  | «output» values =>
    exact supply_step_holds_after ctx hash (by trivial) accepted later
  | boolean operand =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨value, hRead, result⟩
    have hExt := scalar_extends_trans (step_extends accepted) later
    have hValue := operand_stable hExt hRead
    by_cases canonical : value = zero ∨ value = one
    · simpa [Holds, Instruction.Holds, scalarWitness, hValue] using canonical
    · simp [canonical] at result
  | mul a b dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨left, hLeft, rest⟩
    rcases Option.bind_eq_some_iff.mp rest with ⟨right, hRight, hPut⟩
    have hExt := scalar_extends_trans (step_extends accepted) later
    have leftFinal := operand_stable hExt hLeft
    have rightFinal := operand_stable hExt hRight
    have outputFinal := assigned_stable later (put_preserves_existing hPut).2.1
    simp [Holds, Instruction.Holds, scalarWitness, leftFinal, rightFinal, outputFinal]
  | equal a b =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨left, hLeft, rest⟩
    rcases Option.bind_eq_some_iff.mp rest with ⟨right, hRight, result⟩
    have hExt := scalar_extends_trans (step_extends accepted) later
    have leftFinal := operand_stable hExt hLeft
    have rightFinal := operand_stable hExt hRight
    by_cases same : left = right
    · simpa [Holds, Instruction.Holds, scalarWitness, leftFinal, rightFinal] using same
    · simp [same] at result
  | testEq a b dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨left, hLeft, rest⟩
    rcases Option.bind_eq_some_iff.mp rest with ⟨right, hRight, hPut⟩
    have hExt := scalar_extends_trans (step_extends accepted) later
    have leftFinal := operand_stable hExt hLeft
    have rightFinal := operand_stable hExt hRight
    have outputFinal := assigned_stable later (put_preserves_existing hPut).2.1
    simp [Holds, Instruction.Holds, scalarWitness, leftFinal, rightFinal, outputFinal]
  | select condition a b dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨guard, hGuard, rest⟩
    rcases Option.bind_eq_some_iff.mp rest with ⟨left, hLeft, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨right, hRight, result⟩
    have hExt := scalar_extends_trans (step_extends accepted) later
    have guardFinal := operand_stable hExt hGuard
    have leftFinal := operand_stable hExt hLeft
    have rightFinal := operand_stable hExt hRight
    by_cases active : guard = one
    · have hPut : put s dst left = some middle := by simpa [active] using result
      have outputFinal := assigned_stable later (put_preserves_existing hPut).2.1
      simp [Holds, Instruction.Holds, scalarWitness, guardFinal, leftFinal,
        active, outputFinal, zero_ne_one.symm]
    · by_cases inactive : guard = zero
      · have hPut : put s dst right = some middle := by
          have zeroNotOne : (zero : Scalar) ≠ one := by decide
          simpa [active, inactive, zeroNotOne] using result
        have outputFinal := assigned_stable later (put_preserves_existing hPut).2.1
        have zeroNotOne : (zero : Scalar) ≠ one := by decide
        simp [Holds, Instruction.Holds, scalarWitness, guardFinal,
          rightFinal, inactive, zeroNotOne, outputFinal]
      · simp [active, inactive] at result
  | neg a dst => simp [step] at accepted
  | not a dst => simp [step] at accepted
  | hash inputs dst => simp [step] at accepted

theorem guarded_step_holds_after (ctx : EvalContext) (hash : Hash)
    {s middle final : ScalarState} {guard : String} {inputs : List Operand}
    (accepted : step s (.guardedImpact guard inputs) = some middle)
    (later : ScalarExtends middle final) :
    Holds ctx hash (scalarWitness final) (.guardedImpact guard inputs) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨value, hRead, result⟩
  have hExt := scalar_extends_trans (step_extends accepted) later
  have guardFinal := assigned_stable hExt hRead
  by_cases active : value = one
  · simp [Holds, scalarWitness, guardFinal, active]
  · by_cases inactive : value = zero
    · simp [Holds, scalarWitness, guardFinal, inactive]
    · simp [active, inactive] at result

theorem scalar_typed_step_holds_after (ctx : EvalContext) (hash : Hash)
    {s middle final : TypedState} {instruction : Instruction}
    (accepted : stepTyped ctx s (.scalar instruction) = some middle)
    (later : TypedExtends middle final) :
    Holds ctx hash (observe final) (.scalar instruction) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨scalar, executed, result⟩
  cases result
  have sound := scalar_step_holds_after ctx hash executed later.scalar
  change Instruction.Holds hash (assignment final.scalar) instruction
  exact sound

theorem guarded_typed_step_holds_after (ctx : EvalContext) (hash : Hash)
    {s middle final : TypedState} {guard : String} {inputs : List Operand}
    (accepted : stepTyped ctx s (.guardedImpact guard inputs) = some middle)
    (later : TypedExtends middle final) :
    Holds ctx hash (observe final) (.guardedImpact guard inputs) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨scalar, executed, result⟩
  cases result
  have sound := guarded_step_holds_after ctx hash executed later.scalar
  change (assignment final.scalar) guard = zero ∨
    (assignment final.scalar) guard = one
  exact sound

theorem scalarFromNative_holds_after (ctx : EvalContext) (hash : Hash)
    {s middle final : TypedState} {value : Operand} {dst : String}
    (accepted : stepTyped ctx s (.scalarFromNative value dst) = some middle)
    (later : TypedExtends middle final) :
    Holds ctx hash (observe final) (.scalarFromNative value dst) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨native, hRead, hPut⟩
  have fullExt := typed_extends_trans (stepTyped_extends accepted) later
  have nativeFinal := typed_operand_stable fullExt hRead
  have exponentFinal := exponent_stable later (putExponent_stores hPut)
  simp [Holds, nativeFinal, exponentFinal]

theorem encode_holds_after (ctx : EvalContext) (hash : Hash)
    {s middle final : TypedState} {source dst : String}
    (accepted : stepTyped ctx s (.encode source dst) = some middle)
    (later : TypedExtends middle final) :
    Holds ctx hash (observe final) (.encode source dst) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨exponent, hSource, hPut⟩
  have fullExt := typed_extends_trans (stepTyped_extends accepted) later
  have exponentFinal := exponent_stable fullExt hSource
  have destination := (putNative_frame hPut).2.1
  have nativeFinal := native_stable later destination
  have bound : exponent.val < Field.modulus :=
    Nat.lt_trans exponent.isLt (by decide)
  have noWrap := scalar_no_wrap exponent.val bound
  simp [Holds, exponentFinal, nativeFinal, noWrap]

theorem fromCoordinates_holds_after (ctx : EvalContext) (hash : Hash)
    {s middle final : TypedState} {x y : Operand} {dst : String}
    (accepted : stepTyped ctx s (.fromCoordinates x y dst) = some middle)
    (later : TypedExtends middle final) :
    Holds ctx hash (observe final) (.fromCoordinates x y dst) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨a, hX, tail⟩
  rcases Option.bind_eq_some_iff.mp tail with ⟨b, hY, tail⟩
  rcases Option.bind_eq_some_iff.mp tail with ⟨point, hOracle, result⟩
  by_cases same : point = (a.val, b.val)
  · by_cases checked : validPoint ctx point = .true
    · have reduced : validPoint ctx point = .true ∧
          putPoint s dst point = some middle := by simpa [same] using result
      have hPut := reduced.2
      have fullExt := typed_extends_trans (stepTyped_extends accepted) later
      have xFinal := typed_operand_stable fullExt hX
      have yFinal := typed_operand_stable fullExt hY
      have pointFinal := point_stable later (putPoint_frame hPut).2.1
      have oracle := toOption_ok hOracle
      have valid := (validPoint_iff ctx point).mp checked
      simp only [Holds]
      rw [xFinal, yFinal, pointFinal]
      exact ⟨same, oracle, valid⟩
    · have reduced : validPoint ctx point = .true ∧
          putPoint s dst point = some middle := by simpa [same] using result
      exact False.elim (checked reduced.1)
  · simp [same] at result

theorem mulGenerator_holds_after (ctx : EvalContext) (hash : Hash)
    {s middle final : TypedState} {source dst : String}
    (accepted : stepTyped ctx s (.mulGenerator source dst) = some middle)
    (later : TypedExtends middle final) :
    Holds ctx hash (observe final) (.mulGenerator source dst) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨exponent, hSource, tail⟩
  rcases Option.bind_eq_some_iff.mp tail with ⟨point, hOracle, result⟩
  by_cases checked : validPoint ctx point = .true
  · have hPut : putPoint s dst point = some middle := by
      simpa [checked] using result
    have fullExt := typed_extends_trans (stepTyped_extends accepted) later
    have exponentFinal := exponent_stable fullExt hSource
    have pointFinal := point_stable later (putPoint_frame hPut).2.1
    have oracle := toOption_ok hOracle
    have valid := (validPoint_iff ctx point).mp checked
    simp [Holds, exponentFinal, pointFinal, oracle, valid]
  · simp [checked] at result

theorem pointMul_holds_after (ctx : EvalContext) (hash : Hash)
    {s middle final : TypedState} {source exponentName dst : String}
    (accepted : stepTyped ctx s (.pointMul source exponentName dst) = some middle)
    (later : TypedExtends middle final) :
    Holds ctx hash (observe final) (.pointMul source exponentName dst) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨point, hPoint, tail⟩
  rcases Option.bind_eq_some_iff.mp tail with ⟨exponent, hExponent, result⟩
  cases checkedPoint : validPoint ctx point with
  | «false» => simp [checkedPoint] at result
  | «true» =>
    simp only [checkedPoint, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at result
    rcases Option.bind_eq_some_iff.mp result with ⟨product, hOracle, written⟩
    cases checkedProduct : validPoint ctx product with
    | «false» => simp [checkedProduct] at written
    | «true» =>
      have hPut : putPoint s dst product = some middle := by
        simpa [checkedProduct] using written
      have fullExt := typed_extends_trans (stepTyped_extends accepted) later
      have pointFinal := point_stable fullExt hPoint
      have exponentFinal := exponent_stable fullExt hExponent
      have productFinal := point_stable later (putPoint_frame hPut).2.1
      have oracle := toOption_ok hOracle
      have sourceValid := (validPoint_iff ctx point).mp checkedPoint
      have productValid := (validPoint_iff ctx product).mp checkedProduct
      simp [Holds, pointFinal, exponentFinal, productFinal, oracle,
        sourceValid, productValid]

theorem pointAdd_holds_after (ctx : EvalContext) (hash : Hash)
    {s middle final : TypedState} {a b dst : String}
    (accepted : stepTyped ctx s (.pointAdd a b dst) = some middle)
    (later : TypedExtends middle final) :
    Holds ctx hash (observe final) (.pointAdd a b dst) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨left, hLeft, tail⟩
  rcases Option.bind_eq_some_iff.mp tail with ⟨right, hRight, result⟩
  cases checkedLeft : validPoint ctx left with
  | «false» => simp [checkedLeft] at result
  | «true» =>
    cases checkedRight : validPoint ctx right with
    | «false» => simp [checkedLeft, checkedRight] at result
    | «true» =>
      simp only [checkedLeft, checkedRight, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte] at result
      rcases Option.bind_eq_some_iff.mp result with ⟨sum, hOracle, written⟩
      cases checkedSum : validPoint ctx sum with
      | «false» => simp [checkedSum] at written
      | «true» =>
        have hPut : putPoint s dst sum = some middle := by
          simpa [checkedSum] using written
        have fullExt := typed_extends_trans (stepTyped_extends accepted) later
        have leftFinal := point_stable fullExt hLeft
        have rightFinal := point_stable fullExt hRight
        have sumFinal := point_stable later (putPoint_frame hPut).2.1
        have oracle := toOption_ok hOracle
        have leftValid := (validPoint_iff ctx left).mp checkedLeft
        have rightValid := (validPoint_iff ctx right).mp checkedRight
        have sumValid := (validPoint_iff ctx sum).mp checkedSum
        simp [Holds, leftFinal, rightFinal, sumFinal, oracle,
          leftValid, rightValid, sumValid]

theorem intoCoordinates_holds_after (ctx : EvalContext) (hash : Hash)
    {s middle final : TypedState} {source x y : String}
    (accepted : stepTyped ctx s (.intoCoordinates source x y) = some middle)
    (later : TypedExtends middle final) :
    Holds ctx hash (observe final) (.intoCoordinates source x y) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨point, hSource, result⟩
  cases checked : validPoint ctx point with
  | «false» => simp [checked] at result
  | «true» =>
    simp only [checked, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at result
    rcases Option.bind_eq_some_iff.mp result with ⟨afterX, hPutX, hPutY⟩
    have fullExt := typed_extends_trans (stepTyped_extends accepted) later
    have sourceFinal := point_stable fullExt hSource
    have xStored := (putNative_frame hPutX).2.1
    have yStored := (putNative_frame hPutY).2.1
    have xFinal := native_stable (typed_extends_trans (putNative_extends hPutY) later)
      xStored
    have yFinal := native_stable later yStored
    have valid := (validPoint_iff ctx point).mp checked
    have xNoWrap := scalar_no_wrap point.1 valid.1
    have yNoWrap := scalar_no_wrap point.2 valid.2.1
    simp [Holds, sourceFinal, xFinal, yFinal, xNoWrap, yNoWrap, valid]

theorem persistentHash_holds_after (ctx : EvalContext) (hash : Hash)
    {s middle final : TypedState} {alignment : List Atom}
    {inputs : List Operand} {dst : String}
    (accepted : stepTyped ctx s (.persistentHash alignment inputs dst) = some middle)
    (later : TypedExtends middle final) :
    Holds ctx hash (observe final) (.persistentHash alignment inputs dst) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨fields, hFields, tail⟩
  rcases Option.bind_eq_some_iff.mp tail with ⟨bytes, hPreimage, tail⟩
  rcases Option.bind_eq_some_iff.mp tail with ⟨digest, hOracle, result⟩
  cases checked : validDigest digest with
  | «false» => simp [checked] at result
  | «true» =>
    have hPut : putDigest s dst digest = some middle := by
      simpa [checked] using result
    have fullExt := typed_extends_trans (stepTyped_extends accepted) later
    have fieldsFinal := readMany_stable fullExt.scalar hFields
    have digestFinal := digest_stable later (putDigest_stores hPut)
    have oracle := toOption_ok hOracle
    have valid := (validDigest_iff digest).mp checked
    refine ⟨bytes, ?_, ?_, ?_⟩
    · simpa [observe_native, fieldsFinal] using hPreimage
    · simpa [digestFinal] using oracle
    · simpa [digestFinal] using valid

theorem bytesIntoNatives_holds_after (ctx : EvalContext) (hash : Hash)
    {s middle final : TypedState} {source lo hi : String}
    (accepted : stepTyped ctx s (.bytesIntoNatives source lo hi) = some middle)
    (later : TypedExtends middle final) :
    Holds ctx hash (observe final) (.bytesIntoNatives source lo hi) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨digest, hSource, result⟩
  cases checked : validDigest digest with
  | «false» => simp [checked] at result
  | «true» =>
    simp only [checked, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at result
    rcases Option.bind_eq_some_iff.mp result with ⟨afterLo, hPutLo, hPutHi⟩
    have fullExt := typed_extends_trans (stepTyped_extends accepted) later
    have digestFinal := digest_stable fullExt hSource
    have loStored := (putNative_frame hPutLo).2.1
    have hiStored := (putNative_frame hPutHi).2.1
    have loFinal := native_stable (typed_extends_trans (putNative_extends hPutHi) later)
      loStored
    have hiFinal := native_stable later hiStored
    have valid := (validDigest_iff digest).mp checked
    obtain ⟨loBound, hiBound, unpacked⟩ :=
      ConfidentialTokenMintSeedCompleteness.unpack valid
    dsimp only [Holds]
    rw [digestFinal, loFinal, hiFinal]
    exact ⟨valid, loBound, hiBound, unpacked⟩

/-- Every accepted typed step satisfies its independent row relation on any
later write-once final state. Crypto premises are the checked EvalContext
results in `stepTyped`, not a pre-supplied satisfying witness. -/
theorem stepTyped_holds_after (ctx : EvalContext) (hash : Hash)
    {s middle final : TypedState} {row : Row}
    (accepted : stepTyped ctx s row = some middle)
    (later : TypedExtends middle final) :
    Holds ctx hash (observe final) row := by
  cases row with
  | scalar instruction => exact scalar_typed_step_holds_after ctx hash accepted later
  | guardedImpact guard inputs => exact guarded_typed_step_holds_after ctx hash accepted later
  | fromCoordinates x y dst => exact fromCoordinates_holds_after ctx hash accepted later
  | intoCoordinates source x y => exact intoCoordinates_holds_after ctx hash accepted later
  | scalarFromNative value dst => exact scalarFromNative_holds_after ctx hash accepted later
  | mulGenerator source dst => exact mulGenerator_holds_after ctx hash accepted later
  | pointMul source exponent dst => exact pointMul_holds_after ctx hash accepted later
  | pointAdd a b dst => exact pointAdd_holds_after ctx hash accepted later
  | persistentHash alignment inputs dst => exact persistentHash_holds_after ctx hash accepted later
  | bytesIntoNatives source lo hi => exact bytesIntoNatives_holds_after ctx hash accepted later
  | encode source dst => exact encode_holds_after ctx hash accepted later

theorem runTyped_holds (ctx : EvalContext) (hash : Hash)
    {initial final : TypedState} {rows : List Row}
    (accepted : runTyped ctx initial rows = some final) :
    ∀ row ∈ rows, Holds ctx hash (observe final) row := by
  induction rows generalizing initial with
  | nil => simp
  | cons row rest ih =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨middle, head, tail⟩
    intro selected hMem
    rcases List.mem_cons.mp hMem with hEq | inRest
    · subst selected
      exact stepTyped_holds_after ctx hash head (runTyped_extends tail)
    · exact ih tail selected inRest

theorem runFinished_holds (ctx : EvalContext) (hash : Hash)
    {initial final : TypedState} {rows : List Row}
    (accepted : runFinished ctx initial rows = some final) :
    ∀ row ∈ rows, Holds ctx hash (observe final) row := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨middle, ran, finished⟩
  obtain ⟨same, _, _, _⟩ := finishTyped_exact_tapes finished
  subst final
  exact runTyped_holds ctx hash ran

def rowPublic (w : Assignment) : Row → List Scalar
  | .scalar (.input .public name) => [w name]
  | _ => []

def rowPrivate (w : Assignment) : Row → List Scalar
  | .scalar (.input .private name) => [w name]
  | _ => []

def rowActive (w : Assignment) : Row → List Scalar
  | .scalar (.impact guard inputs) =>
    if guard.read w = one then inputs.map (·.read w) else []
  | .guardedImpact guard inputs =>
    if w guard = one then inputs.map (·.read w) else []
  | _ => []

def rowGroups (w : Assignment) (row : Row) : List (List Scalar) :=
  (impactFields w row).toList

def rowSkips (w : Assignment) : Row → List (Option Nat)
  | .scalar (.impact guard inputs) =>
    [if guard.read w = one then none else some inputs.length]
  | .guardedImpact guard inputs =>
    [if w guard = one then none else some inputs.length]
  | _ => []

structure StepObserves (s middle final : ScalarState) (row : Row) : Prop where
  publicTape : s.publicTape = rowPublic (assignment final) row ++ middle.publicTape
  privateTape : s.privateTape = rowPrivate (assignment final) row ++ middle.privateTape
  activeTape : s.activeTape = rowActive (assignment final) row ++ middle.activeTape
  groups : middle.groups = s.groups ++ rowGroups (assignment final) row
  skips : middle.skips = s.skips ++ rowSkips (assignment final) row

theorem put_observes {s middle : ScalarState} {name : String} {value : Scalar}
    (accepted : put s name value = some middle) :
    s.publicTape = middle.publicTape ∧ s.privateTape = middle.privateTape ∧
      s.activeTape = middle.activeTape ∧ s.groups = middle.groups ∧
      s.skips = middle.skips := by
  cases h : s.memory name with
  | some _ => simp [put, h] at accepted
  | none =>
    simp [put, h] at accepted
    cases accepted
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem popInput_step_observes {s middle final : ScalarState}
    {visibility : Visibility} {name : String}
    (accepted : popInput s visibility name = some middle)
    (later : ScalarExtends middle final) :
    StepObserves s middle final (.scalar (.input visibility name)) := by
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
        obtain ⟨pub, priv, active, groups, skips⟩ := put_observes stored
        have storedAt := (put_preserves_existing stored).2.1
        have finalValue : assignment final name = value :=
          assigned_stable later (by simpa using storedAt)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [rowPublic, tape, finalValue]
        · simp [rowPrivate, priv]
        · simp [rowActive, active]
        · simp [rowGroups, impactFields, groups]
        · simp [rowSkips, skips]
  | «private» =>
    cases tape : s.privateTape with
    | nil => simp [popInput, tape] at accepted
    | cons value rest =>
      cases stored : put s name value with
      | none => simp [popInput, tape, stored] at accepted
      | some written =>
        simp [popInput, tape, stored] at accepted
        cases accepted
        obtain ⟨pub, priv, active, groups, skips⟩ := put_observes stored
        have storedAt := (put_preserves_existing stored).2.1
        have finalValue : assignment final name = value :=
          assigned_stable later (by simpa using storedAt)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [rowPublic, pub]
        · simp [rowPrivate, tape, finalValue]
        · simp [rowActive, active]
        · simp [rowGroups, impactFields, groups]
        · simp [rowSkips, skips]

theorem emitImpact_active_effect {s middle : ScalarState} {values : List Scalar}
    (accepted : emitImpact s values .true = some middle) :
    s.publicTape = middle.publicTape ∧ s.privateTape = middle.privateTape ∧
      s.activeTape = values ++ middle.activeTape ∧
      middle.groups = s.groups ++ [values] ∧
      middle.skips = s.skips ++ [none] := by
  by_cases mismatch : s.activeTape.take values.length != values
  · simp [emitImpact, mismatch] at accepted
  · by_cases exhausted : s.activeTape.length < values.length
    · simp [emitImpact, mismatch, exhausted] at accepted
    · simp [emitImpact, mismatch, exhausted] at accepted
      cases accepted
      have hPrefix : s.activeTape.take values.length = values := by
        simpa using mismatch
      refine ⟨rfl, rfl, ?_, rfl, rfl⟩
      simpa [hPrefix] using (List.take_append_drop values.length s.activeTape).symm

theorem emitImpact_inactive_effect {s middle : ScalarState} {values : List Scalar}
    (accepted : emitImpact s values .false = some middle) :
    s.publicTape = middle.publicTape ∧ s.privateTape = middle.privateTape ∧
      s.activeTape = middle.activeTape ∧
      middle.groups = s.groups ++ [List.replicate values.length zero] ∧
      middle.skips = s.skips ++ [some values.length] := by
  simp [emitImpact] at accepted
  cases accepted
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem noEvent_observes {s middle final : ScalarState} {row : Row}
    (publicEmpty : rowPublic (assignment final) row = [])
    (privateEmpty : rowPrivate (assignment final) row = [])
    (activeEmpty : rowActive (assignment final) row = [])
    (groupsEmpty : rowGroups (assignment final) row = [])
    (skipsEmpty : rowSkips (assignment final) row = [])
    (same : s.publicTape = middle.publicTape ∧
      s.privateTape = middle.privateTape ∧
      s.activeTape = middle.activeTape ∧
      s.groups = middle.groups ∧ s.skips = middle.skips) :
    StepObserves s middle final row := by
  obtain ⟨publicSame, privateSame, activeSame, groupsSame, skipsSame⟩ := same
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [publicEmpty] using publicSame
  · simpa [privateEmpty] using privateSame
  · simpa [activeEmpty] using activeSame
  · simpa [groupsEmpty] using groupsSame.symm
  · simpa [skipsEmpty] using skipsSame.symm

theorem impact_step_observes {s middle final : ScalarState}
    {guard : Operand} {inputs : List Operand}
    (accepted : step s (.scalar (.impact guard inputs)) = some middle)
    (later : ScalarExtends middle final) :
    StepObserves s middle final (.scalar (.impact guard inputs)) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨value, hRead, result⟩
  have hExt := scalar_extends_trans (step_extends accepted) later
  have guardFinal := operand_stable hExt hRead
  by_cases active : value = one
  · rcases Option.bind_eq_some_iff.mp (by simpa [active] using result) with
      ⟨fields, hFields, hEmit⟩
    obtain ⟨publicSame, privateSame, activeTape, groups, skips⟩ :=
      emitImpact_active_effect hEmit
    have fieldsFinal := readMany_stable hExt hFields
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [rowPublic] using publicSame
    · simpa [rowPrivate] using privateSame
    · simpa [rowActive, guardFinal, active, fieldsFinal] using activeTape
    · simpa [rowGroups, impactFields, guardFinal, active, fieldsFinal] using groups
    · simpa [rowSkips, guardFinal, active] using skips
  · by_cases inactive : value = zero
    · have hEmit : emitImpact s (List.replicate inputs.length zero) .false =
          some middle := by simpa [active, inactive, zero_ne_one] using result
      obtain ⟨publicSame, privateSame, activeTape, groups, skips⟩ :=
        emitImpact_inactive_effect hEmit
      have zeroNotOne : (zero : Scalar) ≠ one := by decide
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [rowPublic] using publicSame
      · simpa [rowPrivate] using privateSame
      · simpa [rowActive, guardFinal, inactive, zeroNotOne] using activeTape
      · simpa [rowGroups, impactFields, guardFinal, inactive, zeroNotOne]
          using groups
      · simpa [rowSkips, guardFinal, inactive, zeroNotOne] using skips
    · simp [active, inactive] at result

theorem guardedImpact_step_observes {s middle final : ScalarState}
    {guard : String} {inputs : List Operand}
    (accepted : step s (.guardedImpact guard inputs) = some middle)
    (later : ScalarExtends middle final) :
    StepObserves s middle final (.guardedImpact guard inputs) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨value, hRead, result⟩
  have hExt := scalar_extends_trans (step_extends accepted) later
  have guardFinal := assigned_stable hExt hRead
  by_cases active : value = one
  · rcases Option.bind_eq_some_iff.mp (by simpa [active] using result) with
      ⟨fields, hFields, hEmit⟩
    obtain ⟨publicSame, privateSame, activeTape, groups, skips⟩ :=
      emitImpact_active_effect hEmit
    have fieldsFinal := readMany_stable hExt hFields
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [rowPublic] using publicSame
    · simpa [rowPrivate] using privateSame
    · simpa [rowActive, guardFinal, active, fieldsFinal] using activeTape
    · simpa [rowGroups, impactFields, guardFinal, active, fieldsFinal] using groups
    · simpa [rowSkips, guardFinal, active] using skips
  · by_cases inactive : value = zero
    · have hEmit : emitImpact s (List.replicate inputs.length zero) .false =
          some middle := by simpa [active, inactive, zero_ne_one] using result
      obtain ⟨publicSame, privateSame, activeTape, groups, skips⟩ :=
        emitImpact_inactive_effect hEmit
      have zeroNotOne : (zero : Scalar) ≠ one := by decide
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [rowPublic] using publicSame
      · simpa [rowPrivate] using privateSame
      · simpa [rowActive, guardFinal, inactive, zeroNotOne] using activeTape
      · simpa [rowGroups, impactFields, guardFinal, inactive, zeroNotOne]
          using groups
      · simpa [rowSkips, guardFinal, inactive, zeroNotOne] using skips
    · simp [active, inactive] at result

theorem scalar_step_observes {s middle final : ScalarState}
    {instruction : Instruction}
    (accepted : step s (.scalar instruction) = some middle)
    (later : ScalarExtends middle final) :
    StepObserves s middle final (.scalar instruction) := by
  cases instruction with
  | input visibility name => exact popInput_step_observes accepted later
  | impact guard inputs => exact impact_step_observes accepted later
  | boolean operand =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨value, _, result⟩
    by_cases canonical : value = zero ∨ value = one
    · simp [canonical] at result
      cases result
      exact noEvent_observes rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp [canonical] at result
  | bits operand width =>
    cases bits_step_same accepted
    exact noEvent_observes rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
  | lessThan a b width dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨left, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨right, _, result⟩
    by_cases bounded : left.val < 2 ^ width && right.val < 2 ^ width
    · have hPut : put s dst (bit (decide (left.val < right.val))) = some middle := by
        simpa [bounded] using result
      exact noEvent_observes rfl rfl rfl rfl rfl (put_observes hPut)
    · simp [bounded] at result
  | add a b dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, hPut⟩
    exact noEvent_observes rfl rfl rfl rfl rfl (put_observes hPut)
  | mul a b dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, hPut⟩
    exact noEvent_observes rfl rfl rfl rfl rfl (put_observes hPut)
  | equal a b =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨left, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨right, _, result⟩
    by_cases same : left = right
    · simp [same] at result
      cases result
      exact noEvent_observes rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp [same] at result
  | testEq a b dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, hPut⟩
    exact noEvent_observes rfl rfl rfl rfl rfl (put_observes hPut)
  | select condition a b dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨guard, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨left, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨right, _, result⟩
    by_cases active : guard = one
    · have hPut : put s dst left = some middle := by simpa [active] using result
      exact noEvent_observes rfl rfl rfl rfl rfl (put_observes hPut)
    · by_cases inactive : guard = zero
      · have hPut : put s dst right = some middle := by
          have zeroNotOne : (zero : Scalar) ≠ one := by decide
          simpa [active, inactive, zeroNotOne] using result
        exact noEvent_observes rfl rfl rfl rfl rfl (put_observes hPut)
      · simp [active, inactive] at result
  | «assert» condition =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨value, _, result⟩
    by_cases acceptedValue : value = one
    · simp [acceptedValue] at result
      cases result
      exact noEvent_observes rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp [acceptedValue] at result
  | «output» values =>
    cases values with
    | nil =>
      simp [step] at accepted
      cases accepted
      exact noEvent_observes rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    | cons head tail => simp [step] at accepted
  | neg a dst => simp [step] at accepted
  | not a dst => simp [step] at accepted
  | hash inputs dst => simp [step] at accepted

abbrev SameScalarObservables (s middle : ScalarState) : Prop :=
  s.publicTape = middle.publicTape ∧ s.privateTape = middle.privateTape ∧
    s.activeTape = middle.activeTape ∧ s.groups = middle.groups ∧
    s.skips = middle.skips

theorem sameScalarObservables_refl (s : ScalarState) : SameScalarObservables s s :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sameScalarObservables_trans {a b c : ScalarState}
    (ab : SameScalarObservables a b) (bc : SameScalarObservables b c) :
    SameScalarObservables a c := by
  obtain ⟨ap, av, aa, ag, askip⟩ := ab
  obtain ⟨bp, bv, ba, bg, bs⟩ := bc
  exact ⟨ap.trans bp, av.trans bv, aa.trans ba, ag.trans bg, askip.trans bs⟩

theorem putNative_observes {s middle : TypedState} {name : String}
    {value : Scalar} (accepted : putNative s name value = some middle) :
    SameScalarObservables s.scalar middle.scalar := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨scalar, hPut, result⟩
  cases result
  exact put_observes hPut

theorem putPoint_observes {s middle : TypedState} {name : String}
    {value : Nat × Nat} (accepted : putPoint s name value = some middle) :
    SameScalarObservables s.scalar middle.scalar := by
  have scalarEq := (putPoint_frame accepted).2.2.1
  simpa [scalarEq] using sameScalarObservables_refl s.scalar

theorem putExponent_observes {s middle : TypedState} {name : String}
    {value : Fin Jubjub.scalarOrder}
    (accepted : putExponent s name value = some middle) :
    SameScalarObservables s.scalar middle.scalar := by
  cases h : s.exponent name with
  | some _ => simp [putExponent, h] at accepted
  | none =>
    simp [putExponent, h] at accepted
    cases accepted
    exact sameScalarObservables_refl _

theorem putDigest_observes {s middle : TypedState} {name : String}
    {value : List Nat} (accepted : putDigest s name value = some middle) :
    SameScalarObservables s.scalar middle.scalar := by
  cases h : s.digest name with
  | some _ => simp [putDigest, h] at accepted
  | none =>
    simp [putDigest, h] at accepted
    cases accepted
    exact sameScalarObservables_refl _

theorem stepTyped_observes {ctx : EvalContext} {s middle final : TypedState}
    {row : Row} (accepted : stepTyped ctx s row = some middle)
    (later : TypedExtends middle final) :
    StepObserves s.scalar middle.scalar final.scalar row := by
  cases row with
  | scalar instruction =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨scalar, executed, result⟩
    cases result
    exact scalar_step_observes executed later.scalar
  | guardedImpact guard inputs =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨scalar, executed, result⟩
    cases result
    exact guardedImpact_step_observes executed later.scalar
  | fromCoordinates x y dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, result⟩
    split at result
    · split at result
      · exact noEvent_observes rfl rfl rfl rfl rfl (putPoint_observes result)
      · cases result
    · cases result
  | intoCoordinates source x y =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, result⟩
    split at result
    · cases result
    · rcases Option.bind_eq_some_iff.mp result with ⟨afterX, first, second⟩
      exact noEvent_observes rfl rfl rfl rfl rfl
        (sameScalarObservables_trans (putNative_observes first)
          (putNative_observes second))
  | scalarFromNative value dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, result⟩
    exact noEvent_observes rfl rfl rfl rfl rfl (putExponent_observes result)
  | mulGenerator source dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, result⟩
    split at result
    · exact noEvent_observes rfl rfl rfl rfl rfl (putPoint_observes result)
    · cases result
  | pointMul point exponent dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, result⟩
    split at result
    · cases result
    · rcases Option.bind_eq_some_iff.mp result with ⟨_, _, result⟩
      split at result
      · exact noEvent_observes rfl rfl rfl rfl rfl (putPoint_observes result)
      · cases result
  | pointAdd a b dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, result⟩
    split at result
    · cases result
    · rcases Option.bind_eq_some_iff.mp result with ⟨_, _, result⟩
      split at result
      · exact noEvent_observes rfl rfl rfl rfl rfl (putPoint_observes result)
      · cases result
  | persistentHash alignment inputs dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, result⟩
    split at result
    · exact noEvent_observes rfl rfl rfl rfl rfl (putDigest_observes result)
    · cases result
  | bytesIntoNatives source lo hi =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, result⟩
    split at result
    · cases result
    · rcases Option.bind_eq_some_iff.mp result with ⟨afterLo, first, second⟩
      exact noEvent_observes rfl rfl rfl rfl rfl
        (sameScalarObservables_trans (putNative_observes first)
          (putNative_observes second))
  | encode source dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, result⟩
    exact noEvent_observes rfl rfl rfl rfl rfl (putNative_observes result)

theorem runTyped_observes {ctx : EvalContext} {initial final : TypedState}
    {rows : List Row} (accepted : runTyped ctx initial rows = some final) :
    initial.scalar.publicTape =
      rows.flatMap (rowPublic (assignment final.scalar)) ++ final.scalar.publicTape ∧
    initial.scalar.privateTape =
      rows.flatMap (rowPrivate (assignment final.scalar)) ++ final.scalar.privateTape ∧
    initial.scalar.activeTape =
      rows.flatMap (rowActive (assignment final.scalar)) ++ final.scalar.activeTape ∧
    final.scalar.groups = initial.scalar.groups ++
      rows.flatMap (rowGroups (assignment final.scalar)) ∧
    final.scalar.skips = initial.scalar.skips ++
      rows.flatMap (rowSkips (assignment final.scalar)) := by
  induction rows generalizing initial with
  | nil =>
    simp [runTyped] at accepted
    cases accepted
    simp
  | cons row rest ih =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨middle, head, tail⟩
    obtain ⟨headPublic, headPrivate, headActive, headGroups, headSkips⟩ :=
      stepTyped_observes head (runTyped_extends tail)
    obtain ⟨tailPublic, tailPrivate, tailActive, tailGroups, tailSkips⟩ := ih tail
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [headPublic, tailPublic]
      simp [List.append_assoc]
    · rw [headPrivate, tailPrivate]
      simp [List.append_assoc]
    · rw [headActive, tailActive]
      simp [List.append_assoc]
    · rw [tailGroups, headGroups]
      simp [List.append_assoc]
    · rw [tailSkips, headSkips]
      simp [List.append_assoc]

theorem publicRows_eq (w : Assignment) (rows : List Row) :
    rows.flatMap (rowPublic w) = (inputNames rows .public).map w := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    cases row with
    | scalar instruction =>
      cases instruction <;> simp [rowPublic, inputNames, ih]
      case input visibility name =>
        cases visibility with
        | «public» =>
          have check : (Visibility.public == Visibility.public) = .true := by decide
          simp [List.filterMap, check]
        | «private» =>
          have check : (Visibility.private == Visibility.public) = .false := by decide
          simp [List.filterMap, check]
    | guardedImpact guard inputs => simp [rowPublic, inputNames, ih]
    | fromCoordinates x y dst => simp [rowPublic, inputNames, ih]
    | intoCoordinates source x y => simp [rowPublic, inputNames, ih]
    | scalarFromNative value dst => simp [rowPublic, inputNames, ih]
    | mulGenerator source dst => simp [rowPublic, inputNames, ih]
    | pointMul source exponent dst => simp [rowPublic, inputNames, ih]
    | pointAdd a b dst => simp [rowPublic, inputNames, ih]
    | persistentHash alignment inputs dst => simp [rowPublic, inputNames, ih]
    | bytesIntoNatives source lo hi => simp [rowPublic, inputNames, ih]
    | encode source dst => simp [rowPublic, inputNames, ih]

theorem privateRows_eq (w : Assignment) (rows : List Row) :
    rows.flatMap (rowPrivate w) = (inputNames rows .private).map w := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    cases row with
    | scalar instruction =>
      cases instruction <;> simp [rowPrivate, inputNames, ih]
      case input visibility name =>
        cases visibility with
        | «public» =>
          have check : (Visibility.public == Visibility.private) = .false := by decide
          simp [List.filterMap, check]
        | «private» =>
          have check : (Visibility.private == Visibility.private) = .true := by decide
          simp [List.filterMap, check]
    | guardedImpact guard inputs => simp [rowPrivate, inputNames, ih]
    | fromCoordinates x y dst => simp [rowPrivate, inputNames, ih]
    | intoCoordinates source x y => simp [rowPrivate, inputNames, ih]
    | scalarFromNative value dst => simp [rowPrivate, inputNames, ih]
    | mulGenerator source dst => simp [rowPrivate, inputNames, ih]
    | pointMul source exponent dst => simp [rowPrivate, inputNames, ih]
    | pointAdd a b dst => simp [rowPrivate, inputNames, ih]
    | persistentHash alignment inputs dst => simp [rowPrivate, inputNames, ih]
    | bytesIntoNatives source lo hi => simp [rowPrivate, inputNames, ih]
    | encode source dst => simp [rowPrivate, inputNames, ih]

theorem impactRows_eq (w : Assignment) (rows : List Row) :
    rows.flatMap (rowGroups w) = rows.filterMap (impactFields w) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    cases h : impactFields w row with
    | none => simp [rowGroups, h, ih]
    | some group => simp [rowGroups, h, ih]

theorem rowSkips_eq (w : Assignment) (row : Row) :
    rowSkips w row = (impactSkip w row).toList := by
  cases row with
  | scalar instruction => cases instruction <;> rfl
  | guardedImpact guard inputs => rfl
  | fromCoordinates x y dst => rfl
  | intoCoordinates source x y => rfl
  | scalarFromNative value dst => rfl
  | mulGenerator source dst => rfl
  | pointMul source exponent dst => rfl
  | pointAdd a b dst => rfl
  | persistentHash alignment inputs dst => rfl
  | bytesIntoNatives source lo hi => rfl
  | encode source dst => rfl

theorem skipRows_eq (w : Assignment) (rows : List Row) :
    rows.flatMap (rowSkips w) = rows.filterMap (impactSkip w) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [List.flatMap_cons, rowSkips_eq, ih]
    cases h : impactSkip w row with
    | none => simp [h, List.filterMap]
    | some skip => simp [h, List.filterMap]

theorem runFinished_observes {ctx : EvalContext} {initial final : TypedState}
    {rows : List Row} (accepted : runFinished ctx initial rows = some final) :
    initial.scalar.publicTape = (inputNames rows .public).map (observe final).native ∧
    initial.scalar.privateTape = (inputNames rows .private).map (observe final).native ∧
    initial.scalar.activeTape = rows.flatMap (rowActive (observe final).native) ∧
    final.scalar.groups = initial.scalar.groups ++
      rows.filterMap (impactFields (observe final).native) ∧
    final.scalar.skips = initial.scalar.skips ++
      rows.filterMap (impactSkip (observe final).native) := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨middle, ran, finished⟩
  obtain ⟨same, publicEmpty, privateEmpty, activeEmpty⟩ :=
    finishTyped_exact_tapes finished
  subst final
  obtain ⟨publicTape, privateTape, activeTape, groups, skips⟩ := runTyped_observes ran
  simp only [publicEmpty, privateEmpty, activeEmpty, List.append_nil] at publicTape privateTape activeTape
  rw [publicRows_eq] at publicTape
  rw [privateRows_eq] at privateTape
  rw [impactRows_eq] at groups
  rw [skipRows_eq] at skips
  exact ⟨publicTape, privateTape, activeTape, groups, skips⟩

/-- Host admission binds the call header and three ordered input streams to
the processor's initial state. Header wires must already be present; the
processor computes all later wires itself. -/
structure Admission (program : MintProgram) (initial : TypedState)
    (args : List Scalar) (streams : InputStreams) (active : List Scalar) : Prop where
  argumentStored : ∀ name ∈ program.arguments,
    ∃ value, initial.scalar.memory name = some value
  arguments : program.arguments.map (observe initial).native = args
  publicTape : initial.scalar.publicTape = streams.publicValues
  privateTape : initial.scalar.privateTape = streams.privateValues
  activeTape : initial.scalar.activeTape = active
  groupsEmpty : initial.scalar.groups = []
  skipsEmpty : initial.scalar.skips = []

/-- A successful run from admitted inputs yields the independent full mint
relation and exact active-field and skip-marker observations. The curve and
hash oracles are the EvalContext operations checked by each accepted step. -/
theorem runFinished_satisfies (ctx : EvalContext) (hash : Hash)
    (program : MintProgram) (initial final : TypedState)
    (args : List Scalar) (streams : InputStreams) (active : List Scalar)
    (modulus : ctx.modulus = Field.modulus)
    (admitted : Admission program initial args streams active)
    (accepted : runFinished ctx initial program.rows = some final) :
    ConfidentialTokenMintNativeMeaning.Satisfies ctx hash program (observe final)
      args streams final.scalar.groups ∧
    active = program.rows.flatMap (rowActive (observe final).native) ∧
    final.scalar.skips = program.rows.filterMap (impactSkip (observe final).native) := by
  obtain ⟨publicTape, privateTape, activeTape, groups, skips⟩ :=
    runFinished_observes accepted
  have memoryExt := (runFinished_extends accepted).scalar
  have argumentValues : program.arguments.map (observe final).native = args := by
    calc
      program.arguments.map (observe final).native =
          program.arguments.map (observe initial).native := by
        apply List.map_congr_left
        intro name hMem
        obtain ⟨value, stored⟩ := admitted.argumentStored name hMem
        simp [observe, memoryExt name value stored, stored]
      _ = args := admitted.arguments
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨modulus, ?_, argumentValues, ?_, ?_, ?_⟩
    · exact runFinished_holds ctx hash accepted
    · exact publicTape.symm.trans admitted.publicTape
    · exact privateTape.symm.trans admitted.privateTape
    · simpa [admitted.groupsEmpty] using groups.symm
  · exact admitted.activeTape.symm.trans activeTape
  · simpa [admitted.skipsEmpty] using skips

/-- Instantiation for the decoded 317-row artifact. The theorem is conditional
on an admitted state and a successful processor run; no Rust witness VM or
source-to-ledger equivalence is assumed. -/
theorem checked_run_satisfies {bytes : ArtifactBytes.Bytes}
    (program : MintProgram) (ctx : EvalContext) (hash : Hash)
    (initial final : TypedState) (args : List Scalar)
    (streams : InputStreams) (active : List Scalar)
    (checked : checkedArtifact bytes = .true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok program)
    (modulus : ctx.modulus = Field.modulus)
    (admitted : Admission program initial args streams active)
    (accepted : runFinished ctx initial program.rows = some final) :
    program.rows.length = 317 ∧ coverage program = .true ∧
    (program.rows.drop 87).take 4 = typedRows ∧
    ConfidentialTokenMintNativeMeaning.Satisfies ctx hash program (observe final)
      args streams final.scalar.groups ∧
    active = program.rows.flatMap (rowActive (observe final).native) ∧
    final.scalar.skips = program.rows.filterMap (impactSkip (observe final).native) := by
  obtain ⟨found, sameDecode, count, covered, _, _, typed⟩ :=
    checkedArtifact_sound checked
  rw [decoded] at sameDecode
  cases Except.ok.inj sameDecode
  obtain ⟨sat, activeFields, skipMarkers⟩ :=
    runFinished_satisfies ctx hash program initial final args streams active
      modulus admitted accepted
  exact ⟨count, covered, typed, sat, activeFields, skipMarkers⟩

end OpenZeppelinPort.ConfidentialTokenMintProcessorSound
