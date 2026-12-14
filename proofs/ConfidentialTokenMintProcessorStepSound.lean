import proofs.ConfidentialTokenMintProcessorTyped

/-! Local soundness and frame rules for computed mint processor rows. The
premises are input lookups and qualified oracle results, never an arbitrary
satisfying assignment. -/

namespace OpenZeppelinPort.ConfidentialTokenMintProcessorStepSound

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintProcessorScalar ConfidentialTokenMintProcessorTyped

theorem readOperand_observe (s : TypedState) (operand : Operand) (value : Scalar)
    (hRead : readOperand s.scalar operand = some value) :
    operand.read (observe s).native = value := by
  cases operand with
  | immediate literal =>
    simp [readOperand] at hRead
    cases hRead
    rfl
  | reference name =>
    simp only [readOperand] at hRead
    simp [Operand.read, observe, hRead]

theorem putPoint_frame {s next : TypedState} {name : String} {point : Nat × Nat}
    (accepted : putPoint s name point = some next) :
    s.point name = none ∧ next.point name = some point ∧ next.scalar = s.scalar ∧
      next.exponent = s.exponent ∧ next.digest = s.digest ∧
      ∀ other, other ≠ name → next.point other = s.point other := by
  cases h : s.point name with
  | some _ => simp [putPoint, h] at accepted
  | none =>
    simp [putPoint, h] at accepted
    cases accepted
    refine ⟨rfl, by simp, rfl, rfl, rfl, ?_⟩
    intro other different
    simp [different]

theorem putNative_frame {s next : TypedState} {name : String} {value : Scalar}
    (accepted : putNative s name value = some next) :
    s.scalar.memory name = none ∧ next.scalar.memory name = some value ∧
      next.point = s.point ∧ next.exponent = s.exponent ∧ next.digest = s.digest ∧
      ∀ other, other ≠ name → next.scalar.memory other = s.scalar.memory other := by
  cases h : put s.scalar name value with
  | none => simp [putNative, h] at accepted
  | some written =>
    simp [putNative, h] at accepted
    cases accepted
    obtain ⟨fresh, stored, frame⟩ := put_preserves_existing h
    exact ⟨fresh, stored, rfl, rfl, rfl, frame⟩

theorem fromCoordinates_computed (ctx : EvalContext) (hash : Hash)
    (s next : TypedState) (x y : Operand) (dst : String) (a b : Scalar)
    (point : Nat × Nat)
    (readX : readOperand s.scalar x = some a)
    (readY : readOperand s.scalar y = some b)
    (oracle : ctx.jubjub.fromCoordinates a.val b.val = .ok point)
    (same : point = (a.val, b.val)) (valid : ValidPoint ctx point)
    (accepted : stepTyped ctx s (.fromCoordinates x y dst) = some next) :
    Holds ctx hash (observe next) (.fromCoordinates x y dst) := by
  have checked := (validPoint_iff ctx point).mpr valid
  have hWrite : putPoint s dst point = some next := by
    have h := accepted
    simp [stepTyped, readX, readY, oracle, same, Except.toOption] at h
    simpa [same] using h.2
  obtain ⟨_, destination, scalarEq, _, _, _⟩ := putPoint_frame hWrite
  have xValue := readOperand_observe s x a readX
  have yValue := readOperand_observe s y b readY
  have xNext : x.read (observe next).native = a := by simpa [observe, scalarEq] using xValue
  have yNext : y.read (observe next).native = b := by simpa [observe, scalarEq] using yValue
  simp only [Holds]
  rw [xNext, yNext]
  simpa [observe, destination, same] using And.intro oracle valid

theorem intoCoordinates_computed (ctx : EvalContext) (hash : Hash)
    (s next : TypedState) (source x y : String) (point : Nat × Nat)
    (sourcePoint : s.point source = some point) (valid : ValidPoint ctx point)
    (accepted : stepTyped ctx s (.intoCoordinates source x y) = some next) :
    Holds ctx hash (observe next) (.intoCoordinates source x y) := by
  have checked := (validPoint_iff ctx point).mpr valid
  have steps : (putNative s x (scalar point.1)).bind
      (fun mid => putNative mid y (scalar point.2)) = some next := by
    simpa [stepTyped, sourcePoint, checked] using accepted
  cases first : putNative s x (scalar point.1) with
  | none => simp [first] at steps
  | some mid =>
    have second : putNative mid y (scalar point.2) = some next := by
      simpa [first] using steps
    obtain ⟨_, firstValue, firstPoint, _, _, _⟩ := putNative_frame first
    obtain ⟨freshY, secondValue, secondPoint, _, _, secondFrame⟩ := putNative_frame second
    have different : x ≠ y := by
      intro same
      rw [same] at firstValue
      rw [firstValue] at freshY
      cases freshY
    have finalX : next.scalar.memory x = some (scalar point.1) := by
      rw [secondFrame x different, firstValue]
    have finalPoint : next.point source = some point := by
      rw [secondPoint, firstPoint, sourcePoint]
    have xBound := scalar_no_wrap point.1 valid.1
    have yBound := scalar_no_wrap point.2 valid.2.1
    simp [Holds, observe, finalX, secondValue, finalPoint, xBound, yBound,
      valid]

theorem pointMul_computed (ctx : EvalContext) (hash : Hash)
    (s next : TypedState) (source exponentName dst : String)
    (point result : Nat × Nat) (exponent : Fin Jubjub.scalarOrder)
    (sourcePoint : s.point source = some point)
    (sourceExponent : s.exponent exponentName = some exponent)
    (pointValid : ValidPoint ctx point)
    (oracle : ctx.jubjub.mul point exponent.val = .ok result)
    (resultValid : ValidPoint ctx result)
    (accepted : stepTyped ctx s (.pointMul source exponentName dst) = some next) :
    Holds ctx hash (observe next) (.pointMul source exponentName dst) := by
  have checkedPoint := (validPoint_iff ctx point).mpr pointValid
  have checkedResult := (validPoint_iff ctx result).mpr resultValid
  have hWrite : putPoint s dst result = some next := by
    simpa [stepTyped, sourcePoint, sourceExponent, oracle, checkedPoint,
      checkedResult, Except.toOption] using accepted
  obtain ⟨fresh, destination, _, exponentFrame, _, pointFrame⟩ := putPoint_frame hWrite
  have distinct : source ≠ dst := by
    intro same
    rw [same, fresh] at sourcePoint
    cases sourcePoint
  have sourceFinal : next.point source = some point := by
    rw [pointFrame source distinct, sourcePoint]
  have exponentFinal : next.exponent exponentName = some exponent := by
    rw [exponentFrame, sourceExponent]
  simp [Holds, observe, sourceFinal, exponentFinal, destination, oracle,
    pointValid, resultValid]

theorem pointAdd_computed (ctx : EvalContext) (hash : Hash)
    (s next : TypedState) (a b dst : String)
    (left right result : Nat × Nat)
    (leftRead : s.point a = some left) (rightRead : s.point b = some right)
    (leftValid : ValidPoint ctx left) (rightValid : ValidPoint ctx right)
    (oracle : ctx.jubjub.add left right = .ok result)
    (resultValid : ValidPoint ctx result)
    (accepted : stepTyped ctx s (.pointAdd a b dst) = some next) :
    Holds ctx hash (observe next) (.pointAdd a b dst) := by
  have checkedLeft := (validPoint_iff ctx left).mpr leftValid
  have checkedRight := (validPoint_iff ctx right).mpr rightValid
  have checkedResult := (validPoint_iff ctx result).mpr resultValid
  have hWrite : putPoint s dst result = some next := by
    simpa [stepTyped, leftRead, rightRead, oracle, checkedLeft, checkedRight,
      checkedResult, Except.toOption] using accepted
  obtain ⟨fresh, destination, _, _, _, pointFrame⟩ := putPoint_frame hWrite
  have distinctA : a ≠ dst := by
    intro same
    rw [same, fresh] at leftRead
    cases leftRead
  have distinctB : b ≠ dst := by
    intro same
    rw [same, fresh] at rightRead
    cases rightRead
  have leftFinal : next.point a = some left := by rw [pointFrame a distinctA, leftRead]
  have rightFinal : next.point b = some right := by rw [pointFrame b distinctB, rightRead]
  simp [Holds, observe, leftFinal, rightFinal, destination, oracle,
    leftValid, rightValid, resultValid]

theorem encode_computed (ctx : EvalContext) (hash : Hash)
    (s next : TypedState) (source dst : String) (exponent : Fin Jubjub.scalarOrder)
    (sourceExponent : s.exponent source = some exponent)
    (accepted : stepTyped ctx s (.encode source dst) = some next) :
    Holds ctx hash (observe next) (.encode source dst) := by
  have hWrite : putNative s dst (scalar exponent.val) = some next := by
    simpa [stepTyped, sourceExponent] using accepted
  obtain ⟨_, destination, _, exponentFrame, _, _⟩ := putNative_frame hWrite
  have sourceFinal : next.exponent source = some exponent := by
    rw [exponentFrame, sourceExponent]
  have bound : exponent.val < Field.modulus := Nat.lt_trans exponent.isLt (by decide)
  have noWrap := scalar_no_wrap exponent.val bound
  simp [Holds, observe, destination, sourceFinal, noWrap]

theorem mismatched_coordinates_rejected (ctx : EvalContext) (s : TypedState)
    (x y : Operand) (dst : String) (a b : Scalar) (point : Nat × Nat)
    (readX : readOperand s.scalar x = some a)
    (readY : readOperand s.scalar y = some b)
    (oracle : ctx.jubjub.fromCoordinates a.val b.val = .ok point)
    (mismatch : point ≠ (a.val, b.val)) :
    stepTyped ctx s (.fromCoordinates x y dst) = none := by
  simp [stepTyped, readX, readY, oracle, mismatch, Except.toOption]

theorem invalid_coordinate_point_rejected (ctx : EvalContext) (s : TypedState)
    (x y : Operand) (dst : String) (a b : Scalar) (point : Nat × Nat)
    (readX : readOperand s.scalar x = some a)
    (readY : readOperand s.scalar y = some b)
    (oracle : ctx.jubjub.fromCoordinates a.val b.val = .ok point)
    (invalid : ¬ValidPoint ctx point) :
    stepTyped ctx s (.fromCoordinates x y dst) = none := by
  have checked : validPoint ctx point = .false := by
    cases h : validPoint ctx point <;> simp_all [validPoint_iff]
  simp [stepTyped, readX, readY, oracle, checked, Except.toOption]

theorem failed_point_add_rejected (ctx : EvalContext) (s : TypedState)
    (a b dst : String) (left right : Nat × Nat) (reason : String)
    (leftRead : s.point a = some left) (rightRead : s.point b = some right)
    (leftValid : ValidPoint ctx left) (rightValid : ValidPoint ctx right)
    (failed : ctx.jubjub.add left right = .error reason) :
    stepTyped ctx s (.pointAdd a b dst) = none := by
  have checkedLeft := (validPoint_iff ctx left).mpr leftValid
  have checkedRight := (validPoint_iff ctx right).mpr rightValid
  simp [stepTyped, leftRead, rightRead, checkedLeft, checkedRight,
    failed, Except.toOption]

theorem occupied_point_rejected (ctx : EvalContext) (s : TypedState)
    (x y : Operand) (dst : String) (a b : Scalar) (old : Nat × Nat)
    (readX : readOperand s.scalar x = some a)
    (readY : readOperand s.scalar y = some b)
    (occupied : s.point dst = some old) :
    stepTyped ctx s (.fromCoordinates x y dst) = none := by
  simp [stepTyped, readX, readY, putPoint, occupied, Except.toOption]

theorem missing_encode_exponent_rejected (ctx : EvalContext) (s : TypedState)
    (source dst : String) (missing : s.exponent source = none) :
    stepTyped ctx s (.encode source dst) = none := by
  simp [stepTyped, missing]

end OpenZeppelinPort.ConfidentialTokenMintProcessorStepSound
