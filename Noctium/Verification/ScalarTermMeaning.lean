import Noctium.Backend.NativeExpected
import Noctium.ScalarPolicy
import Noctium.Verification.NativeRelation

namespace Noctium.Backend.Native

theorem conditionalSwapHash_shape (terms : List Term) (result : Term)
    (recognized : conditionalSwapHash? terms = some result) :
    ∃ condition left right,
      terms = [.select condition left right, .select condition right left] ∧
        result = .unary "transient_hash_conditional_swap" (.select condition left right) := by
  unfold conditionalSwapHash? at recognized
  split at recognized
  next condition left right otherCondition otherLeft otherRight =>
    split at recognized
    next mirrored =>
      have comparisons : ((condition == otherCondition) = true ∧ (left == otherRight) = true) ∧
          (right == otherLeft) = true := by simpa only [Bool.and_eq_true] using mirrored
      have conditionEq : condition = otherCondition := eq_of_beq comparisons.1.1
      have leftEq : left = otherRight := eq_of_beq comparisons.1.2
      have rightEq : right = otherLeft := eq_of_beq comparisons.2
      cases conditionEq
      cases leftEq
      cases rightEq
      cases recognized
      exact ⟨condition, left, right, rfl, rfl⟩
    next => contradiction
  next => contradiction

end Noctium.Backend.Native

namespace Noctium.Verification.ScalarTermMeaning

open Backend.Native NativeRelation

/-- Interpret the scalar fragment of a native meaning term. Byte vectors and
unknown operations have no scalar interpretation. -/
def interpret? (hash : Hash) (inputs : Assignment) : Term → Option Scalar
  | .constant value => some (scalar value)
  | .input name => some (inputs name)
  | .unary "transient_hash_conditional_swap" (.select condition left right) => do
    let condition ← interpret? hash inputs condition
    let left ← interpret? hash inputs left
    let right ← interpret? hash inputs right
    if condition = one then some (hash [left, right])
    else some (hash [right, left])
  | .unary opcode value => do
    let value ← interpret? hash inputs value
    if opcode == "neg" then some (scalar (Field.modulus - value.val))
    else if opcode == "not" then some (bit (decide (value = zero)))
    else if opcode == "copy" then some value
    else none
  | .binary opcode left right => do
    let left ← interpret? hash inputs left
    let right ← interpret? hash inputs right
    if opcode == "add" then some (scalar (left.val + right.val))
    else if opcode == "mul" then some (scalar (left.val * right.val))
    else if opcode == "test_eq" then some (bit (decide (left = right)))
    else if opcode.startsWith "less_than:" then some (bit (decide (left.val < right.val)))
    else none
  | .select condition yes no => do
    let condition ← interpret? hash inputs condition
    if condition = one then interpret? hash inputs yes
    else interpret? hash inputs no
  | .hash values => do
    let values ← values.mapM (interpret? hash inputs)
    some (hash values)
  | _ => none

/-- A recognized conditional-swap marker has the same scalar meaning as the
two mirrored select terms inside the hash. Both arms are interpreted before
the condition chooses their hash order. -/
theorem interpret?_conditionalSwapHash (hash : Hash) (inputs : Assignment)
    {terms : List Term} {result : Term}
    (recognized : Backend.Native.conditionalSwapHash? terms = some result) :
    interpret? hash inputs result = interpret? hash inputs (.hash terms) := by
  obtain ⟨condition, left, right, termsEq, resultEq⟩ :=
    Backend.Native.conditionalSwapHash_shape terms result recognized
  subst terms
  subst result
  cases conditionEval : interpret? hash inputs condition with
  | none => simp [interpret?, conditionEval]
  | some conditionValue =>
    by_cases conditionIsOne : conditionValue = one
    · cases leftEval : interpret? hash inputs left with
      | none => simp [interpret?, conditionEval, conditionIsOne, leftEval]
      | some leftValue =>
        cases rightEval : interpret? hash inputs right with
        | none => simp [interpret?, conditionEval, conditionIsOne, leftEval, rightEval]
        | some rightValue =>
          simp [interpret?, conditionEval, conditionIsOne, leftEval, rightEval]
    · cases leftEval : interpret? hash inputs left with
      | none => simp [interpret?, conditionEval, conditionIsOne, leftEval]
      | some leftValue =>
        cases rightEval : interpret? hash inputs right with
        | none => simp [interpret?, conditionEval, conditionIsOne, leftEval, rightEval]
        | some rightValue =>
          simp [interpret?, conditionEval, conditionIsOne, leftEval, rightEval]

@[simp] theorem interpret_copyTerm (hash : Hash) (inputs : Assignment) (term : Term) :
    interpret? hash inputs (Backend.Native.copyTerm term) = interpret? hash inputs term := by
  unfold Backend.Native.copyTerm
  split <;> simp [interpret?]

theorem interpret_writtenZero (hash : Hash) (inputs : Assignment) {term : Term}
    (zero : Backend.Native.isWrittenZero term = true) :
    interpret? hash inputs term = some (scalar 0) := by
  unfold Backend.Native.isWrittenZero at zero
  split at zero <;> simp_all [interpret?]

/-- Folding a select with equal arms or written zeros preserves its scalar meaning. -/
theorem interpret_selectTerm (hash : Hash) (inputs : Assignment)
    (condition yes no : Term)
    (conditionInterprets : ∃ value, interpret? hash inputs condition = some value) :
    interpret? hash inputs (Backend.Native.selectTerm condition yes no) =
      interpret? hash inputs (.select condition yes no) := by
  rcases conditionInterprets with ⟨conditionValue, conditionMeaning⟩
  by_cases equal : Term.equal yes no
  · have armsEqual : yes = no := (Term.equal_iff yes no).mp equal
    subst no
    simp [Backend.Native.selectTerm, equal, interpret?, conditionMeaning]
  · by_cases zeros : Backend.Native.isWrittenZero yes && Backend.Native.isWrittenZero no
    · have both := Bool.and_eq_true_iff.mp zeros
      simp [Backend.Native.selectTerm, equal, both.1, both.2, interpret?, conditionMeaning,
        interpret_writtenZero hash inputs both.1, interpret_writtenZero hash inputs both.2]
    · simp [Backend.Native.selectTerm, equal, zeros, interpret?, conditionMeaning]

/-- A term belongs to the scalar meaning domain only when evaluation succeeds. -/
def Supported (hash : Hash) (inputs : Assignment) (term : Term) : Prop :=
  ∃ value, interpret? hash inputs term = some value

/-- Scalar bounds and assertions are meaningful only when every referenced term
has a scalar interpretation. -/
def Requirements (hash : Hash) (inputs : Assignment) (normalized : Normalized) : Prop :=
  (∀ requirement ∈ normalized.bounds,
    ∃ value, interpret? hash inputs requirement.1 = some value ∧ value.val ≤ requirement.2) ∧
  (∀ term ∈ normalized.assertions, interpret? hash inputs term = some one)

/-- A normalized scalar value carries its checked scalar interpretation and all
partial-operation obligations from normalization. -/
def Represents (hash : Hash) (inputs : Assignment) (normalized : Normalized)
    (value : Scalar) : Prop :=
  Requirements hash inputs normalized ∧ interpret? hash inputs normalized.term = some value

@[simp] theorem interpret_constant (hash : Hash) (inputs : Assignment) (value : Nat) :
    interpret? hash inputs (.constant value) = some (scalar value) := by simp [interpret?]

private theorem scalar_add_mod (left right : Nat) :
    scalar ((scalar left).val + (scalar right).val) = scalar (left + right) := by
  apply Fin.ext
  change ((left % Field.modulus + right % Field.modulus) % Field.modulus) =
    ((left + right) % Field.modulus)
  exact (Nat.add_mod left right Field.modulus).symm

private theorem scalar_mul_mod (left right : Nat) :
    scalar ((scalar left).val * (scalar right).val) = scalar (left * right) := by
  apply Fin.ext
  change ((left % Field.modulus * (right % Field.modulus)) % Field.modulus) =
    ((left * right) % Field.modulus)
  exact (Nat.mul_mod left right Field.modulus).symm

private theorem littleEndian_eq_zero_of_all_zero (values : List Nat)
    (allZero : ∀ value ∈ values, value = 0) :
    Backend.Native.littleEndian values = 0 := by
  induction values with
  | nil => rfl
  | cons first rest ih =>
    have firstZero := allZero first (by simp)
    have restZero : ∀ value ∈ rest, value = 0 := by
      intro value member
      exact allZero value (List.Mem.tail first member)
    simp [Backend.Native.littleEndian, firstZero, ih restZero]

private theorem allLiteralZeroTerms_constants_iff (values : List Nat) :
    Backend.Native.allLiteralZeroTerms (values.map Term.constant) = true ↔
      ∀ value ∈ values, value = 0 := by
  induction values with
  | nil => simp [Backend.Native.allLiteralZeroTerms]
  | cons value rest ih =>
    cases value <;> simp [Backend.Native.allLiteralZeroTerms, ih]

private theorem scalar_mul_left_mod (left right : Nat) :
    scalar (left % Field.modulus * right) = scalar (left * right) := by
  apply Fin.ext
  simp [scalar, Nat.mul_mod]

private theorem scalar_add_value (left right : Nat) :
    scalar left + scalar right = scalar (left + right) := by
  apply Fin.ext
  change ((left % Field.modulus + right % Field.modulus) % Field.modulus) =
    ((left + right) % Field.modulus)
  exact (Nat.add_mod left right Field.modulus).symm

private theorem scalar_mul_value (left right : Nat) :
    scalar left * scalar right = scalar (left * right) := by
  apply Fin.ext
  change (((left % Field.modulus) * (right % Field.modulus)) % Field.modulus) =
    ((left * right) % Field.modulus)
  exact (Nat.mul_mod left right Field.modulus).symm

private theorem interpret_packByteScale (hash : Hash) (inputs : Assignment)
    (zeroCount : Nat) (term : Term) (value : Nat)
    (meaning : interpret? hash inputs term = some (scalar value)) :
    interpret? hash inputs
      (if zeroCount == 0 then term else
        .binary "mul" (.constant (256 ^ zeroCount % Field.modulus)) term) =
      some (scalar (256 ^ zeroCount * value)) := by
  by_cases zero : zeroCount = 0
  · subst zeroCount
    simp [meaning]
  · have nonzero : (zeroCount == 0) = false := by simp [zero]
    simp [interpret?, nonzero, meaning, scalar_mul_mod, scalar_mul_left_mod]

private theorem scalar_littleEndian_cons (first : Nat) (rest : List Nat) :
    scalar (Backend.Native.littleEndian (first :: rest)) =
      scalar first + scalar 256 * scalar (Backend.Native.littleEndian rest) := by
  simp only [Backend.Native.littleEndian]
  calc
    scalar (first + 256 * Backend.Native.littleEndian rest) =
        scalar first + scalar (256 * Backend.Native.littleEndian rest) :=
      (scalar_add_value _ _).symm
    _ = scalar first + scalar 256 * scalar (Backend.Native.littleEndian rest) := by
      rw [scalar_mul_value]

private theorem scalar_littleEndian_cons_of_zero (first : Nat) (rest : List Nat)
    (restZero : scalar (Backend.Native.littleEndian rest) = zero) :
    scalar (Backend.Native.littleEndian (first :: rest)) = scalar first := by
  rw [scalar_littleEndian_cons, restZero]
  apply Fin.ext
  change ((first % Field.modulus + (256 % Field.modulus * 0) % Field.modulus) %
      Field.modulus) = first % Field.modulus
  simp

private theorem interpret_packByteTermsRecAux_constants (hash : Hash) (inputs : Assignment)
    (zeroCount : Nat) (values : List Nat) :
    interpret? hash inputs
        (Backend.Native.packByteTermsRecAux zeroCount (values.map Term.constant)) =
      some (scalar (256 ^ zeroCount * Backend.Native.littleEndian values)) := by
  induction values generalizing zeroCount with
  | nil => simp [Backend.Native.packByteTermsRecAux, Backend.Native.littleEndian]
  | cons first rest ih =>
    cases first with
    | zero =>
      simpa [Backend.Native.packByteTermsRecAux, Term.equal,
        Backend.Native.littleEndian, Nat.pow_succ, Nat.mul_assoc] using ih (zeroCount + 1)
    | succ first =>
      let suffix := Backend.Native.packByteTermsRecAux 0 (rest.map Term.constant)
      have suffixMeaning : interpret? hash inputs suffix =
          some (scalar (Backend.Native.littleEndian rest)) := by
        simpa [suffix] using ih 0
      by_cases suffixZero : suffix == .constant 0
      · have suffixEq : suffix = .constant 0 := eq_of_beq suffixZero
        have restZero : scalar (Backend.Native.littleEndian rest) = zero := by
          have meaningZero : some (scalar 0) = some (scalar (Backend.Native.littleEndian rest)) := by
            simpa [suffixEq, interpret?] using suffixMeaning
          have scalarZero : scalar (Backend.Native.littleEndian rest) = scalar 0 :=
            (Option.some.inj meaningZero).symm
          simpa [zero, scalar] using scalarZero
        have packedMeaning : interpret? hash inputs (.constant (first + 1)) =
            some (scalar (Backend.Native.littleEndian ((first + 1) :: rest))) := by
          rw [scalar_littleEndian_cons_of_zero _ rest restZero]
          simp
        simpa [Backend.Native.packByteTermsRecAux, Term.equal, List.map_cons,
          suffix, suffixZero, Nat.pow_succ, Nat.mul_assoc] using
            (interpret_packByteScale hash inputs zeroCount (.constant (first + 1))
              (Backend.Native.littleEndian ((first + 1) :: rest)) packedMeaning)
      · have packedMeaning :
            interpret? hash inputs
                (.binary "add" (.constant (first + 1))
                  (.binary "mul" (.constant 256) suffix)) =
              some (scalar (Backend.Native.littleEndian ((first + 1) :: rest))) := by
          simp [interpret?, suffixMeaning, scalar_add_mod, scalar_mul_mod,
            Backend.Native.littleEndian]
        simpa [Backend.Native.packByteTermsRecAux, Term.equal, List.map_cons,
          suffix, suffixZero, Nat.pow_succ, Nat.mul_assoc] using
            (interpret_packByteScale hash inputs zeroCount
              (.binary "add" (.constant (first + 1))
                (.binary "mul" (.constant 256) suffix))
              (Backend.Native.littleEndian ((first + 1) :: rest)) packedMeaning)

/-- Normalized all-zero chunks pack to zero. Folding low-order zero runs keeps
the packed field's little-endian scalar meaning. -/
theorem interpret_packByteTerms_constants (hash : Hash) (inputs : Assignment)
    (values : List Nat) :
    interpret? hash inputs (Backend.Native.packByteTerms (values.map Term.constant)) =
      some (scalar (Backend.Native.littleEndian values)) := by
  by_cases allZero :
      Backend.Native.allLiteralZeroTerms (values.map Term.constant) = true
  · have zeroValues := (allLiteralZeroTerms_constants_iff values).mp allZero
    have endianZero := littleEndian_eq_zero_of_all_zero values zeroValues
    simp [Backend.Native.packByteTerms, allZero, endianZero]
  · have nonzero : Backend.Native.allLiteralZeroTerms (values.map Term.constant) = false := by
      cases result : Backend.Native.allLiteralZeroTerms (values.map Term.constant) with
      | false => rfl
      | true => exact False.elim (allZero result)
    simp only [Backend.Native.packByteTerms, nonzero, Bool.false_eq_true, ↓reduceIte]
    simpa [Backend.Native.packByteTermsRec] using
      interpret_packByteTermsRecAux_constants hash inputs 0 values

theorem interpret_packedByteConstant_eq_terms (hash : Hash) (inputs : Assignment)
    (values : List Nat) :
    interpret? hash inputs (.constant (Backend.Native.littleEndian values)) =
      interpret? hash inputs (Backend.Native.packByteTerms (values.map Term.constant)) := by
  rw [interpret_constant, interpret_packByteTerms_constants]

/-- Bytewise little-endian packing stays below the radix for its list width. -/
theorem littleEndian_lt_pow_of_bytes (values : List Nat)
    (byteBound : ∀ value ∈ values, value < 256) :
    Backend.Native.littleEndian values < 256 ^ values.length := by
  induction values with
  | nil => simp [Backend.Native.littleEndian]
  | cons first rest ih =>
    have firstBound : first < 256 := byteBound first (by simp)
    have restBound : ∀ value ∈ rest, value < 256 := by
      intro value member
      exact byteBound value (List.Mem.tail first member)
    have restRange := ih restBound
    simp only [Backend.Native.littleEndian, List.length_cons, Nat.pow_succ]
    omega

/-- A canonical 31-byte little-endian chunk always fits the native field. -/
theorem littleEndian_31Byte_lt_modulus (values : List Nat)
    (width : values.length = 31)
    (byteBound : ∀ value ∈ values, value < 256) :
    Backend.Native.littleEndian values < Field.modulus := by
  have range := littleEndian_lt_pow_of_bytes values byteBound
  have radix : 256 ^ 31 = ScalarPolicy.maxUint + 1 := by
    decide
  have within : Backend.Native.littleEndian values ≤ ScalarPolicy.maxUint := by
    rw [width] at range
    rw [radix] at range
    omega
  exact Nat.lt_of_le_of_lt within ScalarPolicy.maxUint_lt_native

theorem littleEndian_bytes32Low31_lt_modulus (values : List Nat)
    (width : values.length = 32)
    (byteBound : ∀ value ∈ values, value < 256) :
    Backend.Native.littleEndian (values.take 31) < Field.modulus := by
  apply littleEndian_31Byte_lt_modulus
  · simp [List.length_take, width]
  · intro value member
    exact byteBound value (List.mem_of_mem_take member)

@[simp] theorem interpret_input (hash : Hash) (inputs : Assignment) (name : String) :
    interpret? hash inputs (.input name) = some (inputs name) := by simp [interpret?]

@[simp] theorem interpret_bytes (hash : Hash) (inputs : Assignment) (values : List Term) :
    interpret? hash inputs (.bytes values) = none := by simp [interpret?]

@[simp] theorem supported_add (hash : Hash) (inputs : Assignment) (left right : Term)
    (leftSupported : Supported hash inputs left) (rightSupported : Supported hash inputs right) :
    Supported hash inputs (.binary "add" left right) := by
  rcases leftSupported with ⟨leftValue, leftMeaning⟩
  rcases rightSupported with ⟨rightValue, rightMeaning⟩
  refine ⟨scalar (leftValue.val + rightValue.val), ?_⟩
  simp [interpret?, leftMeaning, rightMeaning]

theorem represents_constant (hash : Hash) (inputs : Assignment) (value : Nat) :
    Represents hash inputs {term := .constant value} (scalar value) := by
  constructor
  · simp [Requirements]
  · simp

/-- The old Native literal case uses the production normalizer and evaluator,
then discharges its result through the partial scalar relation. -/
theorem native_literal_normalization_sound (ctx : EvalContext) (hash : Hash)
    (inputs : Assignment) (aliases : AliasEnvironment) (value : Nat)
    (contextBound : value < ctx.modulus) (fieldBound : value < Field.modulus) :
    (value < Field.modulus ∧ Expr.eval ctx ([] : EvalEnv) (.native value) = .ok value) ∧
      ∃ normalized, Backend.Native.normalize aliases (.native value) = .ok normalized ∧
        Represents hash inputs normalized (scalar value) := by
  have normal : Backend.Native.normalize aliases (.native value) =
      .ok ({term := .constant value} : Normalized) := by
    simp [Backend.Native.normalize, pure, Except.pure]
  refine ⟨⟨fieldBound, ?_⟩, ⟨{term := .constant value}, normal, ?_⟩⟩
  · simp [Expr.eval, contextBound, pure, Except.pure]
  · exact represents_constant hash inputs value

theorem requirements_join (hash : Hash) (inputs : Assignment)
    (left right : Normalized) (term : Term)
    (leftRequirements : Requirements hash inputs left)
    (rightRequirements : Requirements hash inputs right) :
    Requirements hash inputs
      {term := term, bounds := left.bounds ++ right.bounds,
        assertions := left.assertions ++ right.assertions} := by
  constructor
  · intro requirement member
    rcases List.mem_append.mp member with member | member
    · exact leftRequirements.1 requirement member
    · exact rightRequirements.1 requirement member
  · intro assertion member
    rcases List.mem_append.mp member with member | member
    · exact leftRequirements.2 assertion member
    · exact rightRequirements.2 assertion member

end Noctium.Verification.ScalarTermMeaning
