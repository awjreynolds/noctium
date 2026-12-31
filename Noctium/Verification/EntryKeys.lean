import Noctium.Verification.EntryValues

namespace Noctium.Verification.Entry
open Outcomes (bind_ok)

variable {ctx : EvalContext} {env : EvalEnv}

@[entry_rule] theorem value_persistentHash32 {source : Expr (.bytes 32)} {value : List Nat}
    (evaluated : (Expr.persistentHash32 source).eval ctx env = .ok value) :
    ∃ hashed, source.eval ctx env = .ok hashed ∧ ctx.persistentHash32 hashed = .ok value := by
  rw [Expr.eval] at evaluated
  obtain ⟨hashed, first, evaluated⟩ := bind_ok.mp evaluated
  obtain ⟨digest, second, evaluated⟩ := bind_ok.mp evaluated
  split at evaluated <;> first | contradiction | skip
  cases evaluated
  exact ⟨hashed, first, second⟩

@[entry_rule] theorem value_persistentHashFab {environment : Types.CompositeEnv}
    {type : Types.CompositeType} {values : List (Sigma Expr)} {value : List Nat}
    (evaluated : (Expr.persistentHashFab environment type values).eval ctx env = .ok value) :
    ∃ preimage, persistentHashPreimage ctx env environment type values = .ok preimage ∧
      ctx.persistentHash32 preimage = .ok value := by
  rw [Expr.eval_persistentHashFab] at evaluated
  obtain ⟨preimage, encoded, evaluated⟩ := bind_ok.mp evaluated
  unfold evaluatePersistentHash at evaluated
  obtain ⟨digest, hashed, evaluated⟩ := bind_ok.mp evaluated
  split at evaluated <;> first | contradiction | skip
  cases evaluated
  exact ⟨preimage, encoded, hashed⟩

def isKey : Expr ty → Bool
  | .ref _ | .persistentHash32 _ | .persistentHashVector32 _ | .bytes32Literal _ => true
  | .disclose _ value | .copyValue value => isKey value
  | _ => false

theorem key_fits {length : Nat} {source : Expr (.bytes length)} {value : List Nat}
    (known : isKey source = true) (evaluated : source.eval ctx env = .ok value) :
    value.length = length ∧ ∀ byte ∈ value, byte < 256 := by
  match source with
  | .ref _ =>
    have fits := fits_bytes.mp (ref_ok evaluated).2
    exact ⟨fits.1, fun byte inside => Nat.lt_succ_of_le (fits.2 byte inside)⟩
  | .persistentHash32 _ | .persistentHashVector32 _ =>
    rw [Expr.eval] at evaluated
    try split at evaluated <;> first | contradiction | skip
    obtain ⟨_, _, evaluated⟩ := bind_ok.mp evaluated
    obtain ⟨_, _, evaluated⟩ := bind_ok.mp evaluated
    split at evaluated <;> first | contradiction | skip
    rename_i good
    cases evaluated
    simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or, Decidable.not_not,
      Bool.not_eq_false, List.all_eq_true, decide_eq_true_eq] at good
    exact ⟨good.1, fun byte inside => Nat.lt_succ_of_le (good.2 byte inside)⟩
  | .bytes32Literal _ =>
    rw [Expr.eval] at evaluated
    split at evaluated <;> first | contradiction | skip
    rename_i good
    cases evaluated
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at good
    exact ⟨good.1, fun byte inside => Nat.lt_succ_of_le (good.2 byte inside)⟩
  | .disclose _ value => exact key_fits (source := value) known (value_disclose evaluated)
  | .copyValue value => exact key_fits (source := value) known (value_copyValue evaluated)

private def packed (part : List Nat) : Nat := Id.run do
  let mut result := 0
  for (value, index) in part.zipIdx do
    result := result + value * 256 ^ index
  return result

private def number : List Nat → Nat
  | [] => 0
  | byte :: rest => byte + 256 * number rest

private theorem packedFrom (part : List Nat) (start result : Nat) :
    (part.zipIdx start).foldl (fun sum row => sum + row.1 * 256 ^ row.2) result =
      result + 256 ^ start * number part := by
  induction part generalizing start result with
  | nil => simp [number]
  | cons byte rest ih =>
    rw [List.zipIdx_cons, List.foldl_cons, ih, number, Nat.pow_succ, Nat.mul_add]
    dsimp only
    rw [Nat.mul_comm byte, Nat.mul_assoc]
    omega

private theorem packedNumber (part : List Nat) : packed part = number part := by
  have h := packedFrom part 0 0
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul] at h
  rw [← h]
  simp [packed]

private theorem numberSame {left right : List Nat} (long : left.length = right.length)
    (small : ∀ byte ∈ left, byte < 256) (small' : ∀ byte ∈ right, byte < 256)
    (h : number left = number right) : left = right := by
  induction left generalizing right with
  | nil => exact (List.length_eq_zero_iff.mp long.symm).symm
  | cons a left ih =>
    cases right with
    | nil => contradiction
    | cons b right =>
      obtain ⟨ha, left'⟩ := List.forall_mem_cons.mp small
      obtain ⟨hb, right'⟩ := List.forall_mem_cons.mp small'
      simp only [number] at h
      rw [ih (Nat.succ.inj long) left' right' (by omega), show a = b by omega]

private theorem chunk {source : Expr (.bytes 32)} {index value : Nat} {bytes : List Nat}
    (known : source.eval ctx env = .ok bytes)
    (evaluated : (Expr.bytesField source index).eval ctx env = .ok value) :
    packed ((bytes.drop ((1 - index) * 31)).take (min 31 (32 - (1 - index) * 31))) = value := by
  rw [Expr.eval, known] at evaluated
  dsimp only [Bind.bind, Except.bind] at evaluated
  split at evaluated <;> first | contradiction | exact Except.ok.inj evaluated

private theorem joined {left right : List Nat} (long : left.length = 32)
    (long' : right.length = 32) (small : ∀ byte ∈ left, byte < 256)
    (small' : ∀ byte ∈ right, byte < 256)
    (top : packed ((left.drop 31).take 1) = packed ((right.drop 31).take 1))
    (rest : packed (left.take 31) = packed (right.take 31)) : left = right := by
  rw [packedNumber, packedNumber] at top rest
  have within {bytes : List Nat} (good : ∀ byte ∈ bytes, byte < 256) (skip count : Nat) :
      ∀ byte ∈ (bytes.drop skip).take count, byte < 256 :=
    fun byte inside => good byte (List.mem_of_mem_drop (List.mem_of_mem_take inside))
  have top := numberSame (by simp [long, long']) (within small _ _) (within small' _ _) top
  have rest : left.take 31 = right.take 31 := numberSame (by simp [long, long'])
    (within small 0 _) (within small' 0 _) rest
  have whole (bytes : List Nat) (size : bytes.length = 32) :
      bytes = bytes.take 31 ++ (bytes.drop 31).take 1 := by
    rw [List.take_of_length_le (l := bytes.drop 31) (by simp [size]), List.take_append_drop]
  rw [whole left long, whole right long', top, rest]

@[entry_rule] theorem value_key {left right : Expr (.bytes 32)} {value : Bool}
    (known : isKey left = true) (known' : isKey right = true)
    (evaluated : (Expr.select (.eq (.bytesField left 0) (.bytesField right 0))
      (.eq (.bytesField left 1) (.bytesField right 1)) (.bool false)).eval ctx env =
        .ok value) :
    ∃ x y : List Nat, left.eval ctx env = .ok x ∧ right.eval ctx env = .ok y ∧
      (x == y) = value := by
  obtain ⟨first, second, no, high, low, never, chosen⟩ := value_select evaluated
  obtain ⟨a, b, highLeft, highRight, sameHigh⟩ := value_eq_native high
  obtain ⟨c, d, lowLeft, lowRight, sameLow⟩ := value_eq_native low
  cases value_bool never
  have origin {source : Expr (.bytes 32)} {index field : Nat}
      (h : (Expr.bytesField source index).eval ctx env = .ok field) :
      ∃ bytes, source.eval ctx env = .ok bytes := by
    rw [Expr.eval] at h
    obtain ⟨bytes, found, _⟩ := bind_ok.mp h
    exact ⟨bytes, found⟩
  obtain ⟨x, atLeft⟩ := origin highLeft
  obtain ⟨y, atRight⟩ := origin highRight
  refine ⟨x, y, atLeft, atRight, ?_⟩
  have fits := key_fits known atLeft
  have fits' := key_fits known' atRight
  cases chunk atLeft highLeft
  cases chunk atRight highRight
  cases chunk atLeft lowLeft
  cases chunk atRight lowRight
  subst sameHigh sameLow chosen
  by_cases same : x = y
  · subst same
    simp
  · rw [beq_false_of_ne same]
    split
    · rename_i top
      symm
      rw [beq_eq_false_iff_ne]
      intro rest
      exact same (joined fits.1 fits'.1 fits.2 fits'.2 (beq_iff_eq.mp top) rest)
    · rfl

private theorem number_small (part : List Nat) (small : ∀ byte ∈ part, byte < 256) :
    number part < 256 ^ part.length := by
  induction part with
  | nil => simp [number]
  | cons byte rest ih =>
    obtain ⟨first, small⟩ := List.forall_mem_cons.mp small
    have rest_small := ih small
    rw [number, List.length_cons, Nat.pow_succ]
    omega

private theorem known_chunk {source : Expr (.bytes 32)} {index : Nat} {bytes : List Nat}
    (field : 256 ^ 31 ≤ ctx.modulus) (known : source.eval ctx env = .ok bytes)
    (small : ∀ byte ∈ bytes, byte < 256) :
    (Expr.bytesField source index).eval ctx env =
      .ok (packed ((bytes.drop ((1 - index) * 31)).take (min 31 (32 - (1 - index) * 31)))) := by
  have below : packed ((bytes.drop ((1 - index) * 31)).take (min 31 (32 - (1 - index) * 31))) <
      ctx.modulus := by
    rw [packedNumber]
    refine Nat.lt_of_lt_of_le (number_small _ fun byte inside =>
      small byte (List.mem_of_mem_drop (List.mem_of_mem_take inside))) (Nat.le_trans ?_ field)
    exact Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; omega)
  rw [Expr.eval, known]
  exact ite_eq_left below

theorem known_key {left right : Expr (.bytes 32)} {x y : List Nat}
    (field : ctx.modulus = Field.modulus) (first : left.eval ctx env = .ok x)
    (second : right.eval ctx env = .ok y) (fits : Fits ctx (.bytes 32) x)
    (fits' : Fits ctx (.bytes 32) y) :
    (Expr.select (.eq (.bytesField left 0) (.bytesField right 0))
      (.eq (.bytesField left 1) (.bytesField right 1)) (.bool false)).eval ctx env =
        .ok (x == y) := by
  have small {bytes : List Nat} (fits : Fits ctx (.bytes 32) bytes) : ∀ byte ∈ bytes, byte < 256 :=
    fun byte inside => Nat.lt_succ_of_le ((fits_bytes.mp fits).2 byte inside)
  have field : 256 ^ 31 ≤ ctx.modulus := by rw [field]; decide
  have equal (index : Nat) : (Expr.eq (.bytesField left index) (.bytesField right index)).eval
      ctx env = .ok (packed ((x.drop ((1 - index) * 31)).take (min 31 (32 - (1 - index) * 31))) ==
        packed ((y.drop ((1 - index) * 31)).take (min 31 (32 - (1 - index) * 31)))) := by
    rw [Expr.eval, known_chunk field first (small fits), known_chunk field second (small fits')]
    rfl
  rw [Expr.eval, equal 0, equal 1, Expr.eval]
  change Except.ok (if _ then _ else false) = _
  congr 1
  by_cases same : x = y
  · subst same
    simp
  · rw [beq_false_of_ne same]
    split
    · rename_i top
      rw [beq_eq_false_iff_ne]
      intro rest
      exact same (joined (fits_bytes.mp fits).1 (fits_bytes.mp fits').1 (small fits) (small fits')
        (beq_iff_eq.mp top) rest)
    · rfl

theorem known_persistentHash32 {source : Expr (.bytes 32)} {hashed digest : List Nat}
    (known : source.eval ctx env = .ok hashed)
    (computed : ctx.persistentHash32 hashed = .ok digest) (fits : Fits ctx (.bytes 32) digest) :
    (Expr.persistentHash32 source).eval ctx env = .ok digest := by
  have sized : (digest.length != 32 || !digest.all (· ≤ 255)) = false := by
    have := fits_bytes.mp fits
    simpa using this
  rw [Expr.eval, known]
  change (do
    let result ← ctx.persistentHash32 hashed
    if (result.length != 32 || !result.all (· ≤ 255)) = true then _ else _) = _
  rw [computed]
  change (if (digest.length != 32 || !digest.all (· ≤ 255)) = true then _ else _) = _
  rw [sized]
  rfl

end Noctium.Verification.Entry
