import Noctium.Verification.ReuseLeaves

/-! Reused byte leaves in compiled programs, and an evaluator that meets every
premise of the reuse theorems. -/
namespace ReuseLeavesTests

open Lean Noctium Noctium.Backend Noctium.Verification ReuseSemantics ReuseLeaves

private def count (op : String) (outputs : List Output) : Option Nat := do
  let program ← (Zkir.lowerCircuit {
    name := "leaves", outputs
    inputs := [{name := "raw", ty := .bytes 40, visibility := .public},
      {name := "byte", ty := .uint 255, visibility := .public},
      {name := "wide", ty := .uint 256, visibility := .public}]}).toOption
  let rows ← (Native.arrayField program "instructions").toOption
  return (rows.toList.filterMap opcode).countP (· == op)

private def out {ty : Ty} (name : String) (value : Expr ty) : Output := {name, ty, value}
private def raw : Expr (.bytes 40) := .ref "raw"
private def leaves : Expr (.bytes 40) := .bytesLiteral 40 ((List.range 40).map (· + 1))
private def widened (maximum : Nat) (name : String) : Expr (.bytes 32) :=
  .toBytes32 (.cast .native (.ref name : Expr (.uint maximum)))

-- Leaf operands need no byte row. Packed operands go through the native one.
#guard count "slice" [out "x" (.sliceBytes leaves 3 35)] == some 0
#guard count "slice" [out "x" (.sliceBytes raw 3 35)] == some 1
#guard count "nth" [out "x" (.bytesAt leaves 7)] == some 0
#guard count "nth" [out "x" (.bytesAt raw 7)] == some 1
#guard count "concat" [out "x" (.concatBytes leaves leaves)] == some 0
#guard count "concat" [out "x" (.concatBytes raw raw)] == some 1
-- A prefix of 31 bytes ends on a chunk boundary.
#guard count "concat" [out "x" (.concatBytes (.sliceBytes raw 0 31) raw)] == some 0
-- Only a value bounded by one byte takes the leaf form.
#guard count "to_bytes" [out "x" (widened 255 "byte")] == some 0
#guard count "to_bytes" [out "x" (widened 256 "wide")] == some 1

-- The chunks are those of the source semantics, which lists them last first.
#guard
  let context : EvalContext :=
    {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  let bytes := (List.range 40).map (· * 6)
  match (List.range 2).mapM fun index =>
      (Expr.bytesField (.bytesLiteral 40 bytes) index).eval context [] with
  | .ok fields => fields.reverse.map Value.native == chunkValues bytes
  | .error _ => false

/-- The little-endian digits of a number. -/
private def digits : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, value => value % 256 :: digits count (value / 256)

private theorem digits_zero : ∀ count, digits count 0 = List.replicate count 0
  | 0 => rfl
  | count + 1 => by simp [digits, digits_zero count, List.replicate_succ]

private theorem digits_littleEndian : ∀ (xs : List Nat) (extra : Nat), (∀ x ∈ xs, x < 256) →
    digits (xs.length + extra) (Native.littleEndian xs) = xs ++ List.replicate extra 0
  | [], extra, _ => by simpa [Native.littleEndian] using digits_zero extra
  | x :: xs, extra, small => by
    have low : x < 256 := small x (by simp)
    have rest := digits_littleEndian xs extra fun y member =>
      small y (List.mem_cons_of_mem _ member)
    rw [List.length_cons, Nat.add_right_comm]
    simp only [digits, Native.littleEndian, List.cons_append]
    rw [show (x + 256 * Native.littleEndian xs) % 256 = x by omega,
      show (x + 256 * Native.littleEndian xs) / 256 = Native.littleEndian xs by omega, rest]

/-- The bytes held by a list of 31-byte chunks. -/
private def unpack : List Value → List Nat
  | .native value :: rest => digits 31 value ++ unpack rest
  | _ => []

private theorem chunks_step {xs : List Nat} (some_ : 0 < xs.length) :
    chunkValues xs =
      .native (Native.littleEndian (xs.take 31)) :: chunkValues (xs.drop 31) := by
  have more : bytesChunkCount xs.length = bytesChunkCount (xs.drop 31).length + 1 := by
    unfold bytesChunkCount
    simp only [List.length_drop]
    omega
  unfold chunkValues
  rw [more, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun index _ => ?_
  simp [List.drop_drop, Nat.succ_mul, Nat.add_comm]

private theorem unpack_chunks (xs : List Nat) (small : ∀ x ∈ xs, x < 256) :
    (unpack (chunkValues xs)).take xs.length = xs := by
  by_cases some_ : 0 < xs.length
  · have part := digits_littleEndian (xs.take 31) (31 - (xs.take 31).length)
      fun x member => small x (List.mem_of_mem_take member)
    have width : (xs.take 31).length + (31 - (xs.take 31).length) = 31 := by
      simp only [List.length_take]
      omega
    rw [width] at part
    rw [chunks_step some_, unpack, part]
    by_cases long : 31 ≤ xs.length
    · have rest := unpack_chunks (xs.drop 31) fun x member => small x (List.mem_of_mem_drop member)
      have full : (xs.take 31).length = 31 := by simp; omega
      rw [full, Nat.sub_self, List.replicate_zero, List.append_nil, List.take_append, full,
        List.take_of_length_le (by omega)]
      rw [List.length_drop] at rest
      rw [rest, List.take_append_drop]
    · rw [List.take_of_length_le (by omega : xs.length ≤ 31), List.append_assoc,
        List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  · rw [List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)]
    rfl
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

private def number (value : Option Json) : Nat :=
  match value with
  | some value => value.getNat?.toOption.getD 0
  | none => 0

private theorem number_toJson (value : Nat) : number (some (toJson value)) = value := rfl

/-- Native byte rows, for strings of every length. -/
private def byteRows : Evaluator := fun row values =>
  match row.op with
  | some (.str "add") =>
    match values.a, values.b with
    | some [.native x], some [.native y] => some [.native ((x + y) % Field.modulus)]
    | _, _ => none
  | some (.str "mul") =>
    match values.a, values.b with
    | some [.native x], some [.native y] => some [.native (x * y % Field.modulus)]
    | _, _ => none
  | some (.str "bytes_from_natives") => values.inputs.map fun chunks =>
      [.bytes (number row.len) ((unpack chunks).take (number row.len))]
  | some (.str "bytes_into_natives") =>
    match values.bytes with
    | some [.bytes _ xs] => some (chunkValues xs)
    | _ => none
  | some (.str "slice") =>
    match values.bytes with
    | some [.bytes _ xs] =>
      some [.bytes (number row.len) ((xs.drop (number row.start)).take (number row.len))]
    | _ => none
  | some (.str "concat") =>
    match values.inputs with
    | some [.bytes n xs, .bytes m ys] => some [.bytes (n + m) (xs ++ ys)]
    | _ => none
  | some (.str "reverse") =>
    match values.bytes with
    | some [.bytes n xs] => some [.bytes n xs.reverse]
    | _ => none
  | some (.str "to_bytes") =>
    match values.input with
    | some [.native x] => some [.bytes 32 (digits 32 x)]
    | _ => none
  | some (.str "nth") =>
    match values.bytes with
    | some [.bytes _ xs] => xs[number row.index]?.map fun x => [.uint 255 x]
    | _ => none
  | some (.str "encode") =>
    match values.input with
    | some [.uint 255 x] => some [.native x]
    | _ => none
  | _ => none

/-- The premises hold together, at every length limit. -/
example (limit : Nat) : ByteRows byteRows limit where
  add _ _ _ _ := rfl
  mul _ _ _ _ := rfl
  fromNatives xs _ _ small := by
    simp only [byteRows, Option.map_some, number_toJson, unpack_chunks xs small]
  intoNatives _ _ _ _ := rfl
  slice _ _ _ _ _ _ _ := by simp only [byteRows, number_toJson]
  concat _ _ _ _ _ _ := rfl
  reverse _ _ _ _ := rfl
  toBytes x small := by
    have low := digits_littleEndian [x] 31 (by simpa using small)
    simp only [Native.littleEndian, Nat.mul_zero, Nat.add_zero] at low
    simp only [byteRows]
    exact congrArg (fun bytes => some [Value.bytes 32 bytes]) low
  nth xs index inside _ _ := by
    simp only [byteRows, number_toJson, List.getElem?_eq_getElem inside, Option.map_some]
  encodeByte _ _ := rfl

/-- info: 'Noctium.Verification.ReuseLeaves.slice_reuse_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_reuse_exact

/-- info: 'Noctium.Verification.ReuseLeaves.concat_reuse_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms concat_reuse_exact

/-- info: 'Noctium.Verification.ReuseLeaves.byteAt_reuse_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms byteAt_reuse_exact

/-- info: 'Noctium.Verification.ReuseLeaves.reversedByte_reuse_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reversedByte_reuse_exact

/-- info: 'Noctium.Verification.ReuseLeaves.widenedByte_reuse_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms widenedByte_reuse_exact

end ReuseLeavesTests
