import Noctium.Verification.ReuseVisits

/-! Joined byte strings when at least one side is in packed chunks. A prefix that
ends between two chunks keeps its chunks, and no row joins it. -/
namespace Noctium.Verification.ReuseTwin

open Lean Noctium.Backend Zkir ReuseSemantics ReuseCache ReuseTrace ReuseLeaves ReuseRuns
  ReuseHelpers ReuseFrame ReuseNarrow ReuseSplice ReuseSites ReuseShipped ReuseWhole ReuseChunks
  ReuseLowering
open ShippedRewrites (rewrittenRows)

open Noctium.Backend.Zkir.Internal (lowerBytes lowerFixedConcat byteChunks encodeFixedBytes)

variable {evaluate : Evaluator} {limit : Nat} {layout : String → Json} {env : TypeEnv}
  {caps : Capabilities} {final : LowerState}

/-- The program converts no foreign value to or from bytes. The row for that
conversion does not say which type it converts, so it gives no length. -/
def NoForeignBytes (final : LowerState) : Prop :=
  ∀ entry ∈ final.expressions, convertsForeign entry.1 = false

instance (final : LowerState) : Decidable (NoForeignBytes final) :=
  inferInstanceAs (Decidable (∀ entry ∈ final.expressions, _))

private theorem NoForeignBytes.clear (plain : NoForeignBytes final) (clean : ¬ Rejected final)
    {middle : LowerState} (grows : Grows middle final) : ¬ Loose middle := fun loose =>
  (loose.grows grows).elim clean fun ⟨entry, member, foreign_⟩ => by
    rw [plain entry member] at foreign_
    cases foreign_

private theorem packed_chunks {length : Nat} {value : ByteOperands} (packed : value.packed = true)
    (counted : Counted value length) (state : LowerState) :
    (byteChunks length value).run state = (value.values, state) := by
  have count : value.values.length = Noctium.bytesChunkCount length := by
    simpa [Counted, packed] using counted
  simp [byteChunks, packed, count]
  rfl

/-- The operation always returns chunks. -/
private def Packs (operation : StateM LowerState ByteOperands) : Prop :=
  ∀ state, (operation.run state).1.packed = true

private theorem packs_bind {first : StateM LowerState α}
    {next : α → StateM LowerState ByteOperands} (tail : ∀ value, Packs (next value)) :
    Packs (first >>= next) := fun state => tail (first.run state).1 (first.run state).2

private theorem packs_encode (length : Nat) (bytes : String) :
    Packs (encodeFixedBytes length bytes) := by
  unfold encodeFixedBytes
  split <;> exact fun _ => rfl

private theorem packs_joined {first second : Nat} {left right : ByteOperands}
    (some_ : 0 < first) (more : 0 < second) (packed : (left.packed || right.packed) = true) :
    Packs (lowerFixedConcat first second left right) := by
  have one : (first == 0) = false := by simp; omega
  have two : (second == 0) = false := by simp; omega
  have mixed : (!left.packed && !right.packed) = false := by
    revert packed
    cases left.packed <;> cases right.packed <;> simp
  simp only [lowerFixedConcat, one, two, mixed, Bool.false_eq_true, ite_false]
  split
  · exact fun _ => rfl
  · refine packs_bind fun _ => packs_bind fun _ => packs_bind fun _ => packs_bind fun _ =>
      packs_bind fun _ => ?_
    split
    · exact packs_bind fun _ => packs_encode _ _
    · exact packs_bind fun _ => packs_bind fun _ => packs_bind fun _ => packs_bind fun _ =>
        packs_encode _ _

/-- Leaves or chunks, a byte operand holds one byte string of the length its
source type names, wherever the shipped rows are accepted. This needs `Lengths`
and `NoForeignBytes`. The pinned executor returns 33 bytes at `to_bytes` for a
secp256k1 or secp256r1 point, so it meets `Lengths` only when restricted to refuse
those two. That a covered program never converts one rests on type inference and
is not proved. -/
theorem operand_visited (shipped : Shipped evaluate limit layout final)
    (lengths : Lengths evaluate) (plain : NoForeignBytes final) {length : Nat}
    {value : Expr (.bytes length)} (visited : Visited layout final (.bytes value)) :
    ∃ env state, Here layout env state ∧
      let ready := (lowerBytes value).run state
      ∀ assignment, Accepts evaluate assignment (rewrittenRows final.instructions).toList →
        ∃ xs : List Nat, xs.length = length ∧ (∀ x ∈ xs, x < 256) ∧
          readTexts assignment ready.1.values = some (held ready.1.packed xs) := by
  obtain ⟨env, state, caps, here, valid, grows⟩ := visited
  refine ⟨env, state, here, fun assignment accepted => ?_⟩
  have sizes : Sizes evaluate limit := ⟨lengths, shipped.bytes, shipped.checks, shipped.room⟩
  have clear := plain.clear shipped.clean grows
  have whole := (narrow_bytes shipped.layouts value valid here).2.resolve_left clear
  obtain ⟨_, ⟨xs, long, small, rfl⟩, read⟩ := (whole evaluate limit sizes).2.resolve_left clear
    assignment fun raw member =>
      (passes_exact shipped.range shipped.traced.built assignment).1.mp accepted raw
        (grows.member member)
  exact ⟨xs, long, small, read⟩

/-- A join with a packed side. The shipped program behaves as if a native
`concat` had joined the two byte strings, under the premises of `operand_visited`. -/
theorem join_visited (shipped : Shipped evaluate limit layout final) (lengths : Lengths evaluate)
    (plain : NoForeignBytes final) {first second : Nat} {left : Expr (.bytes first)}
    {right : Expr (.bytes second)} (some_ : 0 < first) (more : 0 < second)
    (visited : Visited layout final (.bytes (.concatBytes left right))) :
    ∃ env state, Here layout env state ∧
      let one := (lowerBytes left).run state
      let two := (lowerBytes right).run one.2
      (one.1.packed || two.1.packed) = true →
        Interchange evaluate (rewrittenRows final.instructions) two.2 final
          (lowerFixedConcat first second one.1 two.1 >>= byteChunks (first + second))
          (nativeConcat first second one.1 two.1 >>= byteChunks (first + second)) := by
  obtain ⟨env, state, caps, here, valid, grows⟩ := visited
  refine ⟨env, state, here, fun packed => ?_⟩
  simp only [Part.lower, lowerBytes] at grows
  replace valid : (Expr.concatBytes left right).validate caps env = .ok () := valid
  checked valid
  obtain ⟨_, bound, innerLeft, innerRight⟩ := valid
  have sizes : Sizes evaluate limit := ⟨lengths, shipped.bytes, shipped.checks, shipped.room⟩
  let one := (lowerBytes left).run state
  let two := (lowerBytes right).run one.2
  let joined := (lowerFixedConcat first second one.1 two.1).run two.2
  replace grows : Grows joined.2 final := grows
  obtain ⟨middle, _, belowLeft⟩ :=
    here.step (keeps_lowerBytes shipped.layouts left) (still_lowerBytes left)
  obtain ⟨after, later, belowRight⟩ :=
    middle.step (keeps_lowerBytes shipped.layouts right) (still_lowerBytes right)
  have below : ∀ text ∈ one.1.values ++ two.1.values, Below two.2.next text := fun text member =>
    (List.mem_append.mp member).elim (fun held => (belowLeft text held).mono later.next)
      (belowRight text)
  have onward := ((keeps_fixedConcat (clean := True) first second one.1 two.1).at two.2
    after.traced (.inr trivial) below).2.1
  have fits : first + second ≤ Noctium.maxBytesLength := Nat.le_trans bound (by decide)
  have wholeLeft := (narrow_bytes shipped.layouts left innerLeft here).2.grows later
  have wholeRight := (narrow_bytes shipped.layouts right innerRight middle).2
  have wholeJoined := (whole_concat after.traced below wholeLeft wholeRight fits).resolve_left
    (plain.clear shipped.clean grows) evaluate limit sizes
  have start := plain.clear shipped.clean (onward.trans grows)
  obtain ⟨leftCounted, leftReads⟩ := wholeLeft.resolve_left start evaluate limit sizes
  obtain ⟨rightCounted, rightReads⟩ := wholeRight.resolve_left start evaluate limit sizes
  have operand : ReuseSplice.Operand evaluate layout (Both (Bytes one.1.packed first)
      (Bytes two.1.packed second)) (one.1.values ++ two.1.values) two.2 := by
    refine ⟨after.traced, fun rejected => start (.inl rejected), below, fun assignment accepted =>
      ?_⟩
    obtain ⟨xs, held, read⟩ := leftReads.resolve_left start assignment accepted
    obtain ⟨ys, other, seen⟩ := rightReads.resolve_left start assignment accepted
    exact ⟨_, ⟨xs, ys, held, other, rfl⟩, reads_append.mpr ⟨_, _, rfl, read, seen⟩⟩
  have kind : ∃ values, Both (Bytes one.1.packed first) (Bytes two.1.packed second) values :=
    (Bytes.some _ first).elim fun xs left => (Bytes.some _ second).elim fun ys right =>
      ⟨_, xs, ys, left, right, rfl⟩
  refine interchange shipped.range operand kind (join_equivalent shipped.bytes leftCounted
    rightCounted some_ more (Nat.le_trans fits shipped.room)) ?_ shipped.traced
  have same : ((lowerFixedConcat first second one.1 two.1 >>= byteChunks (first + second)).run
      two.2).2 = joined.2 := by
    rw [StateT.run_bind]
    show ((byteChunks (first + second) joined.1).run joined.2).2 = joined.2
    rw [packed_chunks (packs_joined some_ more packed _) wholeJoined.1]
  rw [same]
  exact grows

end Noctium.Verification.ReuseTwin
