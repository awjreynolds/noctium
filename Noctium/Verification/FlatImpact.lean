import Noctium.Verification.ImpactStatementScalar
import Noctium.Verification.ImpactStatementPayload

namespace Noctium.Verification.FlatImpact

open NativeRelation NativeState ImpactStatementScalar ImpactStatementPayload ImpactNoopPreview

private theorem prepend_succ (n : Nat) (xs : List (PreviewEntry α)) :
    prependNoop 1 (prependNoop n xs) = prependNoop (n+1) xs := by
  cases n with
  | zero => rfl
  | succ n =>
    cases xs with
    | nil => simp [prependNoop, Nat.add_comm]
    | cons x xs => cases x <;> simp [prependNoop] <;> omega

private def recover (read : Scalar → List Scalar → α × List Scalar) :
    Nat → List Scalar → List (PreviewEntry α)
  | 0, _ | _, [] => []
  | n+1, tag :: rest =>
    if tag = zero then prependNoop 1 (recover read n rest)
    else
      let (op, tail) := read tag rest
      .active op :: recover read n tail

private theorem recover_padding (read : Scalar → List Scalar → α × List Scalar)
    (count fuel : Nat) (rest : List Scalar) :
    recover read (count + fuel) (List.replicate count zero ++ rest) =
      prependNoop count (recover read fuel rest) := by
  induction count with
  | zero => simp [prependNoop]
  | succ n ih =>
    simp only [Nat.succ_add, List.replicate, List.cons_append, recover, ite_true, ih, prepend_succ]

private theorem recover_payload (encode : α → List Scalar)
    (read : Scalar → List Scalar → α × List Scalar) (valid : α → Prop)
    (step : ∀ op, valid op → ∃ tag args, encode op = tag :: args ∧ tag ≠ zero ∧
      ∀ tail, read tag (args ++ tail) = (op, tail))
    (xs : List (PreviewEntry α)) (ok : ∀ op ∈ activeProjection xs, valid op)
    (fuel : Nat) (enough : (payload encode xs).length ≤ fuel) :
    recover read fuel (payload encode xs) = coalesceNoops xs := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons x xs ih =>
    cases x with
    | noop count =>
      simp only [payload, entryFields, List.length_append, List.length_replicate] at enough
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show count ≤ fuel by omega)
      rw [payload, entryFields, recover_padding, ih ok n (by omega), coalesceNoops]
    | active op =>
      simp only [activeProjection, List.mem_cons, forall_eq_or_imp] at ok
      obtain ⟨tag, args, eq, nz, reads⟩ := step op ok.1
      simp only [payload, entryFields, eq, List.length_append, List.length_cons] at enough
      cases fuel with
      | zero => omega
      | succ n =>
        simp only [payload, entryFields, eq, List.cons_append, recover, ite_eq_right nz, reads,
          ih ok.2 n (by omega), coalesceNoops]

def Valid : Op → Prop
  | .push c _ | .popeq c => c.Fits
  | .index i _ => i < 2^32
  | .mapIndex i c => i < 2^32 ∧ c.Fits
  | .insert n => n < 16
  | .dup | .member => True

private def cell (a v : Scalar) : Cell :=
  if a.val = Field.modulus - 2 then field v else sized a.val v

private theorem cell_inverse (c : Cell) (ok : c.Fits) :
    cell c.alignment.scalar c.value = c := by
  rcases c with ⟨a,v⟩
  cases a with
  | field => rfl
  | bytes w =>
    change 0 < w ∧ w ≤ 32 ∧ _ at ok
    have lt : w < Field.modulus - 2 := by unfold Field.modulus; omega
    simp [cell, Alignment.scalar, scalar, Nat.mod_eq_of_lt (show w < Field.modulus by omega),
      Nat.ne_of_lt lt, sized]

private def readOp (tag : Scalar) (xs : List Scalar) : Op × List Scalar :=
  if tag.val ≥ 0x90 then (.insert (tag.val - 0x90), xs)
  else match tag.val, xs with
  | 0x10, _ :: _ :: a :: v :: tail => (.push (cell a v) false, tail)
  | 0x11, _ :: _ :: a :: v :: tail => (.push (cell a v) true, tail)
  | 0x0c, _ :: a :: v :: tail => (.popeq (cell a v), tail)
  | 0x50, _ :: _ :: i :: tail => (.index i.val false, tail)
  | 0x70, _ :: _ :: i :: tail => (.index i.val true, tail)
  | 0x51, _ :: _ :: i :: _ :: a :: v :: tail => (.mapIndex i.val (cell a v), tail)
  | 0x18, tail => (.member, tail)
  | _, tail => (.dup, tail)

private theorem read_op (op : Op) (ok : Valid op) :
    ∃ tag args, opFields op = tag :: args ∧ tag ≠ zero ∧
      ∀ tail, readOp tag (args ++ tail) = (op, tail) := by
  cases op with
  | insert n =>
    change n < 16 at ok
    have lt : 0x90 + n < Field.modulus := by unfold Field.modulus; omega
    rw [opFields, insertOpcode_eq_add_of_lt16 n ok]
    refine ⟨_, _, rfl, ?_, ?_⟩
    · simp [scalar, zero, Nat.mod_eq_of_lt lt]
    · intro tail
      simp [readOp, scalar, Nat.mod_eq_of_lt lt]
  | dup | member => exact ⟨_, _, rfl, by decide, fun _ => rfl⟩
  | push c b =>
    cases b <;> refine ⟨_, _, rfl, by decide, fun tail => ?_⟩ <;>
      exact congrArg (fun v => (Op.push v _, tail)) (cell_inverse c ok)
  | popeq c =>
    exact ⟨_, _, rfl, by decide, fun tail =>
      congrArg (fun v => (Op.popeq v, tail)) (cell_inverse c ok)⟩
  | index i b =>
    have eq : (scalar i).val = i := Nat.mod_eq_of_lt (by
      change i < 2^32 at ok
      unfold Field.modulus
      omega)
    cases b <;> refine ⟨_, _, rfl, by decide, fun tail => ?_⟩ <;>
      exact congrArg (fun j => (Op.index j _, tail)) eq
  | mapIndex i c =>
    change i < 2^32 ∧ c.Fits at ok
    have eq : (scalar i).val = i := Nat.mod_eq_of_lt (by unfold Field.modulus; omega)
    refine ⟨_, _, rfl, by decide, fun tail => ?_⟩
    change (Op.mapIndex (scalar i).val (cell c.alignment.scalar c.value), tail) = _
    rw [eq, cell_inverse c ok.2]

theorem payload_eq_iff_of_reader (encode : α → List Scalar)
    (read : Scalar → List Scalar → α × List Scalar) (valid : α → Prop)
    (step : ∀ op, valid op → ∃ tag args, encode op = tag :: args ∧ tag ≠ zero ∧
      ∀ tail, read tag (args ++ tail) = (op, tail))
    (xs ys : List (PreviewEntry α))
    (left : ∀ op ∈ activeProjection xs, valid op)
    (right : ∀ op ∈ activeProjection ys, valid op) :
    payload encode xs = payload encode ys ↔ coalesceNoops xs = coalesceNoops ys := by
  constructor
  · intro eq
    have inverse := recover_payload encode read valid step
    rw [← inverse xs left _ (Nat.le_refl _), ← inverse ys right _ (Nat.le_refl _), eq]
  · intro eq
    rw [← coalesceNoops_preserves_payload encode xs, eq, coalesceNoops_preserves_payload]

theorem payload_eq_iff (xs ys : List (PreviewEntry Op))
    (left : ∀ op ∈ activeProjection xs, Valid op)
    (right : ∀ op ∈ activeProjection ys, Valid op) :
    payload opFields xs = payload opFields ys ↔ coalesceNoops xs = coalesceNoops ys :=
  payload_eq_iff_of_reader opFields readOp Valid read_op xs ys left right

def Normalized : List (PreviewEntry α) → Prop
  | [] => True
  | .active _ :: rest => Normalized rest
  | .noop n :: rest => n ≠ 0 ∧ (∀ m tail, rest ≠ .noop m :: tail) ∧ Normalized rest

theorem coalesce_normalized (xs : List (PreviewEntry α)) (ok : Normalized xs) :
    coalesceNoops xs = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | active op => rw [coalesceNoops, ih ok]
    | noop n =>
      rw [Normalized] at ok
      rw [coalesceNoops, ih ok.2.2]
      cases rest with
      | nil => simp [prependNoop, ok.1]
      | cons y ys =>
        cases y with
        | active op => simp [prependNoop, ok.1]
        | noop m => exact False.elim (ok.2.1 m ys rfl)

theorem normalized_unique (xs ys : List (PreviewEntry Op))
    (left : ∀ op ∈ activeProjection xs, Valid op)
    (right : ∀ op ∈ activeProjection ys, Valid op)
    (nx : Normalized xs) (ny : Normalized ys)
    (same : payload opFields xs = payload opFields ys) : xs = ys := by
  simpa only [coalesce_normalized xs nx, coalesce_normalized ys ny] using
    (payload_eq_iff xs ys left right).mp same

end Noctium.Verification.FlatImpact
