import proofs.ConfidentialTokenMintRustScalar

/-! The Jubjub branches of midnight-zkir 7a51b33 use subgroup elements
and map insertion. Model subgroup admission by pointValid and keep the
group operations abstract. Only FromCoordinates checks membership here.
The checked processor additionally checks returned coordinates, validates
intermediates and requires fresh destinations. -/

namespace OpenZeppelinPort.ConfidentialTokenMintRustPoint

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorScalar
open ConfidentialTokenMintProcessorTyped ConfidentialTokenMintProcessorWhole
open ConfidentialTokenMintRustScalar ConfidentialTokenMintBitProcessor

def insertPoint (s : TypedState) (name : String) (p : Nat × Nat) : TypedState :=
  { s with point := fun key => if key = name then some p else s.point key }

def pointStep (ctx : EvalContext) (s : TypedState) : Row → Option TypedState
  | .fromCoordinates x y dst => do
    let a ← readOperand s.scalar x
    let b ← readOperand s.scalar y
    let p := (a.val, b.val)
    if (ctx.jubjub.pointValid p).isOk then some (insertPoint s dst p) else none
  | .intoCoordinates source x y => do
    let p ← s.point source
    return insertNative (insertNative s x (scalar p.1)) y (scalar p.2)
  | .mulGenerator source dst => do
    let n ← s.exponent source
    let p ← (ctx.jubjub.mulGenerator n.val).toOption
    return insertPoint s dst p
  | .pointMul source exponentName dst => do
    let p ← s.point source
    let n ← s.exponent exponentName
    let q ← (ctx.jubjub.mul p n.val).toOption
    return insertPoint s dst q
  | .pointAdd x y dst => do
    let p ← s.point x
    let q ← s.point y
    let sum ← (ctx.jubjub.add p q).toOption
    return insertPoint s dst sum
  | row => fieldStep .insert ctx s row

private theorem store {ctx : EvalContext} {s next : TypedState} {dst : String} {p : Nat × Nat}
    (ok : (if validPoint ctx p then putPoint s dst p else none) = some next) :
    validPoint ctx p = _root_.Bool.true ∧ some (insertPoint s dst p) = some next := by
  split at ok <;> try contradiction
  refine ⟨by assumption, ?_⟩
  unfold putPoint at ok
  split at ok <;> first | contradiction | exact ok

private theorem writeNative {s next : TypedState} {dst : String} {v : Scalar}
    (ok : putNative s dst v = some next) : insertNative s dst v = next := by
  cases h : s.scalar.memory dst with
  | some _ => simp [putNative, put, h] at ok
  | none => simpa [putNative, put, h, insertNative] using ok

theorem accepted_step {ctx : EvalContext} {s next : TypedState} {row : Row}
    (ok : fieldStep .insert ctx s row = some next) :
    pointStep ctx s row = some next := by
  cases row with
  | fromCoordinates x y dst =>
    obtain ⟨u, left, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v, right, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨p, _, stored⟩ := Option.bind_eq_some_iff.mp rest
    split at stored <;> try contradiction
    subst p
    obtain ⟨checked, written⟩ := store stored
    have admitted := (Bool.and_eq_true_iff.mp checked).2
    simpa [pointStep, left, right, admitted] using written
  | intoCoordinates source x y =>
    obtain ⟨p, found, stored⟩ := Option.bind_eq_some_iff.mp ok
    split at stored <;> try contradiction
    obtain ⟨mid, first, second⟩ := Option.bind_eq_some_iff.mp stored
    simp [pointStep, found, writeNative first, writeNative second]
  | mulGenerator source dst =>
    obtain ⟨n, found, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨p, generated, stored⟩ := Option.bind_eq_some_iff.mp rest
    simpa [pointStep, found, generated] using (store stored).2
  | pointMul source exponentName dst =>
    obtain ⟨p, point, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨n, exponent, action⟩ := Option.bind_eq_some_iff.mp rest
    split at action <;> try contradiction
    obtain ⟨q, product, stored⟩ := Option.bind_eq_some_iff.mp action
    simpa [pointStep, point, exponent, product] using (store stored).2
  | pointAdd x y dst =>
    obtain ⟨p, left, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨q, right, action⟩ := Option.bind_eq_some_iff.mp rest
    split at action <;> try contradiction
    obtain ⟨sum, added, stored⟩ := Option.bind_eq_some_iff.mp action
    simpa [pointStep, left, right, added] using (store stored).2
  | _ => exact ok

def pointRun (ctx : EvalContext) (s : TypedState) : List Row → Option TypedState
  | [] => some s
  | row :: rest => do
    let next ← pointStep ctx s row
    pointRun ctx next rest

theorem accepted_run {ctx : EvalContext} {s final : TypedState} {rows : List Row}
    (ok : fieldRun .insert ctx s rows = some final) : pointRun ctx s rows = some final := by
  induction rows generalizing s with
  | nil => exact ok
  | cons row rows ih =>
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [pointRun, accepted_step first]
    exact ih rest

theorem accepted_finished {ctx : EvalContext} {s final : TypedState} {rows : List Row}
    (allowed : rows.all supported = _root_.Bool.true)
    (accepted : runFinished ctx s rows = some final) :
    (pointRun ctx s rows).bind finishTyped = some final := by
  obtain ⟨mid, ran, finished⟩ := Option.bind_eq_some_iff.mp (insert_finished allowed accepted)
  exact Option.bind_eq_some_iff.mpr ⟨mid, accepted_run ran, finished⟩

/-- Coordinate admission depends only on subgroup membership. The original
finite coordinates are stored even when a prior point occupies the name. -/
theorem admission (ctx : EvalContext) (s : TypedState) (x y : Scalar) (dst : String) :
    (pointStep ctx s (.fromCoordinates (.immediate x) (.immediate y) dst) >>=
      fun out => out.point dst) =
    if (ctx.jubjub.pointValid (x.val, y.val)).isOk then some (x.val, y.val) else none := by
  cases h : (ctx.jubjub.pointValid (x.val, y.val)).isOk <;>
    simp [pointStep, readOperand, h, insertPoint]

/-- Outside the decoded SSA fragment, aliasing the two outputs leaves
the second coordinate in the VM. The checked processor rejects the row. -/
theorem aliased_outputs (ctx : EvalContext) (s : TypedState) (src dst : String)
    (p : Nat × Nat) (found : s.point src = some p) :
    stepTyped ctx s (.intoCoordinates src dst dst) = none ∧
    (pointStep ctx s (.intoCoordinates src dst dst) >>= fun out => out.scalar.memory dst) =
      some (scalar p.2) := by
  cases h : s.scalar.memory dst <;>
    simp [stepTyped, found, putNative, put, h, pointStep, insertNative]

end OpenZeppelinPort.ConfidentialTokenMintRustPoint
