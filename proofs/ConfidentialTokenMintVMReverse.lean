import proofs.ConfidentialTokenMintDecoderSSA
import proofs.ConfidentialTokenMintVMValues

/-! Reverse the insertion simulation for decoded mint programs. These
assumptions concern the evaluation context, not the success of a typed
execution. In particular the coordinate predicate is still abstract. -/
namespace OpenZeppelinPort.ConfidentialTokenMintVMReverse

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorScalar
open ConfidentialTokenMintProcessorTyped ConfidentialTokenMintProcessorWhole
open ConfidentialTokenMintBitProcessor ConfidentialTokenMintRustScalar
open ConfidentialTokenMintRustPoint ConfidentialTokenMintRustWrites
open ConfidentialTokenMintDecoderSSA ConfidentialTokenMintTaggedMemory
open ConfidentialTokenMintWireStep ConfidentialTokenMintVMValues

structure OracleLaws (ctx : EvalContext) : Prop where
  coordinates : ∀ (x y : Scalar), (ctx.jubjub.pointValid (x.val, y.val)).isOk = _root_.Bool.true →
    (ctx.jubjub.fromCoordinates x.val y.val).toOption = some (x.val, y.val)
  generator : ∀ n p, (ctx.jubjub.mulGenerator n).toOption = some p →
    validPoint ctx p = _root_.Bool.true
  mul : ∀ p n q, validPoint ctx p = _root_.Bool.true →
    (ctx.jubjub.mul p n).toOption = some q → validPoint ctx q = _root_.Bool.true
  add : ∀ p q r, validPoint ctx p = _root_.Bool.true → validPoint ctx q = _root_.Bool.true →
    (ctx.jubjub.add p q).toOption = some r → validPoint ctx r = _root_.Bool.true
  hash : ∀ bytes d, (ctx.persistentHash32 bytes).toOption = some d →
    validDigest d = _root_.Bool.true

private theorem pair {s : TypedState} {x y : String} (a b : Scalar)
    (fx : s.scalar.memory x = none) (fy : s.scalar.memory y = none) (ne : x ≠ y) :
    (putNative s x a >>= fun mid => putNative mid y b) =
      some (insertNative (insertNative s x a) y b) := by
  simp [putNative, put, fx, fy, Ne.symm ne, insertNative]

theorem reverse_step {ctx : EvalContext} {s next : TypedState} {row : Row}
    (laws : OracleLaws ctx) (good : Good ctx s)
    (free : ∀ k ∈ row.destinations.map Prod.fst, s.scalar.memory k = none ∧ emptyAux s k)
    (distinct : (row.destinations.map Prod.fst).Nodup)
    (allowed : supported row = _root_.Bool.true)
    (ok : insertStep ctx s row = some next) :
    stepTyped ctx s row = some next := by
  rw [← byteStep_eq ctx s row allowed, ← checked_step_eq]
  cases row with
  | scalar ins =>
    rw [← fresh_scalar ctx s ins (fun k mem => (free k mem).1)]
    cases ins with
    | input v dst =>
      have h := (free dst (by simp [Row.destinations])).1
      cases v with
      | «public» =>
        cases t : s.scalar.publicTape <;>
          simp [insertStep, input, fieldStep, byteStep, stepTyped, step, popInput, put,
            h, t, insertNative] at ok ⊢ <;> exact ok
      | «private» =>
        cases t : s.scalar.privateTape <;>
          simp [insertStep, input, fieldStep, byteStep, stepTyped, step, popInput, put,
            h, t, insertNative] at ok ⊢ <;> exact ok
    | lessThan a b w dst =>
      have h := (free dst (by simp [Row.destinations])).1
      obtain ⟨l, left, rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨r, right, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨y, hy, result⟩ := Option.bind_eq_some_iff.mp rest
      refine Option.bind_eq_some_iff.mpr ⟨l, left, Option.bind_eq_some_iff.mpr
        ⟨x, hx, Option.bind_eq_some_iff.mpr ⟨r, right, Option.bind_eq_some_iff.mpr
          ⟨y, hy, ?_⟩⟩⟩⟩
      simpa [putNative, put, h, insertNative] using result
    | _ => exact ok
  | fromCoordinates x y dst =>
    have h := (free dst (by simp [Row.destinations])).2.2.1
    obtain ⟨a, left, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, right, result⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at result
    split at result <;> try contradiction
    rename_i admitted
    simpa [fieldStep, byteStep, stepTyped, left, right, laws.coordinates a b admitted,
      validPoint, a.isLt, b.isLt, admitted, putPoint, h, insertPoint] using result
  | intoCoordinates source x y =>
    have hx := (free x (by simp [Row.destinations])).1
    have hy := (free y (by simp [Row.destinations])).1
    have ne : x ≠ y := by simpa [Row.destinations] using distinct
    obtain ⟨p, found, result⟩ := Option.bind_eq_some_iff.mp ok
    refine Option.bind_eq_some_iff.mpr ⟨_, found, ?_⟩
    simp only [good.point source p found, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact (pair _ _ hx hy ne).trans result
  | mulGenerator source dst =>
    have h := (free dst (by simp [Row.destinations])).2.2.1
    obtain ⟨n, found, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨p, generated, result⟩ := Option.bind_eq_some_iff.mp rest
    simpa [fieldStep, byteStep, stepTyped, found, generated, laws.generator _ _ generated,
      putPoint, h, insertPoint] using result
  | pointMul source exponentName dst =>
    have h := (free dst (by simp [Row.destinations])).2.2.1
    obtain ⟨p, point, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨n, exponent, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨q, product, result⟩ := Option.bind_eq_some_iff.mp rest
    have vp := good.point _ _ point
    simpa [fieldStep, byteStep, stepTyped, point, exponent, product, vp,
      laws.mul _ _ _ vp product, putPoint, h, insertPoint] using result
  | pointAdd x y dst =>
    have h := (free dst (by simp [Row.destinations])).2.2.1
    obtain ⟨p, left, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨q, right, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨r, sum, result⟩ := Option.bind_eq_some_iff.mp rest
    have vp := good.point _ _ left
    have vq := good.point _ _ right
    simpa [fieldStep, byteStep, stepTyped, left, right, sum, vp, vq,
      laws.add _ _ _ vp vq sum, putPoint, h, insertPoint] using result
  | scalarFromNative operand dst =>
    have h := (free dst (by simp [Row.destinations])).2.1
    obtain ⟨n, found, result⟩ := Option.bind_eq_some_iff.mp ok
    simpa [fieldStep, found, putExponent, h] using result
  | encode source dst =>
    have h := (free dst (by simp [Row.destinations])).1
    obtain ⟨n, found, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v, encoded, result⟩ := Option.bind_eq_some_iff.mp rest
    simpa [fieldStep, found, encoded, putNative, put, h, insertNative] using result
  | persistentHash alignment inputs dst =>
    have h := (free dst (by simp [Row.destinations])).2.2.2
    obtain ⟨values, found, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨bytes, packed, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨digest, hashed, result⟩ := Option.bind_eq_some_iff.mp rest
    simpa [fieldStep, found, packed, hashed, laws.hash _ _ hashed, putDigest, h] using result
  | bytesIntoNatives source x y =>
    have hx := (free x (by simp [Row.destinations])).1
    have hy := (free y (by simp [Row.destinations])).1
    have ne : x ≠ y := by simpa [Row.destinations] using distinct
    obtain ⟨d, found, result⟩ := Option.bind_eq_some_iff.mp ok
    refine Option.bind_eq_some_iff.mpr ⟨_, found, ?_⟩
    simp only [good.digest _ _ found, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact (pair _ _ hx hy ne).trans result
  | guardedImpact => exact ok

private theorem reverse_run {ctx : EvalContext} {s : TypedState} {final : Packed}
    {rows : List Row} {names : List String}
    (laws : OracleLaws ctx) (good : Good ctx s) (sep : Separate s) (bound : Bound s names)
    (unique : (wires names rows).Nodup) (allowed : rows.all supported = _root_.Bool.true)
    (ran : packedRun ctx (pack s) rows = some final) :
    runTyped ctx s rows = some (unpack final) := by
  induction rows generalizing s names with
  | nil =>
    cases ran
    rw [unpack_pack s sep]
    rfl
  | cons row rows ih =>
    rw [packedRun, unpack_pack s sep] at ran
    obtain ⟨mid, first, rest⟩ := Option.bind_eq_some_iff.mp ran
    rw [wires] at unique
    obtain ⟨distinct, _, apart⟩ := List.nodup_append.mp (initial_unique unique)
    have fresh : ∀ k ∈ row.destinations.map Prod.fst, k ∉ names :=
      fun k mem present => apart k mem k present rfl
    obtain ⟨width, widths⟩ := Bool.and_eq_true_iff.mp allowed
    have stepOk := reverse_step laws good (fun k mem => bound k (fresh k mem))
      distinct width first
    obtain ⟨separated, inside⟩ := preserve sep bound fresh stepOk
    exact Option.bind_eq_some_iff.mpr ⟨mid, stepOk,
      ih (preserved good stepOk) separated inside unique widths rest⟩

/-- The packed model must consume every tape, just like the checked model. -/
def finished (ctx : EvalContext) (s : TypedState) (rows : List Row) : Option TypedState := do
  let final ← packedRun ctx (pack s) rows
  finishTyped (unpack final)

/-- Acceptance in the tagged insertion model suffices for checked execution,
including the full final memory, transcript and tape state. -/
theorem to_checked {json : Lean.Json} {program : MintProgram} {ctx : EvalContext}
    {s final : TypedState} (decoded : decode json = .ok program)
    (laws : OracleLaws ctx) (good : Good ctx s) (sep : Separate s)
    (bound : Bound s program.arguments) (ok : finished ctx s program.rows = some final) :
    runFinished ctx s program.rows = some final := by
  obtain ⟨unique, widths⟩ := decoded_valid decoded
  obtain ⟨last, ran, done⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.bind_eq_some_iff.mpr ⟨unpack last,
    reverse_run laws good sep bound unique widths ran, done⟩

theorem agreement {json : Lean.Json} {program : MintProgram} {ctx : EvalContext}
    {s : TypedState} (decoded : decode json = .ok program)
    (laws : OracleLaws ctx) (good : Good ctx s) (sep : Separate s)
    (bound : Bound s program.arguments) :
    finished ctx s program.rows = runFinished ctx s program.rows := by
  cases checked : runFinished ctx s program.rows with
  | none =>
    cases h : finished ctx s program.rows with
    | none => rfl
    | some final =>
      have same := to_checked decoded laws good sep bound h
      rw [checked] at same
      contradiction
  | some final =>
    have same := decoded_packed decoded sep bound checked
    obtain ⟨last, ran, eq⟩ := Option.map_eq_some_iff.mp same
    obtain ⟨mid, _, done⟩ := Option.bind_eq_some_iff.mp checked
    have midEq := (finishTyped_exact_tapes done).1
    subst mid
    exact Option.bind_eq_some_iff.mpr ⟨last, ran, eq.symm ▸ done⟩

end OpenZeppelinPort.ConfidentialTokenMintVMReverse
