import proofs.ConfidentialTokenMintRustPoint

/-! Complete the insertion model for public and private input, comparison,
scalar conversion, encoding, hash and digest extraction. Memory still has
four typed lanes. Agreement concerns successful executions and does not
assume all malformed programs reject under map insertion. -/

namespace OpenZeppelinPort.ConfidentialTokenMintRustWrites

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorScalar
open ConfidentialTokenMintProcessorTyped ConfidentialTokenMintProcessorWhole
open ConfidentialTokenMintRustBits ConfidentialTokenMintBitProcessor
open ConfidentialTokenMintJubjubConversion ConfidentialTokenMintRustScalar
open ConfidentialTokenMintRustPoint

def input (s : TypedState) (v : Visibility) (name : String) : Option TypedState := do
  match v with
  | .public =>
    let value :: tail := s.scalar.publicTape | none
    return insertNative { s with scalar := { s.scalar with publicTape := tail } } name value
  | .private =>
    let value :: tail := s.scalar.privateTape | none
    return insertNative { s with scalar := { s.scalar with privateTape := tail } } name value

def insertStep (ctx : EvalContext) (s : TypedState) : Row → Option TypedState
  | .scalar (.input v name) => input s v name
  | .scalar (.lessThan a b width name) => do
    let left ← readOperand s.scalar a
    let x ← (resolveBits left width).map fromBits
    let right ← readOperand s.scalar b
    let y ← (resolveBits right width).map fromBits
    return insertNative s name (bit (decide (x.val < y.val)))
  | .scalarFromNative operand dst => do
    let x ← readOperand s.scalar operand
    return { s with exponent := fun key =>
      if key = dst then some (reduceNative x) else s.exponent key }
  | .encode source dst => do
    let n ← s.exponent source
    let value ← encodeOne n
    return insertNative s dst value
  | .persistentHash alignment inputs dst => do
    let values ← readMany s.scalar inputs
    let bytes ← ConfidentialTokenMintRustDigest.hashBytes alignment values
    let digest ← (ctx.persistentHash32 bytes).toOption
    return { s with digest := fun key =>
      if key = dst then some digest else s.digest key }
  | .bytesIntoNatives source lo hi => do
    let digest ← s.digest source
    let pair := ConfidentialTokenMintRustDigest.outputs digest
    return insertNative (insertNative s lo pair.1) hi pair.2
  | row => pointStep ctx s row

private theorem input_ok {ctx : EvalContext} {s next : TypedState} {v : Visibility}
    {name : String} (ok : pointStep ctx s (.scalar (.input v name)) = some next) :
    input s v name = some next := by
  change (do
    let t ← popInput s.scalar v name
    pure { s with scalar := t } : Option TypedState) = some next at ok
  cases v with
  | «public» =>
    cases h : s.scalar.publicTape <;> cases m : s.scalar.memory name <;>
      simp [popInput, h, put, m, input, insertNative] at ok ⊢ <;> exact ok
  | «private» =>
    cases h : s.scalar.privateTape <;> cases m : s.scalar.memory name <;>
      simp [popInput, h, put, m, input, insertNative] at ok ⊢ <;> exact ok

theorem step_ok {ctx : EvalContext} {s next : TypedState} {row : Row}
    (ok : pointStep ctx s row = some next) : insertStep ctx s row = some next := by
  cases row with
  | scalar ins =>
    cases ins with
    | input v name => exact input_ok ok
    | lessThan a b width name =>
      obtain ⟨left, l, rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨right, r, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨y, hy, stored⟩ := Option.bind_eq_some_iff.mp rest
      rw [insertStep, l]
      exact Option.bind_eq_some_iff.mpr ⟨left, rfl, Option.bind_eq_some_iff.mpr
        ⟨x, hx, Option.bind_eq_some_iff.mpr ⟨right, r, Option.bind_eq_some_iff.mpr
          ⟨y, hy, congrArg some (writeNative stored)⟩⟩⟩⟩
    | _ => exact ok
  | scalarFromNative operand dst =>
    obtain ⟨x, found, stored⟩ := Option.bind_eq_some_iff.mp ok
    refine Option.bind_eq_some_iff.mpr ⟨x, found, ?_⟩
    unfold putExponent at stored
    split at stored <;> first | contradiction | exact stored
  | encode source dst =>
    obtain ⟨n, found, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨value, encoded, stored⟩ := Option.bind_eq_some_iff.mp rest
    exact Option.bind_eq_some_iff.mpr ⟨n, found, Option.bind_eq_some_iff.mpr
      ⟨value, encoded, congrArg some (writeNative stored)⟩⟩
  | persistentHash alignment inputs dst =>
    obtain ⟨values, found, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨bytes, packed, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨digest, hashed, stored⟩ := Option.bind_eq_some_iff.mp rest
    refine Option.bind_eq_some_iff.mpr ⟨values, found, Option.bind_eq_some_iff.mpr
      ⟨bytes, packed, Option.bind_eq_some_iff.mpr ⟨digest, hashed, ?_⟩⟩⟩
    split at stored <;> try contradiction
    unfold putDigest at stored
    split at stored <;> first | contradiction | exact stored
  | bytesIntoNatives source lo hi =>
    obtain ⟨digest, found, rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest <;> try contradiction
    obtain ⟨mid, first, second⟩ := Option.bind_eq_some_iff.mp rest
    simp [insertStep, found, writeNative first, writeNative second]
  | _ => exact ok

def insertRun (ctx : EvalContext) (s : TypedState) : List Row → Option TypedState
  | [] => some s
  | row :: rest => do
    let next ← insertStep ctx s row
    insertRun ctx next rest

theorem run_ok {ctx : EvalContext} {s final : TypedState} {rows : List Row}
    (ok : pointRun ctx s rows = some final) : insertRun ctx s rows = some final := by
  induction rows generalizing s with
  | nil => exact ok
  | cons row rows ih =>
    obtain ⟨mid, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [insertRun, step_ok first]
    exact ih rest

theorem finished_ok {ctx : EvalContext} {s final : TypedState} {rows : List Row}
    (allowed : rows.all supported = _root_.Bool.true)
    (accepted : runFinished ctx s rows = some final) :
    (insertRun ctx s rows).bind finishTyped = some final := by
  obtain ⟨mid, ran, finished⟩ := Option.bind_eq_some_iff.mp (accepted_finished allowed accepted)
  exact Option.bind_eq_some_iff.mpr ⟨mid, run_ok ran, finished⟩

end OpenZeppelinPort.ConfidentialTokenMintRustWrites
