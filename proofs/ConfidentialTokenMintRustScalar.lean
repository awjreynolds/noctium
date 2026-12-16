import proofs.ConfidentialTokenMintBitProcessor
import proofs.ConfidentialTokenMintRustDigest

/-! Model the native-field branches of midnight-zkir 7a51b33, ir_vm.rs
lines 283–295, 348–372, 401–422, 466, 538–588 and 725–745. Field addition and multiplication
use Fin arithmetic. Equality compares canonical representatives. The VM
inserts into its memory map, whereas the typed checker requires a fresh
wire. We prove the relationship without assuming a fresh destination. -/

namespace OpenZeppelinPort.ConfidentialTokenMintRustScalar

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorScalar
open ConfidentialTokenMintProcessorTyped ConfidentialTokenMintProcessorWhole
open ConfidentialTokenMintBitProcessor
open ConfidentialTokenMintJubjubConversion

def asBool (value : Scalar) : Option _root_.Bool :=
  if value = zero then some .false else if value = one then some .true else none

private def binary (s : TypedState) (a b : Operand) (f : Scalar → Scalar → Scalar) :
    Option Scalar := do
  let x ← readOperand s.scalar a
  let y ← readOperand s.scalar b
  return f x y

private def selectValue (s : TypedState) (guard a b : Operand) : Option Scalar := do
  let condition ← readOperand s.scalar guard
  let chooseFirst ← asBool condition
  let x ← readOperand s.scalar a
  let y ← readOperand s.scalar b
  return if chooseFirst then x else y

inductive Writes where
  | checked
  | insert

def insertNative (s : TypedState) (name : String) (v : Scalar) : TypedState :=
  { s with scalar := { s.scalar with
    memory := fun key => if key = name then some v else s.scalar.memory key } }

private def storeValue (mode : Writes) (s : TypedState) (name : String)
    (result : Option Scalar) : Option TypedState := do
  let v ← result
  match mode with
  | .checked => putNative s name v
  | .insert => some (insertNative s name v)

def fieldStep (mode : Writes) (ctx : EvalContext) (s : TypedState) : Row → Option TypedState
  | .scalar (.add a b name) => storeValue mode s name (binary s a b (· + ·))
  | .scalar (.mul a b name) => storeValue mode s name (binary s a b (· * ·))
  | .scalar (.testEq a b name) =>
    storeValue mode s name (binary s a b fun x y => bit (decide (x.val = y.val)))
  | .scalar (.select guard a b name) => storeValue mode s name (selectValue s guard a b)
  | .scalar (.boolean a) => do
    let x ← readOperand s.scalar a
    let _ ← asBool x
    return s
  | .scalar (.assert a) => do
    let x ← readOperand s.scalar a
    let passed ← asBool x
    if passed then some s else none
  | .scalar (.equal a b) => do
    let x ← readOperand s.scalar a
    let y ← readOperand s.scalar b
    if x.val = y.val then some s else none
  | .scalarFromNative operand name => do
    let x ← readOperand s.scalar operand
    putExponent s name (reduceNative x)
  | .encode source name => do
    let exponent ← s.exponent source
    let value ← encodeOne exponent
    putNative s name value
  | .persistentHash alignment inputs dst => do
    let values ← readMany s.scalar inputs
    let bytes ← ConfidentialTokenMintRustDigest.hashBytes alignment values
    let digest ← (ctx.persistentHash32 bytes).toOption
    if validDigest digest then putDigest s dst digest else none
  | .bytesIntoNatives source lo hi => do
    let digest ← s.digest source
    if !validDigest digest then none
    else
      let pair := ConfidentialTokenMintRustDigest.outputs digest
      let next ← putNative s lo pair.1
      putNative next hi pair.2
  | row => byteStep ctx s row

private theorem store_insert {s next : TypedState} {name : String} {result : Option Scalar}
    (ok : storeValue .checked s name result = some next) :
    storeValue .insert s name result = some next := by
  cases result with
  | none => contradiction
  | some value =>
    cases h : s.scalar.memory name with
    | some _ => simp [storeValue, putNative, put, h] at ok
    | none => simpa [storeValue, putNative, put, insertNative, h] using ok

private theorem fresh_store {s : TypedState} {dst : String} (result : Option Scalar)
    (free : s.scalar.memory dst = none) :
    storeValue .insert s dst result = storeValue .checked s dst result := by
  cases result <;> simp [storeValue, putNative, put, free, insertNative]

theorem fresh_scalar (ctx : EvalContext) (s : TypedState) (ins : Instruction)
    (free : ∀ k ∈ (Row.scalar ins).destinations.map Prod.fst, s.scalar.memory k = none) :
    fieldStep .insert ctx s (.scalar ins) = fieldStep .checked ctx s (.scalar ins) := by
  cases ins with
  | add | mul | testEq | select => exact fresh_store _ (free _ (by simp [Row.destinations]))
  | _ => rfl

theorem accepted_insert {ctx : EvalContext} {s next : TypedState} {row : Row}
    (ok : fieldStep .checked ctx s row = some next) :
    fieldStep .insert ctx s row = some next := by
  cases row with
  | scalar ins =>
    cases ins with
    | add | mul | testEq | select => exact store_insert ok
    | _ => exact ok
  | _ => exact ok

theorem checked_step_eq (ctx : EvalContext) (s : TypedState) (row : Row) :
    fieldStep .checked ctx s row = byteStep ctx s row := by
  cases row with
  | scalar ins =>
    cases ins with
    | add a b name | mul a b name =>
      cases ha : readOperand s.scalar a <;> cases hb : readOperand s.scalar b <;>
        simp [fieldStep, storeValue, binary, byteStep, stepTyped, step, ha, hb, putNative] <;> rfl
    | equal a b | testEq a b _ =>
      cases ha : readOperand s.scalar a <;> cases hb : readOperand s.scalar b <;>
        simp [fieldStep, storeValue, binary, byteStep, stepTyped, step, ha, hb, putNative,
          ← Fin.ext_iff] <;> split <;> rfl
    | boolean a | «assert» a =>
      cases ha : readOperand s.scalar a with
      | none => simp [fieldStep, byteStep, stepTyped, step, ha]
      | some x =>
        by_cases hz : x = zero
        · subst x
          simp [fieldStep, byteStep, stepTyped, step, ha, asBool, zero_ne_one]
        · by_cases ho : x = one <;>
            simp [fieldStep, byteStep, stepTyped, step, ha, asBool, hz, ho, Ne.symm zero_ne_one]
    | select guard a b name =>
      cases hg : readOperand s.scalar guard with
      | none => simp [fieldStep, byteStep, stepTyped, step, storeValue, selectValue, hg]
      | some g =>
        cases ha : readOperand s.scalar a <;> cases hb : readOperand s.scalar b <;>
          by_cases hz : g = zero <;> by_cases ho : g = one <;>
          simp_all [fieldStep, byteStep, stepTyped, step, storeValue, selectValue, putNative,
            asBool, zero_ne_one, Ne.symm zero_ne_one]
    | _ => rfl
  | scalarFromNative operand name =>
    simp only [fieldStep, byteStep, stepTyped, reduce_exact]
  | encode source name =>
    cases h : s.exponent source <;> simp [fieldStep, byteStep, stepTyped, h, encode_exact]
  | persistentHash alignment inputs dst =>
    simp only [fieldStep, byteStep, stepTyped, ConfidentialTokenMintRustDigest.hashBytes_eq]
  | bytesIntoNatives source lo hi =>
    cases found : s.digest source with
    | none => simp [fieldStep, byteStep, stepTyped, found]
    | some digest =>
      cases ok : validDigest digest with
      | «false» => simp [fieldStep, byteStep, stepTyped, found, ok]
      | «true» =>
        have valid := (validDigest_iff digest).mp ok
        simp [fieldStep, byteStep, stepTyped, found, ok,
          ConfidentialTokenMintRustDigest.outputs_exact valid]
  | _ => rfl

def fieldRun (mode : Writes) (ctx : EvalContext) (s : TypedState) :
    List Row → Option TypedState
  | [] => some s
  | row :: rest => do
    let next ← fieldStep mode ctx s row
    fieldRun mode ctx next rest

def fieldFinished (mode : Writes) (ctx : EvalContext) (s : TypedState) (rows : List Row) :=
  (fieldRun mode ctx s rows).bind finishTyped

theorem checked_run_eq (ctx : EvalContext) (s : TypedState) (rows : List Row) :
    fieldRun .checked ctx s rows = byteRun ctx s rows := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rows ih =>
    rw [fieldRun, byteRun, checked_step_eq]
    cases byteStep ctx s row with
    | none => rfl
    | some next => exact ih next

theorem checked_finished_eq (ctx : EvalContext) (s : TypedState) (rows : List Row)
    (allowed : rows.all supported = _root_.Bool.true) :
    fieldFinished .checked ctx s rows = runFinished ctx s rows := by
  rw [fieldFinished, checked_run_eq]
  exact finished_eq ctx s rows allowed

private theorem insert_run {ctx : EvalContext} {s final : TypedState} {rows : List Row}
    (ok : fieldRun .checked ctx s rows = some final) :
    fieldRun .insert ctx s rows = some final := by
  induction rows generalizing s with
  | nil => exact ok
  | cons row rows ih =>
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [fieldRun, accepted_insert first]
    exact ih rest

/-- Every accepted execution still produces exactly the same final state
when the native arithmetic, equality and selection outputs use map insertion. -/
theorem insert_finished {ctx : EvalContext} {s final : TypedState} {rows : List Row}
    (allowed : rows.all supported = _root_.Bool.true)
    (accepted : runFinished ctx s rows = some final) :
    fieldFinished .insert ctx s rows = some final := by
  rw [← checked_finished_eq ctx s rows allowed] at accepted
  obtain ⟨middle, ran, finished⟩ := Option.bind_eq_some_iff.mp accepted
  exact Option.bind_eq_some_iff.mpr ⟨middle, insert_run ran, finished⟩

/-- A repeated output is outside the decoded SSA fragment. Map insertion
alone would overwrite the existing value, so the converse needs freshness. -/
theorem occupied_output (ctx : EvalContext) (s : TypedState) (name : String)
    (occupied : s.scalar.memory name = some one) :
    let row := Row.scalar (.add (.immediate zero) (.immediate zero) name)
    fieldStep .checked ctx s row = none ∧
    (fieldStep .insert ctx s row >>= fun out => out.scalar.memory name) = some zero := by
  simp [fieldStep, storeValue, binary, readOperand, putNative, put, occupied, insertNative]
  rfl

theorem missing_unselected_operand (ctx : EvalContext) (s : TypedState) (name dst : String)
    (missing : s.scalar.memory name = none) :
    fieldStep .insert ctx s (.scalar (.select (.immediate one) (.immediate zero)
      (.reference name) dst)) = none := by
  simp [fieldStep, storeValue, selectValue, readOperand, asBool, missing]

end OpenZeppelinPort.ConfidentialTokenMintRustScalar
