import proofs.ConfidentialTokenMintProcessorScalar
import proofs.ConfidentialTokenMintNativeCredit
import proofs.ConfidentialTokenMintNativeSeed
import proofs.ConfidentialTokenMintSeedCompleteness

/-! Four typed rows of the current 317-row mint processor. Every output is
computed into write-once memory. Oracle results are checked before insertion. -/

namespace OpenZeppelinPort.ConfidentialTokenMintProcessorTyped

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintNativeCredit ConfidentialTokenMintNativeSeed
open ConfidentialTokenMintProcessorScalar

structure TypedState where
  scalar : ScalarState
  exponent : String → Option (Fin Jubjub.scalarOrder)
  point : String → Option (Nat × Nat)
  digest : String → Option (List Nat)

def putExponent (s : TypedState) (name : String) (value : Fin Jubjub.scalarOrder) :
    Option TypedState :=
  if (s.exponent name).isSome then none
  else some { s with exponent := fun found => if found = name then some value else s.exponent found }

def putPoint (s : TypedState) (name : String) (value : Nat × Nat) : Option TypedState :=
  if (s.point name).isSome then none
  else some { s with point := fun found => if found = name then some value else s.point found }

def putDigest (s : TypedState) (name : String) (value : List Nat) : Option TypedState :=
  if (s.digest name).isSome then none
  else some { s with digest := fun found => if found = name then some value else s.digest found }

def validPoint (ctx : EvalContext) (p : Nat × Nat) : _root_.Bool :=
  decide (p.1 < Field.modulus) && decide (p.2 < Field.modulus) &&
    (ctx.jubjub.pointValid p).isOk

def validDigest (bytes : List Nat) : _root_.Bool :=
  bytes.length == 32 && bytes.all (fun b => decide (b < 256))

def putNative (s : TypedState) (name : String) (value : Scalar) : Option TypedState := do
  let scalar ← put s.scalar name value
  return { s with scalar }

def stepTyped (ctx : EvalContext) (s : TypedState) : Row → Option TypedState
  | .scalarFromNative value dst => do
    let native ← readOperand s.scalar value
    putExponent s dst ⟨native.val % Jubjub.scalarOrder, Nat.mod_lt _ (by decide)⟩
  | .mulGenerator source dst => do
    let exponent ← s.exponent source
    let point ← (ctx.jubjub.mulGenerator exponent.val).toOption
    if validPoint ctx point then putPoint s dst point else none
  | .persistentHash alignment inputs dst => do
    let values ← readMany s.scalar inputs
    let preimage ← preimage alignment values
    let digest ← (ctx.persistentHash32 preimage).toOption
    if validDigest digest then putDigest s dst digest else none
  | .bytesIntoNatives source lo hi => do
    let digest ← s.digest source
    if !validDigest digest then none
    else
      let low := scalar (NativeRelationJson.littleEndianValue (digest.take 31))
      let high := scalar (digest[31]?.getD 0)
      let next ← putNative s lo low
      putNative next hi high
  | .scalar instruction => do
    let scalar ← ConfidentialTokenMintProcessorScalar.step s.scalar (.scalar instruction)
    return { s with scalar }
  | _ => none

def runTyped (ctx : EvalContext) (s : TypedState) : List Row → Option TypedState
  | [] => some s
  | row :: rest => do
    let next ← stepTyped ctx s row
    runTyped ctx next rest

def typedRows : List Row := previousRows.drop 8 ++ epochRows

def startMemory (amount epoch : Scalar) (name : String) : Option Scalar :=
  if name = "%input_value" then some amount
  else if name = "%input_epoch" then some epoch
  else none

def scalarStart (amount epoch : Scalar) : ScalarState :=
  { memory := startMemory amount epoch,
    publicTape := [], privateTape := [], activeTape := [], groups := [], skips := [] }

def start (amount epoch : Scalar) : TypedState :=
  { scalar := scalarStart amount epoch,
    exponent := fun _ => none, point := fun _ => none, digest := fun _ => none }

def observe (s : TypedState) : Witness :=
  { native := fun name => (s.scalar.memory name).getD zero,
    exponent := fun name => (s.exponent name).getD ⟨0, by decide⟩,
    point := fun name => (s.point name).getD (0, 0),
    digest := fun name => (s.digest name).getD [] }

theorem rows_are_typed (p : MintProgram) (credit : CreditLayout p)
    (seed : SeedLayout p) :
    (p.rows.drop 87).take 4 = typedRows := by
  have first : (p.rows.drop 87).take 2 = previousRows.drop 8 := by
    calc
      (p.rows.drop 87).take 2 = ((p.rows.drop 79).take 10).drop 8 := by
        simp [List.drop_take, List.drop_drop]
      _ = previousRows.drop 8 := by rw [credit.2.1]
  rw [show 4 = 2 + 2 by decide, List.take_add]
  simp only [List.drop_drop, show 87 + 2 = 89 by decide]
  rw [first, seed.1]
  rfl

def runFour (ctx : EvalContext) (amount epoch : Scalar) : Option TypedState :=
  runTyped ctx (start amount epoch) typedRows

theorem validPoint_iff (ctx : EvalContext) (point : Nat × Nat) :
    validPoint ctx point = _root_.Bool.true ↔ ValidPoint ctx point := by
  cases h : ctx.jubjub.pointValid point with
  | error error => simp [validPoint, ValidPoint, h, Except.isOk, Except.toBool]
  | ok result =>
    cases result
    simp [validPoint, ValidPoint, h, Except.isOk, Except.toBool]

theorem validDigest_iff (digest : List Nat) :
    validDigest digest = _root_.Bool.true ↔ ValidDigest digest := by
  simp [validDigest, ValidDigest, List.all_eq_true]

def assembledMemory (amount epoch : Scalar) (digest : List Nat) (name : String) : Option Scalar :=
  if name = "%v13" then some (scalar (digest[31]?.getD 0))
  else if name = "%v12" then some (scalar (NativeRelationJson.littleEndianValue (digest.take 31)))
  else startMemory amount epoch name

def assembledScalar (amount epoch : Scalar) (digest : List Nat) : ScalarState :=
  { scalarStart amount epoch with memory := assembledMemory amount epoch digest }

def assembled (amount epoch : Scalar) (point : Nat × Nat) (digest : List Nat) : TypedState :=
  { scalar := assembledScalar amount epoch digest,
    exponent := fun name => if name = "%v9" then
      some ⟨amount.val % Jubjub.scalarOrder, Nat.mod_lt _ (by decide)⟩ else none,
    point := fun name => if name = "%v10" then some point else none,
    digest := fun name => if name = "%v11" then some digest else none }

theorem runFour_complete (ctx : EvalContext) (amount epoch : Scalar)
    (point : Nat × Nat) (digest : List Nat)
    (generator : ctx.jubjub.mulGenerator (amount.val % Jubjub.scalarOrder) = .ok point)
    (pointValid : ValidPoint ctx point)
    (epochHash : ctx.persistentHash32 (littleEndian epoch.val 32) = .ok digest)
    (digestValid : ValidDigest digest) :
    runFour ctx amount epoch = some (assembled amount epoch point digest) := by
  have pValid := (validPoint_iff ctx point).mpr pointValid
  have dValid := (validDigest_iff digest).mpr digestValid
  simp [runFour, runTyped, typedRows, previousRows, epochRows, stepTyped,
    start, scalarStart, startMemory, readOperand, readMany, preimage,
    putExponent, putPoint, putDigest, putNative, put, generator, epochHash,
    pValid, dValid, assembled, assembledScalar, Except.toOption]
  rfl

theorem assembled_holds (ctx : EvalContext) (hash : Hash) (amount epoch : Scalar)
    (point : Nat × Nat) (digest : List Nat)
    (generator : ctx.jubjub.mulGenerator (amount.val % Jubjub.scalarOrder) = .ok point)
    (pointValid : ValidPoint ctx point)
    (epochHash : ctx.persistentHash32 (littleEndian epoch.val 32) = .ok digest)
    (digestValid : ValidDigest digest) :
    ∀ row ∈ typedRows, Holds ctx hash (observe (assembled amount epoch point digest)) row := by
  intro row hr
  simp [typedRows, previousRows, epochRows] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · simp [Holds, Operand.read, observe, assembled, scalarStart, assembledScalar,
      assembledMemory, startMemory]
  · simpa [Holds, observe, assembled] using And.intro generator pointValid
  · refine ⟨littleEndian epoch.val 32, ?_, ?_, ?_⟩
    · simp [Operand.read, observe, assembled, assembledScalar, assembledMemory,
        startMemory, preimage]
    · simpa [observe, assembled] using epochHash
    · simpa [observe, assembled] using digestValid
  · obtain ⟨low, high, bytes⟩ := ConfidentialTokenMintSeedCompleteness.unpack digestValid
    simpa [Holds, observe, assembled, assembledScalar, assembledMemory,
      startMemory] using And.intro digestValid (And.intro low (And.intro high bytes))

theorem runFour_sound (ctx : EvalContext) (hash : Hash) (amount epoch : Scalar)
    (final : TypedState) (accepted : runFour ctx amount epoch = some final) :
    ∃ point digest,
      ctx.jubjub.mulGenerator (amount.val % Jubjub.scalarOrder) = .ok point ∧
      ValidPoint ctx point ∧
      ctx.persistentHash32 (littleEndian epoch.val 32) = .ok digest ∧
      ValidDigest digest ∧
      final = assembled amount epoch point digest ∧
      (∀ row ∈ typedRows, Holds ctx hash (observe final) row) := by
  cases generator : ctx.jubjub.mulGenerator (amount.val % Jubjub.scalarOrder) with
  | error error =>
    simp [runFour, runTyped, typedRows, previousRows, epochRows, stepTyped,
      start, scalarStart, startMemory, readOperand, putExponent,
      generator, Except.toOption] at accepted
  | ok point =>
    by_cases pointCheck : validPoint ctx point = _root_.Bool.true
    · cases epochHash : ctx.persistentHash32 (littleEndian epoch.val 32) with
      | error error =>
        simp [runFour, runTyped, typedRows, previousRows, epochRows, stepTyped,
          start, scalarStart, startMemory, readOperand, readMany, preimage,
          putExponent, putPoint, putDigest, generator, pointCheck, epochHash,
          Except.toOption] at accepted
      | ok digest =>
        by_cases digestCheck : validDigest digest = _root_.Bool.true
        · have goodPoint := (validPoint_iff ctx point).mp pointCheck
          have goodDigest := (validDigest_iff digest).mp digestCheck
          have result := runFour_complete ctx amount epoch point digest
            generator goodPoint epochHash goodDigest
          rw [result] at accepted
          cases Option.some.inj accepted
          exact ⟨point, digest, rfl, goodPoint, rfl, goodDigest, rfl,
            assembled_holds ctx hash amount epoch point digest generator goodPoint
              epochHash goodDigest⟩
        · have hAbsent : validDigest digest = _root_.Bool.false := by
            cases h : validDigest digest <;> simp_all
          simp [runFour, runTyped, typedRows, previousRows, epochRows, stepTyped,
            start, scalarStart, startMemory, readOperand, readMany, preimage,
            putExponent, putPoint, putDigest, generator, pointCheck, epochHash,
            hAbsent, Except.toOption] at accepted
    · have hAbsent : validPoint ctx point = _root_.Bool.false := by
        cases h : validPoint ctx point <;> simp_all
      simp [runFour, runTyped, typedRows, previousRows, epochRows, stepTyped,
        start, scalarStart, startMemory, readOperand, putExponent, putPoint,
        generator, hAbsent, Except.toOption] at accepted

def missingValue (epoch : Scalar) : TypedState :=
  { start zero epoch with scalar :=
    { scalarStart zero epoch with memory := fun name =>
      if name = "%input_epoch" then some epoch else none } }

def occupiedExponent (amount epoch : Scalar) : TypedState :=
  { start amount epoch with exponent := fun name =>
    if name = "%v9" then some ⟨0, by decide⟩ else none }

theorem missing_value_rejected (ctx : EvalContext) (epoch : Scalar) :
    runTyped ctx (missingValue epoch) typedRows = none := by
  simp [runTyped, typedRows, previousRows, epochRows, stepTyped,
    missingValue, scalarStart, readOperand]

theorem occupied_exponent_rejected (ctx : EvalContext) (amount epoch : Scalar) :
    runTyped ctx (occupiedExponent amount epoch) typedRows = none := by
  simp [runTyped, typedRows, previousRows, epochRows, stepTyped,
    occupiedExponent, start, scalarStart, startMemory, readOperand, putExponent]

theorem failed_generator_rejected (ctx : EvalContext) (amount epoch : Scalar) (reason : String)
    (failed : ctx.jubjub.mulGenerator (amount.val % Jubjub.scalarOrder) = .error reason) :
    runFour ctx amount epoch = none := by
  cases result : runFour ctx amount epoch with
  | none => rfl
  | some final =>
    obtain ⟨point, _, generator, _, _, _, _, _⟩ :=
      runFour_sound ctx (fun _ => zero) amount epoch final result
    rw [failed] at generator
    cases generator

theorem invalid_generator_point_rejected (ctx : EvalContext) (amount epoch : Scalar)
    (point : Nat × Nat)
    (generator : ctx.jubjub.mulGenerator (amount.val % Jubjub.scalarOrder) = .ok point)
    (invalid : ¬ValidPoint ctx point) : runFour ctx amount epoch = none := by
  cases result : runFour ctx amount epoch with
  | none => rfl
  | some final =>
    obtain ⟨found, _, same, valid, _, _, _, _⟩ :=
      runFour_sound ctx (fun _ => zero) amount epoch final result
    rw [generator] at same
    cases Except.ok.inj same
    exact False.elim (invalid valid)

theorem failed_epoch_hash_rejected (ctx : EvalContext) (amount epoch : Scalar) (reason : String)
    (failed : ctx.persistentHash32 (littleEndian epoch.val 32) = .error reason) :
    runFour ctx amount epoch = none := by
  cases result : runFour ctx amount epoch with
  | none => rfl
  | some final =>
    obtain ⟨_, _, _, _, hashed, _, _, _⟩ :=
      runFour_sound ctx (fun _ => zero) amount epoch final result
    rw [failed] at hashed
    cases hashed

theorem invalid_epoch_digest_rejected (ctx : EvalContext) (amount epoch : Scalar)
    (digest : List Nat)
    (hashed : ctx.persistentHash32 (littleEndian epoch.val 32) = .ok digest)
    (invalid : ¬ValidDigest digest) : runFour ctx amount epoch = none := by
  cases result : runFour ctx amount epoch with
  | none => rfl
  | some final =>
    obtain ⟨_, found, _, _, same, valid, _, _⟩ :=
      runFour_sound ctx (fun _ => zero) amount epoch final result
    rw [hashed] at same
    cases Except.ok.inj same
    exact False.elim (invalid valid)

def distinctDigest : List Nat := 1 :: List.replicate 30 0 ++ [2]

example : ValidDigest distinctDigest := by simp [ValidDigest, distinctDigest]

example : preimage [.bytes32]
    [(observe (assembled zero zero (0, 0) distinctDigest)).native "%v12",
     (observe (assembled zero zero (0, 0) distinctDigest)).native "%v13"] ≠
    some distinctDigest := by decide

example : ¬ValidDigest (List.replicate 31 0) := by simp [ValidDigest]
example : ¬ValidDigest (List.replicate 33 0) := by simp [ValidDigest]
example : ¬ValidDigest (256 :: List.replicate 31 0) := by simp [ValidDigest]
example : preimage [.bytes32] [scalar 256, zero] = none := by decide
example : preimage [.bytes32] [zero, scalar (2 ^ 248)] = none := by decide

end OpenZeppelinPort.ConfidentialTokenMintProcessorTyped
