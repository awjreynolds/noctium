import Noctium.Backend.Impact
import proofs.ConfidentialTokenMintNativeMeaning
import proofs.ConfidentialTokenMintNativeSupply

/-! An executable scalar slice of the pinned ZKIR preprocessor. Inputs and
computed wires occupy a finite, write-once memory. Missing operands, exhausted
input streams, invalid booleans, out-of-range operands, and duplicate outputs
reject. The cryptographic rows are outside this slice and reject explicitly. -/

namespace OpenZeppelinPort.ConfidentialTokenMintProcessorScalar

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintNativeSupply ConfidentialTokenMintRelation

structure ScalarState where
  memory : String → Option Scalar
  publicTape : List Scalar
  privateTape : List Scalar
  activeTape : List Scalar
  groups : List (List Scalar)
  skips : List (Option Nat)

def readOperand (s : ScalarState) : Operand → Option Scalar
  | .immediate value => some value
  | .reference name => s.memory name

def readMany (s : ScalarState) : List Operand → Option (List Scalar)
  | [] => some []
  | x :: xs => do
    let value ← readOperand s x
    let rest ← readMany s xs
    return value :: rest

def put (s : ScalarState) (name : String) (value : Scalar) : Option ScalarState := do
  if (s.memory name).isSome then none
  else some { s with memory := fun found => if found = name then some value else s.memory found }

theorem put_preserves_existing {s next : ScalarState} {name : String} {value : Scalar}
    (accepted : put s name value = some next) :
    s.memory name = none ∧ next.memory name = some value ∧
      ∀ other, other ≠ name → next.memory other = s.memory other := by
  cases h : s.memory name with
  | some _ => simp [put, h] at accepted
  | none =>
    simp [put, h] at accepted
    cases accepted
    refine ⟨rfl, by simp, ?_⟩
    intro other different
    simp [different]

def popInput (s : ScalarState) (visibility : Visibility) (name : String) : Option ScalarState := do
  match visibility with
  | .public =>
    let value :: rest := s.publicTape | none
    let next ← put s name value
    return { next with publicTape := rest }
  | .private =>
    let value :: rest := s.privateTape | none
    let next ← put s name value
    return { next with privateTape := rest }

def emitImpact (s : ScalarState) (values : List Scalar) (active : _root_.Bool) : Option ScalarState := do
  if active then
    if s.activeTape.take values.length != values then none
    else if s.activeTape.length < values.length then none
    else some { s with
      activeTape := s.activeTape.drop values.length
      groups := s.groups ++ [values]
      skips := s.skips ++ [none] }
  else some { s with
    groups := s.groups ++ [List.replicate values.length zero]
    skips := s.skips ++ [some values.length] }

def step (s : ScalarState) : Row → Option ScalarState
  | .scalar instruction => match instruction with
    | .input visibility name => popInput s visibility name
    | .boolean operand => do
      let value ← readOperand s operand
      if value = zero || value = one then some s else none
    | .bits operand width => do
      let value ← readOperand s operand
      if value.val < 2 ^ width then some s else none
    | .lessThan a b width name => do
      let left ← readOperand s a
      let right ← readOperand s b
      if left.val < 2 ^ width && right.val < 2 ^ width then
        put s name (bit (decide (left.val < right.val)))
      else none
    | .add a b name => do
      let left ← readOperand s a
      let right ← readOperand s b
      put s name (scalar (left.val + right.val))
    | .mul a b name => do
      let left ← readOperand s a
      let right ← readOperand s b
      put s name (scalar (left.val * right.val))
    | .equal a b => do
      let left ← readOperand s a
      let right ← readOperand s b
      if left = right then some s else none
    | .testEq a b name => do
      let left ← readOperand s a
      let right ← readOperand s b
      put s name (bit (decide (left = right)))
    | .assert condition => do
      let value ← readOperand s condition
      if value = one then some s else none
    | .select condition a b name => do
      let guard ← readOperand s condition
      let left ← readOperand s a
      let right ← readOperand s b
      if guard = one then put s name left
      else if guard = zero then put s name right
      else none
    | .impact guard inputs => do
      let value ← readOperand s guard
      if value = one then
        let fields ← readMany s inputs
        emitImpact s fields .true
      else if value = zero then
        emitImpact s (List.replicate inputs.length zero) .false
      else none
    | .output [] => some s
    | _ => none
  | .guardedImpact guard inputs => do
    let value ← s.memory guard
    if value = one then
      let fields ← readMany s inputs
      emitImpact s fields .true
    else if value = zero then
      emitImpact s (List.replicate inputs.length zero) .false
    else none
  | _ => none

def runRows (s : ScalarState) : List Row → Option ScalarState
  | [] => some s
  | row :: rows => do
    let next ← step s row
    runRows next rows

def finish (s : ScalarState) : Option ScalarState :=
  if s.publicTape.isEmpty && s.privateTape.isEmpty && s.activeTape.isEmpty then some s else none

def start (old amount : Scalar) (activeTape : List Scalar) : ScalarState :=
  { memory := fun name =>
      if name = "%input_oldSupply" then some old
      else if name = "%input_value" then some amount
      else none,
    publicTape := [], privateTape := [], activeTape := activeTape, groups := [], skips := [] }

def suffixRows : List Row := (supplyProgram.instructions.drop 3).map Row.scalar

def suffixTape (old amount : Scalar) : List Scalar :=
  [scalar 48, scalar 80, one, one, scalar 6,
    scalar 12, one, scalar 16, old,
    scalar 16, one, one, one, scalar 6,
    scalar 17, one, one, scalar 16, scalar (old.val + amount.val),
    scalar 145]

def runSuffix (old amount : Scalar) (tape : List Scalar) : Option ScalarState := do
  let endState ← runRows (start old amount tape) suffixRows
  finish endState

theorem suffix_rows_of_layout {p : MintProgram} (layout :
    ConfidentialTokenMintNativeMeaning.Layout p) : p.rows.drop 305 = suffixRows := by
  exact layout.2.2.2.2.2

theorem accepted_exactly_when_supply_fits (old amount : Scalar)
    (oldBound : old.val < 2 ^ 128) (amountBound : amount.val < 2 ^ 128) :
    (runSuffix old amount (suffixTape old amount)).isSome = Bool.true ↔
      old.val + amount.val < 2 ^ 128 := by
  have sumBound : old.val + amount.val < Field.modulus := by
    have h : 2 * (2 ^ 128 - 1) < Field.modulus := by decide
    omega
  have sumValue : (scalar (old.val + amount.val)).val = old.val + amount.val :=
    scalar_no_wrap _ sumBound
  have wide : old.val + amount.val < 2 ^ 129 := by omega
  have strictWide : old.val + amount.val < 2 ^ 129 - 1 := by omega
  have maxWide : (scalar (2 ^ 129 - 1)).val = 2 ^ 129 - 1 := by decide
  simp [runSuffix, suffixRows, supplyProgram, runRows, step, emitImpact,
    readOperand, readMany, put, start, suffixTape, finish,
    sumValue, wide, strictWide, maxWide, bit]
  by_cases fits : old.val + amount.val < 2 ^ 128
  · simp [fits]
  · simp [fits]

theorem overflow_rejected (old amount : Scalar)
    (oldBound : old.val < 2 ^ 128) (amountBound : amount.val < 2 ^ 128)
    (overflow : 2 ^ 128 ≤ old.val + amount.val) :
    runSuffix old amount (suffixTape old amount) = none := by
  cases result : runSuffix old amount (suffixTape old amount) with
  | none => rfl
  | some final =>
    have fits := (accepted_exactly_when_supply_fits old amount oldBound amountBound).mp
      (by simp [result])
    omega

theorem missing_tape_rejected (old amount : Scalar) :
    runSuffix old amount [] = none := by
  simp [runSuffix, suffixRows, supplyProgram, runRows, step, emitImpact,
    readOperand, readMany, start]

theorem equal_operands_lessThan_false (s : ScalarState) (value : Scalar)
    (wide : value.val < 2 ^ 128) :
    step s (.scalar (.lessThan (.immediate value) (.immediate value) 128 "%equal")) =
      put s "%equal" zero := by
  simp [step, readOperand, wide, bit]

/-- The pinned preprocessor does not resolve operands for a guarded-off Impact.
It pads the public group and records the skip width without consuming tape. -/
example :
    (step (start (scalar 5) zero [])
      (.guardedImpact "%input_value" [.reference "%not_defined"])).map
        (fun next => (next.groups, next.skips, next.activeTape)) =
      some ([[zero]], [some 1], []) := by
  decide

theorem accepted_supply_groups (old amount : Scalar)
    (fits : old.val + amount.val < 2 ^ 128) :
    (runSuffix old amount (suffixTape old amount)).map (·.groups) =
      some (NativeState.groups (supplyOps old (scalar (old.val + amount.val)))) := by
  have sumBound : old.val + amount.val < Field.modulus := by
    have h : 2 * (2 ^ 128 - 1) < Field.modulus := by decide
    omega
  have sumValue : (scalar (old.val + amount.val)).val = old.val + amount.val :=
    scalar_no_wrap _ sumBound
  have wide : old.val + amount.val < 2 ^ 129 := by omega
  have strictWide : old.val + amount.val < 2 ^ 129 - 1 := by omega
  have maxWide : (scalar (2 ^ 129 - 1)).val = 2 ^ 129 - 1 := by decide
  simp [runSuffix, suffixRows, supplyProgram, runRows, step, emitImpact,
    readOperand, readMany, put, start, suffixTape, finish,
    sumValue, wide, strictWide, maxWide, bit, fits,
    NativeState.groups, NativeState.Op.fields, NativeState.Cell.fields,
    NativeState.Alignment.scalar, NativeState.sized, NativeState.slotKey, supplyOps]
  exact show one = scalar 1 by decide

def startSupply (old amount : Scalar) (activeTape : List Scalar) : ScalarState :=
  { memory := fun name => if name = "%input_value" then some amount else none,
    publicTape := [old], privateTape := [], activeTape := activeTape,
    groups := [], skips := [] }

def runSupply (old amount : Scalar) (tape : List Scalar) : Option ScalarState := do
  let endState ← runRows (startSupply old amount tape)
    (supplyProgram.instructions.map Row.scalar)
  finish endState

/-- These controls exercise the actual decoded projection's three prefix rows
as well as the executable twelve-row suffix. -/
example : (runSupply (scalar 7) (scalar 8)
    (suffixTape (scalar 7) (scalar 8))).isSome = Bool.true := by decide

example : (runSupply (scalar (2 ^ 128)) (scalar 1)
    (suffixTape (scalar (2 ^ 128)) (scalar 1))).isNone = Bool.true := by decide

example : (runSupply (scalar 1) (scalar (2 ^ 128))
    (suffixTape (scalar 1) (scalar (2 ^ 128)))).isNone = Bool.true := by decide

example : (runSupply (scalar (2 ^ 128 - 1)) (scalar 1)
    (suffixTape (scalar (2 ^ 128 - 1)) (scalar 1))).isNone = Bool.true := by decide

example : (runSupply (scalar 7) (scalar 8)
    (scalar 49 :: (suffixTape (scalar 7) (scalar 8)).drop 1)).isNone = Bool.true := by decide

example : (runSupply (scalar 7) (scalar 8)
    (suffixTape (scalar 7) (scalar 8) ++ [zero])).isNone = Bool.true := by decide

end OpenZeppelinPort.ConfidentialTokenMintProcessorScalar
