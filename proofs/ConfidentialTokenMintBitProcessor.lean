import proofs.ConfidentialTokenMintRustBits
import proofs.ConfidentialTokenMintProcessorWhole

/-! Replace the two numeric bounds checks in the typed processor by the
pinned VM's byte-mask expansion, high-bit scan and field reconstruction.
The other instructions, typed operands and write-once SSA discipline stay
fixed. This is a refinement of these two modeled instruction branches. -/

namespace OpenZeppelinPort.ConfidentialTokenMintBitProcessor

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorTyped
open ConfidentialTokenMintProcessorWhole ConfidentialTokenMintProcessorScalar
open ConfidentialTokenMintRustBits

def supported : Row → _root_.Bool
  | .scalar (.bits _ width) | .scalar (.lessThan _ _ width _) =>
    decide (0 < width ∧ width ≤ ScalarPolicy.maxBits)
  | _ => _root_.Bool.true

def byteStep (ctx : EvalContext) (s : TypedState) : Row → Option TypedState
  | .scalar (.bits operand width) => do
    let value ← readOperand s.scalar operand
    let _ ← resolveBits value width
    return s
  | .scalar (.lessThan a b width name) => do
    let left ← readOperand s.scalar a
    let x ← (resolveBits left width).map fromBits
    let right ← readOperand s.scalar b
    let y ← (resolveBits right width).map fromBits
    putNative s name (bit (decide (x.val < y.val)))
  | row => stepTyped ctx s row

private theorem width_bound {width : Nat}
    (allowed : decide (0 < width ∧ width ≤ ScalarPolicy.maxBits) = _root_.Bool.true) :
    width < 255 := by
  have bound := (of_decide_eq_true allowed).2
  unfold ScalarPolicy.maxBits at bound
  omega

theorem byteStep_eq (ctx : EvalContext) (s : TypedState) (row : Row)
    (allowed : supported row = _root_.Bool.true) : byteStep ctx s row = stepTyped ctx s row := by
  cases row with
  | scalar ins =>
    cases ins with
    | bits operand width =>
      have bound := width_bound (width := width) allowed
      cases found : readOperand s.scalar operand with
      | none => simp [byteStep, stepTyped, step, found]
      | some value =>
        by_cases fits : value.val < 2 ^ width <;>
          simp [byteStep, stepTyped, step, found, resolve_exact value width bound, fits]
    | lessThan a b width name =>
      have bound := width_bound (width := width) allowed
      cases left : readOperand s.scalar a with
      | none => simp [byteStep, stepTyped, step, left]
      | some x =>
        cases right : readOperand s.scalar b with
        | none =>
          simp [byteStep, stepTyped, step, left, right]
        | some y =>
          by_cases fitsX : x.val < 2 ^ width <;> by_cases fitsY : y.val < 2 ^ width <;>
            simp [byteStep, stepTyped, step, left, right, rebuild_exact x width bound,
              rebuild_exact y width bound, fitsX, fitsY, putNative]
    | _ => rfl
  | _ => rfl

def byteRun (ctx : EvalContext) (s : TypedState) : List Row → Option TypedState
  | [] => some s
  | row :: rest => do
    let next ← byteStep ctx s row
    byteRun ctx next rest

theorem byteRun_eq (ctx : EvalContext) (initial : TypedState) (rows : List Row)
    (allowed : rows.all supported = _root_.Bool.true) :
    byteRun ctx initial rows = runTyped ctx initial rows := by
  induction rows generalizing initial with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp allowed
    rw [byteRun, runTyped, byteStep_eq ctx initial row first]
    cases stepTyped ctx initial row with
    | none => rfl
    | some next => exact ih next rest

def byteFinished (ctx : EvalContext) (initial : TypedState) (rows : List Row) :=
  (byteRun ctx initial rows).bind finishTyped

theorem finished_eq (ctx : EvalContext) (initial : TypedState) (rows : List Row)
    (allowed : rows.all supported = _root_.Bool.true) :
    byteFinished ctx initial rows = runFinished ctx initial rows := by
  rw [byteFinished, byteRun_eq ctx initial rows allowed]
  rfl

/-- Exercise the first rejected value and last accepted value at every
decoder width, plus both sides of strict comparison. -/
def controls (ctx : EvalContext) (s : TypedState) : IO Unit := do
  let name := "%bit_control"
  unless (s.scalar.memory name).isNone do throw (IO.userError "occupied control destination")
  for width in [1:ScalarPolicy.maxBits + 1] do
    let limit := scalar (2 ^ width)
    let high := scalar (2 ^ width - 1)
    let test (a b : Scalar) := do
      let out ← byteStep ctx s (.scalar (.lessThan (.immediate a) (.immediate b) width name))
      out.scalar.memory name
    unless (resolveBits high width).map fromBits == some high &&
        (resolveBits limit width).isNone &&
        test zero high == some one && test high zero == some zero &&
        test high high == some zero && (test limit zero).isNone &&
        (test zero limit).isNone do
      throw (IO.userError s!"bit boundary failed at width {width}")
  unless (resolveBits zero 255).isNone &&
      (resolveBits (scalar (2 ^ 254)) 248).isNone &&
      !(supported (.scalar (.bits (.immediate zero) 249))) &&
      !(supported (.scalar (.lessThan (.immediate zero) (.immediate one) 0 name))) do
    throw (IO.userError "unsupported bit width or high field bit accepted")
  IO.println "mint bit controls: all 248 decoder widths checked"

end OpenZeppelinPort.ConfidentialTokenMintBitProcessor
