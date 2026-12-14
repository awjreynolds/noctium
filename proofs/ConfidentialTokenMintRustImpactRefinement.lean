import proofs.ConfidentialTokenMintProcessorScalar

/-!
The model below follows the pinned `zkir/src/ir_vm.rs` Impact arm at lines
588-624. It models canonical Fr values as `Scalar`. The mint decoder has
already checked that every Impact input and guard reference is a field-typed
SSA wire. A memory lookup here represents a successful `IrValue::Native` to
`Fr` conversion. This is a refinement of the handwritten branch model, not a
claim about execution of the compiled Rust VM.
-/

namespace OpenZeppelinPort.ConfidentialTokenMintRustImpactRefinement

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorScalar

private theorem scalar_zero_ne_one : (zero : Scalar) ≠ one := by decide
private theorem scalar_one_ne_zero : (one : Scalar) ≠ zero := Ne.symm scalar_zero_ne_one

structure RustImpactState where
  memory : String → Option Scalar
  pis : List Scalar
  piSkips : List (Option Nat)
  transcript : List Scalar
  cursor : Nat

/-- Resolve a canonical field operand as the pinned Rust branch does. -/
def rustRead (memory : String → Option Scalar) : Operand → Option Scalar
  | .immediate value => some value
  | .reference name => memory name

def rustReadFields (memory : String → Option Scalar) : List Operand → Option (List Scalar)
  | [] => some []
  | x :: xs => do
    let x ← rustRead memory x
    let xs ← rustReadFields memory xs
    return x :: xs

/-- Check every active public field against the transcript in order. -/
def compareFields : List Scalar → List Scalar → Option (List Scalar)
  | [], tape => some tape
  | x :: xs, y :: ys => if x = y then compareFields xs ys else none
  | _ :: _, [] => none

theorem compareFields_sound {fields tape rest : List Scalar}
    (accepted : compareFields fields tape = some rest) :
    tape = fields ++ rest := by
  induction fields generalizing tape with
  | nil => simpa [compareFields] using accepted
  | cons field fields ih =>
    cases tape with
    | nil => simp [compareFields] at accepted
    | cons x xs =>
      by_cases same : field = x
      · simp [compareFields, same] at accepted
        subst x
        simpa using congrArg (List.cons field) (ih accepted)
      · simp [compareFields, same] at accepted

/-- The inactive arm never reads inputs or advances the active cursor. -/
def rustInactive (s : RustImpactState) (count : Nat) : RustImpactState :=
  { s with
    pis := s.pis ++ (List.replicate count zero)
    piSkips := s.piSkips ++ [some count] }

/-- The active arm resolves every input before checking each transcript field. -/
def rustActive (s : RustImpactState) (inputs : List Operand) : Option RustImpactState := do
  let fields ← rustReadFields s.memory inputs
  let _ ← compareFields fields (s.transcript.drop s.cursor)
  return { s with
    pis := s.pis ++ fields
    piSkips := s.piSkips ++ [none]
    cursor := s.cursor + fields.length }

/-- Rust's canonical boolean conversion rejects values other than zero and one. -/
def rustImpactStep (s : RustImpactState) (guard : Operand)
    (inputs : List Operand) : Option RustImpactState := do
  let value ← rustRead s.memory guard
  if value = zero then some (rustInactive s inputs.length)
  else if value = one then rustActive s inputs
  else none

/-- The row decoder sends variable guards to `guardedImpact`, and literal
guards to the ordinary scalar Impact constructor. -/
def decodedRow (guard : Operand) (inputs : List Operand) : Row :=
  match guard with
  | .immediate _ => .scalar (.impact guard inputs)
  | .reference name => .guardedImpact name inputs

/-- The prefix accounts for earlier public inputs outside this Impact branch.
The scalar tape is precisely the unconsumed active transcript. -/
structure Related (piPrefix : List Scalar) (r : RustImpactState)
    (l : ScalarState) : Prop where
  memory : r.memory = l.memory
  remaining : l.activeTape = r.transcript.drop r.cursor
  pis : r.pis = piPrefix ++ l.groups.flatten
  skips : r.piSkips = l.skips
  cursorBound : r.cursor ≤ r.transcript.length

theorem rustRead_eq (r : RustImpactState) (l : ScalarState)
    (same : r.memory = l.memory) (op : Operand) :
    rustRead r.memory op = readOperand l op := by
  cases op <;> simp [rustRead, readOperand, same]

theorem rustReadFields_eq (r : RustImpactState) (l : ScalarState)
    (same : r.memory = l.memory) (inputs : List Operand) :
    rustReadFields r.memory inputs = readMany l inputs := by
  induction inputs with
  | nil => rfl
  | cons input inputs ih =>
    simp [rustReadFields, readMany, rustRead_eq r l same input, ih]

theorem inactive_refines {piPrefix : List Scalar} {r : RustImpactState}
    {l : ScalarState} {inputs : List Operand} (related : Related piPrefix r l) :
    ∃ next, emitImpact l (List.replicate inputs.length zero) .false = some next ∧
      Related piPrefix (rustInactive r inputs.length) next := by
  let next : ScalarState := { l with
    groups := l.groups ++ [List.replicate inputs.length zero]
    skips := l.skips ++ [some inputs.length] }
  refine ⟨next, ?_, ?_⟩
  · simp [emitImpact, next]
  · refine ⟨related.memory, related.remaining, ?_, ?_, related.cursorBound⟩
    · simp [rustInactive, next, related.pis, List.flatten_append, List.append_assoc]
    · simp [rustInactive, next, related.skips]

theorem active_refines {piPrefix : List Scalar} {r nextR : RustImpactState}
    {l : ScalarState} {inputs : List Operand} (related : Related piPrefix r l)
    (accepted : rustActive r inputs = some nextR) :
    ∃ fields nextL, readMany l inputs = some fields ∧
      emitImpact l fields .true = some nextL ∧ Related piPrefix nextR nextL := by
  cases fieldsResult : rustReadFields r.memory inputs with
  | none => simp [rustActive, fieldsResult] at accepted
  | some fields =>
    cases compared : compareFields fields (r.transcript.drop r.cursor) with
    | none => simp [rustActive, fieldsResult, compared] at accepted
    | some rest =>
      simp [rustActive, fieldsResult, compared] at accepted
      cases accepted
      have hTape : r.transcript.drop r.cursor = fields ++ rest :=
        compareFields_sound compared
      have hLeanTape : l.activeTape = fields ++ rest := by
        rw [related.remaining, hTape]
      let nextL : ScalarState := { l with
        activeTape := rest
        groups := l.groups ++ [fields]
        skips := l.skips ++ [none] }
      refine ⟨fields, nextL, ?_, ?_, ?_⟩
      · rw [← rustReadFields_eq r l related.memory]
        exact fieldsResult
      · simp [emitImpact, hLeanTape, nextL]
      · refine ⟨related.memory, ?_, ?_, ?_, ?_⟩
        · change rest = r.transcript.drop (r.cursor + fields.length)
          calc
            rest = (r.transcript.drop r.cursor).drop fields.length := by
              rw [hTape]
              simp
            _ = r.transcript.drop (r.cursor + fields.length) := by
              simp [List.drop_drop]
        · change r.pis ++ fields = piPrefix ++ (l.groups ++ [fields]).flatten
          rw [related.pis, List.flatten_append]
          simp [List.append_assoc]
        · simp [nextL, related.skips]
        · have hLength : fields.length ≤ (r.transcript.drop r.cursor).length := by
            rw [hTape]
            simp
          have hDropLength : (r.transcript.drop r.cursor).length =
              r.transcript.length - r.cursor := List.length_drop
          have hBound := related.cursorBound
          change r.cursor + fields.length ≤ r.transcript.length
          omega

theorem step_decoded (l : ScalarState) (guard : Operand)
    (inputs : List Operand) :
    step l (decodedRow guard inputs) = (do
      let value ← readOperand l guard
      if value = one then
        let fields ← readMany l inputs
        emitImpact l fields .true
      else if value = zero then
        emitImpact l (List.replicate inputs.length zero) .false
      else none) := by
  cases guard <;> rfl

/-- Every accepted modeled Impact step, for either decoded row form and any
input length, has the same accepted scalar step and preserves the transcript
relation. Unresolved inputs are ignored when the guard is zero. -/
theorem rustImpactStep_refines {piPrefix : List Scalar} {r nextR : RustImpactState}
    {l : ScalarState} {guard : Operand} {inputs : List Operand}
    (related : Related piPrefix r l)
    (accepted : rustImpactStep r guard inputs = some nextR) :
    ∃ nextL, step l (decodedRow guard inputs) = some nextL ∧
      Related piPrefix nextR nextL := by
  cases valueResult : rustRead r.memory guard with
  | none => simp [rustImpactStep, valueResult] at accepted
  | some value =>
    by_cases isZero : value = zero
    · simp [rustImpactStep, valueResult, isZero] at accepted
      cases accepted
      obtain ⟨nextL, emitted, nextRelated⟩ :=
        inactive_refines (inputs := inputs) related
      refine ⟨nextL, ?_, nextRelated⟩
      rw [step_decoded, ← rustRead_eq r l related.memory]
      simp [valueResult, isZero, scalar_zero_ne_one, emitted]
    · by_cases isOne : value = one
      · simp [rustImpactStep, valueResult, isOne] at accepted
        obtain ⟨fields, nextL, fieldsRead, emitted, nextRelated⟩ :=
          active_refines related accepted
        refine ⟨nextL, ?_, nextRelated⟩
        rw [step_decoded, ← rustRead_eq r l related.memory]
        simp [valueResult, isOne, fieldsRead, emitted]
      · simp [rustImpactStep, valueResult, isZero, isOne] at accepted

/-- A mutant that omits the active comparison accepts a wrong transcript. -/
def mutantActive (s : RustImpactState) (inputs : List Operand) : Option RustImpactState := do
  let fields ← rustReadFields s.memory inputs
  return { s with
    pis := s.pis ++ fields
    piSkips := s.piSkips ++ [none]
    cursor := s.cursor + fields.length }

private def mismatchRust : RustImpactState :=
  { memory := fun _ => none, pis := [], piSkips := [],
    transcript := [zero], cursor := 0 }

private def mismatchLean : ScalarState :=
  { memory := fun _ => none, publicTape := [], privateTape := [],
    activeTape := [zero], groups := [], skips := [] }

theorem mutant_accepts_mismatch :
    (mutantActive mismatchRust [.immediate one]).isSome = .true ∧
    rustActive mismatchRust [.immediate one] = none ∧
    step mismatchLean (decodedRow (.immediate one) [.immediate one]) = none := by
  simp [mutantActive, rustActive, mismatchRust, mismatchLean,
    rustReadFields, rustRead, compareFields, decodedRow, step, readOperand,
    readMany, emitImpact, scalar_zero_ne_one, scalar_one_ne_zero]

/-- A zero literal skips an unresolved operand in both branch models. -/
theorem literal_zero_skips_unresolved :
    readMany mismatchLean [.reference "%missing"] = none ∧
    (step mismatchLean
      (decodedRow (.immediate zero) [.reference "%missing"])).isSome = .true ∧
    (rustImpactStep mismatchRust (.immediate zero)
      [.reference "%missing"]).isSome = .true := by
  simp [mismatchLean, mismatchRust, decodedRow, readMany, readOperand,
    step, emitImpact, rustImpactStep, rustRead, rustInactive,
    scalar_zero_ne_one]

end OpenZeppelinPort.ConfidentialTokenMintRustImpactRefinement
