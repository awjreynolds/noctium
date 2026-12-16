import proofs.ConfidentialTokenMintProcessorScalar
import proofs.ConfidentialTokenMintProcessorTranscript
import proofs.ConfidentialTokenMintProcessorTyped

/-!
The model is scoped to `midnight-zkir` revision
`7a51b3385bbf4bce3604df87a7c70867c9ab43c0`,
`zkir/src/ir_vm.rs`: the Impact arm at lines 588-624 and terminal active-input
exhaustion at lines 857-865. It models canonical Fr values as `Scalar`. The
mint decoder has already checked that every Impact input and guard reference
is a field-typed SSA wire. A memory lookup represents a successful
`IrValue::Native` to `Fr` conversion. This refines the Impact/transcript slice,
not arithmetic, hashes, curves, or whole compiled Rust execution.
-/

namespace OpenZeppelinPort.ConfidentialTokenMintRustImpactRefinement

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorScalar

private theorem scalar_zero_ne_one : (zero : Scalar) ≠ one := by decide
private theorem scalar_one_ne_zero : (one : Scalar) ≠ zero := Ne.symm scalar_zero_ne_one
private theorem scalar_two_ne_zero : (scalar 2 : Scalar) ≠ zero := by decide
private theorem scalar_two_ne_one : (scalar 2 : Scalar) ≠ one := by decide
private theorem scalar_seven_ne_nine : (scalar 7 : Scalar) ≠ scalar 9 := by decide
private theorem scalar_nine_ne_seven : (scalar 9 : Scalar) ≠ scalar 7 := by decide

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

/-- Execute only decoded Impact rows. Other decoded rows belong to the
arithmetic, hash or curve models and leave this transcript slice unchanged. -/
def rustImpactRow (s : RustImpactState) : Row → Option RustImpactState
  | .scalar (.impact guard inputs) => rustImpactStep s guard inputs
  | .guardedImpact guard inputs => rustImpactStep s (.reference guard) inputs
  | _ => some s

/-- The matching scalar run keeps the same decoded row order and ignores the
non-Impact rows handled by the other processor models. -/
def scalarImpactRow (s : ScalarState) : Row → Option ScalarState
  | .scalar (.impact guard inputs) => step s (.scalar (.impact guard inputs))
  | .guardedImpact guard inputs => step s (.guardedImpact guard inputs)
  | _ => some s

def rustImpactRows (s : RustImpactState) : List Row → Option RustImpactState
  | [] => some s
  | row :: rows => do
    let next ← rustImpactRow s row
    rustImpactRows next rows

def scalarImpactRows (s : ScalarState) : List Row → Option ScalarState
  | [] => some s
  | row :: rows => do
    let next ← scalarImpactRow s row
    scalarImpactRows next rows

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

theorem rustImpactRow_refines {piPrefix : List Scalar} {r nextR : RustImpactState}
    {l : ScalarState} {row : Row} (related : Related piPrefix r l)
    (accepted : rustImpactRow r row = some nextR) :
    ∃ nextL, scalarImpactRow l row = some nextL ∧
      Related piPrefix nextR nextL := by
  cases row with
  | scalar instruction =>
    cases instruction with
    | impact guard inputs =>
      have refined := rustImpactStep_refines (guard := guard) (inputs := inputs)
        related accepted
      rcases refined with ⟨nextL, scalarAccepted, nextRelated⟩
      refine ⟨nextL, ?_, nextRelated⟩
      cases guard <;> simpa [scalarImpactRow, decodedRow, step, readOperand] using scalarAccepted
    | _ =>
      simp [rustImpactRow, scalarImpactRow] at accepted
      cases accepted
      exact ⟨l, rfl, related⟩
  | guardedImpact guard inputs =>
    have refined := rustImpactStep_refines (guard := .reference guard) (inputs := inputs)
      related accepted
    rcases refined with ⟨nextL, scalarAccepted, nextRelated⟩
    exact ⟨nextL, by simpa [scalarImpactRow, decodedRow] using scalarAccepted, nextRelated⟩
  | _ =>
    simp [rustImpactRow, scalarImpactRow] at accepted
    cases accepted
    exact ⟨l, rfl, related⟩

theorem rustImpactRows_refines {piPrefix : List Scalar} {r nextR : RustImpactState}
    {l : ScalarState} {rows : List Row} (related : Related piPrefix r l)
    (accepted : rustImpactRows r rows = some nextR) :
    ∃ nextL, scalarImpactRows l rows = some nextL ∧
      Related piPrefix nextR nextL := by
  induction rows generalizing r nextR l with
  | nil =>
    simp [rustImpactRows] at accepted
    cases accepted
    exact ⟨l, rfl, related⟩
  | cons row rows ih =>
    unfold rustImpactRows at accepted
    cases rowResult : rustImpactRow r row with
    | none => simp [rowResult] at accepted
    | some middleR =>
      simp [rowResult] at accepted
      obtain ⟨middleL, rowAccepted, middleRelated⟩ :=
        rustImpactRow_refines related rowResult
      obtain ⟨nextL, tailAccepted, finalRelated⟩ := ih middleRelated accepted
      refine ⟨nextL, ?_, finalRelated⟩
      simp [scalarImpactRows, rowAccepted, tailAccepted]

theorem rustRead_assignment (r : RustImpactState) {a : Assignment}
    (memory : r.memory = fun name => some (a name)) (op : Operand) :
    rustRead r.memory op = some (op.read a) := by
  cases op <;> simp [rustRead, memory, Operand.read]

theorem rustReadFields_assignment (r : RustImpactState) {a : Assignment}
    (memory : r.memory = fun name => some (a name)) (inputs : List Operand) :
    rustReadFields r.memory inputs = some (inputs.map (·.read a)) := by
  induction inputs with
  | nil => rfl
  | cons input inputs ih =>
    simp [rustReadFields, rustRead_assignment r memory input, ih]

private theorem rustImpactStep_appends_transcript
    {r next : RustImpactState} {a : Assignment}
    {guard : Operand} {inputs : List Operand}
    (memory : r.memory = fun name => some (a name))
    (accepted : rustImpactStep r guard inputs = some next) :
    ∃ item,
      ConfidentialTokenMintProcessorTranscript.impactStep a
          (.scalar (.impact guard inputs)) = some item ∧
        next.pis = r.pis ++ item.toList.flatMap
          ConfidentialTokenMintProcessorTranscript.Step.padded ∧
        next.piSkips = r.piSkips ++ item.toList.map
          ConfidentialTokenMintProcessorTranscript.Step.skip := by
  have guardRead := rustRead_assignment r memory guard
  have fieldsRead := rustReadFields_assignment r memory inputs
  simp [rustImpactStep, guardRead] at accepted
  by_cases isZero : guard.read a = zero
  · simp [isZero, rustInactive] at accepted
    cases accepted
    refine ⟨some ⟨List.replicate inputs.length zero, [], some inputs.length⟩, ?_, ?_, ?_⟩
    · simp [ConfidentialTokenMintProcessorTranscript.impactStep, isZero,
        scalar_zero_ne_one]
    · simp [rustInactive]
    · simp [rustInactive]
  · by_cases isOne : guard.read a = one
    · have activeAccepted : rustActive r inputs = some next := by
        simpa [isZero, isOne, scalar_one_ne_zero] using accepted
      unfold rustActive at activeAccepted
      rw [fieldsRead] at activeAccepted
      cases compared : compareFields (inputs.map (·.read a)) (r.transcript.drop r.cursor) with
      | none => simp [compared] at activeAccepted
      | some rest =>
        simp [compared] at activeAccepted
        cases activeAccepted
        refine ⟨some ⟨inputs.map (·.read a), inputs.map (·.read a), none⟩,
          ?_, ?_, ?_⟩
        · simp [ConfidentialTokenMintProcessorTranscript.impactStep, isOne]
        · simp [rustActive, fieldsRead, compared]
        · simp [rustActive, fieldsRead, compared]
    · simp [isZero, isOne] at accepted

private theorem rustImpactRow_appends_transcript
    {r next : RustImpactState} {a : Assignment} {row : Row}
    (memory : r.memory = fun name => some (a name))
    (accepted : rustImpactRow r row = some next) :
    ∃ item,
      ConfidentialTokenMintProcessorTranscript.impactStep a row = some item ∧
        next.pis = r.pis ++ item.toList.flatMap
          ConfidentialTokenMintProcessorTranscript.Step.padded ∧
        next.piSkips = r.piSkips ++ item.toList.map
          ConfidentialTokenMintProcessorTranscript.Step.skip := by
  cases row with
  | scalar instruction =>
    cases instruction with
    | impact guard inputs =>
      exact rustImpactStep_appends_transcript memory accepted
    | _ =>
      simp [rustImpactRow] at accepted
      cases accepted
      exact ⟨none, rfl, by simp, by simp⟩
  | guardedImpact guard inputs =>
    obtain ⟨item, itemAccepted, pis, skips⟩ :=
      rustImpactStep_appends_transcript (guard := .reference guard)
        (inputs := inputs) memory accepted
    have impactEq :
        ConfidentialTokenMintProcessorTranscript.impactStep a
            (.guardedImpact guard inputs) =
          ConfidentialTokenMintProcessorTranscript.impactStep a
            (.scalar (.impact (.reference guard) inputs)) := by
      rfl
    exact ⟨item, impactEq.trans itemAccepted, pis, skips⟩
  | _ =>
    simp [rustImpactRow] at accepted
    cases accepted
    exact ⟨none, rfl, by simp, by simp⟩

theorem rustImpactStep_cursor {r next : RustImpactState} {a : Assignment}
    {guard : Operand} {inputs : List Operand}
    (memory : r.memory = fun name => some (a name))
    (accepted : rustImpactStep r guard inputs = some next) :
    next.cursor = r.cursor +
      (if guard.read a = one then inputs.length else 0) := by
  have guardValue := rustRead_assignment r memory guard
  have fieldsRead := rustReadFields_assignment r memory inputs
  simp [rustImpactStep, guardValue] at accepted
  by_cases isZero : guard.read a = zero
  · simp [isZero, rustInactive] at accepted
    cases accepted
    simp [isZero, scalar_zero_ne_one]
  · by_cases isOne : guard.read a = one
    · have activeAccepted : rustActive r inputs = some next := by
        simpa [isZero, isOne, scalar_one_ne_zero] using accepted
      unfold rustActive at activeAccepted
      rw [fieldsRead] at activeAccepted
      cases compared : compareFields (inputs.map (·.read a)) (r.transcript.drop r.cursor) with
      | none => simp [compared] at activeAccepted
      | some rest =>
        simp [compared] at activeAccepted
        cases activeAccepted
        simp [isOne]
    · simp [isZero, isOne] at accepted

theorem rustImpactStep_preserves_frame {r next : RustImpactState}
    {guard : Operand} {inputs : List Operand}
    (accepted : rustImpactStep r guard inputs = some next) :
    next.memory = r.memory ∧ next.transcript = r.transcript := by
  cases valueRead : rustRead r.memory guard with
  | none => simp [rustImpactStep, valueRead] at accepted
  | some value =>
    by_cases isZero : value = zero
    · simp [rustImpactStep, valueRead, isZero, rustInactive] at accepted
      cases accepted
      exact ⟨rfl, rfl⟩
    · by_cases isOne : value = one
      · have activeAccepted : rustActive r inputs = some next := by
          simpa [rustImpactStep, valueRead, isZero, isOne, scalar_one_ne_zero] using accepted
        unfold rustActive at activeAccepted
        cases fieldsRead : rustReadFields r.memory inputs with
        | none => simp [fieldsRead] at activeAccepted
        | some fields =>
          cases compared : compareFields fields (r.transcript.drop r.cursor) with
          | none => simp [fieldsRead, compared] at activeAccepted
          | some rest =>
            simp [fieldsRead, compared] at activeAccepted
            cases activeAccepted
            exact ⟨rfl, rfl⟩
      · simp [rustImpactStep, valueRead, isZero, isOne] at accepted

theorem rustImpactRow_preserves_frame {r next : RustImpactState} {row : Row}
    (accepted : rustImpactRow r row = some next) :
    next.memory = r.memory ∧ next.transcript = r.transcript := by
  cases row with
  | scalar instruction =>
    cases instruction with
    | impact guard inputs => exact rustImpactStep_preserves_frame accepted
    | _ =>
      simp [rustImpactRow] at accepted
      cases accepted
      exact ⟨rfl, rfl⟩
  | guardedImpact guard inputs =>
    exact rustImpactStep_preserves_frame accepted
  | _ =>
    simp [rustImpactRow] at accepted
    cases accepted
    exact ⟨rfl, rfl⟩

theorem rustImpactRows_scan_outputs {r next : RustImpactState} {a : Assignment}
    {rows : List Row} {result : ConfidentialTokenMintProcessorTranscript.Result}
    (memory : r.memory = fun name => some (a name))
    (runAccepted : rustImpactRows r rows = some next)
    (scanAccepted : ConfidentialTokenMintProcessorTranscript.scan a rows = some result) :
    next.pis = r.pis ++ result.groups.flatten ∧
      next.piSkips = r.piSkips ++ result.skips := by
  induction rows generalizing r next result with
  | nil =>
    simp [rustImpactRows] at runAccepted
    cases runAccepted
    simp [ConfidentialTokenMintProcessorTranscript.scan,
      ConfidentialTokenMintProcessorTranscript.Result.empty] at scanAccepted
    cases scanAccepted
    simp
  | cons row rows ih =>
    unfold rustImpactRows at runAccepted
    cases rowRun : rustImpactRow r row with
    | none => simp [rowRun] at runAccepted
    | some middle =>
      simp [rowRun] at runAccepted
      have rowFrame := rustImpactRow_preserves_frame rowRun
      have middleMemory : middle.memory = fun name => some (a name) := by
        rw [rowFrame.1, memory]
      obtain ⟨rowItem, rowScan, rowPis, rowSkips⟩ :=
        rustImpactRow_appends_transcript memory rowRun
      unfold ConfidentialTokenMintProcessorTranscript.scan at scanAccepted
      cases itemScan : ConfidentialTokenMintProcessorTranscript.impactStep a row with
      | none => simp [itemScan] at scanAccepted
      | some item =>
        cases tailScan : ConfidentialTokenMintProcessorTranscript.scan a rows with
        | none => simp [itemScan, tailScan] at scanAccepted
        | some tail =>
          have itemEq : rowItem = item :=
            Option.some.inj (rowScan.symm.trans itemScan)
          subst item
          obtain ⟨tailPis, tailSkips⟩ := ih middleMemory runAccepted tailScan
          cases rowItem with
          | none =>
            simp [itemScan, tailScan] at scanAccepted
            cases scanAccepted
            simp [tailPis, tailSkips, rowPis, rowSkips]
          | some step =>
            simp [itemScan, tailScan] at scanAccepted
            cases scanAccepted
            simp [ConfidentialTokenMintProcessorTranscript.Result.cons,
              tailPis, tailSkips, rowPis, rowSkips, List.append_assoc]

theorem rustImpactRow_cursor {r next : RustImpactState} {a : Assignment}
    {row : Row} (memory : r.memory = fun name => some (a name))
    (accepted : rustImpactRow r row = some next) :
    next.cursor = r.cursor +
      (ConfidentialTokenMintProcessorTranscript.activeFields a row).length := by
  cases row with
  | scalar instruction =>
    cases instruction with
    | impact guard inputs =>
      have cursor := rustImpactStep_cursor memory accepted
      by_cases active : guard.read a = one
      · simpa [rustImpactRow, ConfidentialTokenMintProcessorTranscript.activeFields,
          active, List.length_map] using cursor
      · simpa [rustImpactRow, ConfidentialTokenMintProcessorTranscript.activeFields,
          active, List.length_map] using cursor
    | _ =>
      simp [rustImpactRow, ConfidentialTokenMintProcessorTranscript.activeFields] at accepted ⊢
      cases accepted
      rfl
  | guardedImpact guard inputs =>
    have cursor := rustImpactStep_cursor (guard := .reference guard)
      (inputs := inputs) memory accepted
    by_cases active : a guard = one
    · simpa [rustImpactRow, ConfidentialTokenMintProcessorTranscript.activeFields,
        active, Operand.read, List.length_map] using cursor
    · simpa [rustImpactRow, ConfidentialTokenMintProcessorTranscript.activeFields,
        active, Operand.read, List.length_map] using cursor
  | _ =>
    simp [rustImpactRow, ConfidentialTokenMintProcessorTranscript.activeFields] at accepted ⊢
    cases accepted
    rfl

theorem rustImpactRows_cursor {r next : RustImpactState} {a : Assignment}
    {rows : List Row} (memory : r.memory = fun name => some (a name))
    (accepted : rustImpactRows r rows = some next) :
    next.cursor = r.cursor + (rows.flatMap (ConfidentialTokenMintProcessorTranscript.activeFields a)).length := by
  induction rows generalizing r next with
  | nil =>
    simp [rustImpactRows] at accepted
    cases accepted
    simp
  | cons row rows ih =>
    unfold rustImpactRows at accepted
    cases rowAccepted : rustImpactRow r row with
    | none => simp [rowAccepted] at accepted
    | some middle =>
      simp [rowAccepted] at accepted
      have middleFrame := rustImpactRow_preserves_frame rowAccepted
      have middleCursor := rustImpactRow_cursor memory rowAccepted
      have tailMemory : middle.memory = fun name => some (a name) := by
        rw [middleFrame.1, memory]
      have tailCursor := ih tailMemory accepted
      rw [tailCursor, middleCursor]
      simp [List.flatMap_cons, List.length_append]
      omega

theorem rustImpactRows_preserves_transcript {r next : RustImpactState}
    {rows : List Row}
    (accepted : rustImpactRows r rows = some next) :
    next.transcript = r.transcript := by
  induction rows generalizing r next with
  | nil =>
    simp [rustImpactRows] at accepted
    cases accepted
    rfl
  | cons row rows ih =>
    unfold rustImpactRows at accepted
    cases rowAccepted : rustImpactRow r row with
    | none => simp [rowAccepted] at accepted
    | some middle =>
      simp [rowAccepted] at accepted
      have rowFrame := rustImpactRow_preserves_frame rowAccepted
      have tailFrame := ih accepted
      exact tailFrame.trans rowFrame.2

theorem impactStep_active_fields {a : Assignment} {row : Row}
    {item : Option ConfidentialTokenMintProcessorTranscript.Step}
    (accepted : ConfidentialTokenMintProcessorTranscript.impactStep a row = some item) :
    item.toList.flatMap ConfidentialTokenMintProcessorTranscript.Step.active =
      ConfidentialTokenMintProcessorTranscript.activeFields a row := by
  cases row with
  | scalar instruction =>
    cases instruction with
    | impact guard inputs =>
      by_cases isOne : guard.read a = one
      · simp [ConfidentialTokenMintProcessorTranscript.impactStep, isOne] at accepted
        cases accepted
        simp [ConfidentialTokenMintProcessorTranscript.activeFields, isOne,
          ConfidentialTokenMintProcessorTranscript.Step.active]
      · by_cases isZero : guard.read a = zero
        · simp [ConfidentialTokenMintProcessorTranscript.impactStep, isOne, isZero,
            scalar_zero_ne_one] at accepted
          cases accepted
          simp [ConfidentialTokenMintProcessorTranscript.activeFields, isOne, isZero,
            scalar_zero_ne_one, ConfidentialTokenMintProcessorTranscript.Step.active]
        · simp [ConfidentialTokenMintProcessorTranscript.impactStep, isOne, isZero,
            scalar_zero_ne_one] at accepted
    | _ =>
      simp [ConfidentialTokenMintProcessorTranscript.impactStep] at accepted
      cases accepted
      simp [ConfidentialTokenMintProcessorTranscript.activeFields]
  | guardedImpact guard inputs =>
    by_cases isOne : a guard = one
    · simp [ConfidentialTokenMintProcessorTranscript.impactStep, isOne] at accepted
      cases accepted
      simp [ConfidentialTokenMintProcessorTranscript.activeFields, isOne,
        ConfidentialTokenMintProcessorTranscript.Step.active]
    · by_cases isZero : a guard = zero
      · simp [ConfidentialTokenMintProcessorTranscript.impactStep, isOne, isZero,
          scalar_zero_ne_one] at accepted
        cases accepted
        simp [ConfidentialTokenMintProcessorTranscript.activeFields, isOne, isZero, scalar_zero_ne_one,
          ConfidentialTokenMintProcessorTranscript.Step.active]
      · simp [ConfidentialTokenMintProcessorTranscript.impactStep, isOne, isZero,
          scalar_zero_ne_one] at accepted
  | _ =>
    simp [ConfidentialTokenMintProcessorTranscript.impactStep] at accepted
    cases accepted
    simp [ConfidentialTokenMintProcessorTranscript.activeFields]

theorem scan_active_length {a : Assignment} {rows : List Row}
    {result : ConfidentialTokenMintProcessorTranscript.Result}
    (accepted : ConfidentialTokenMintProcessorTranscript.scan a rows = some result) :
    result.active.length = (rows.flatMap (ConfidentialTokenMintProcessorTranscript.activeFields a)).length := by
  induction rows generalizing result with
  | nil =>
    simp [ConfidentialTokenMintProcessorTranscript.scan, ConfidentialTokenMintProcessorTranscript.Result.empty] at accepted
    cases accepted
    rfl
  | cons row rows ih =>
    unfold ConfidentialTokenMintProcessorTranscript.scan at accepted
    cases itemAccepted : ConfidentialTokenMintProcessorTranscript.impactStep a row with
    | none => simp [itemAccepted] at accepted
    | some item =>
      cases tailAccepted : ConfidentialTokenMintProcessorTranscript.scan a rows with
      | none => simp [itemAccepted, tailAccepted] at accepted
      | some tail =>
        have rowActive := impactStep_active_fields itemAccepted
        have tailLength := ih tailAccepted
        cases item with
        | none =>
          simp [itemAccepted, tailAccepted] at accepted
          cases accepted
          have inactive :
              ConfidentialTokenMintProcessorTranscript.activeFields a row = [] := by
            simpa using rowActive.symm
          simp [inactive, tailLength]
        | some step =>
          simp [itemAccepted, tailAccepted] at accepted
          cases accepted
          have activeFieldsEq : step.active =
              ConfidentialTokenMintProcessorTranscript.activeFields a row := by
            simpa using rowActive
          simp [ConfidentialTokenMintProcessorTranscript.Result.cons,
            activeFieldsEq, tailLength, List.length_append]

theorem checkPreimage_active_length {a : Assignment} {rows : List Row}
    {preimage : ConfidentialTokenMintProcessorTranscript.Preimage}
    {checkedOutput : List Scalar × List (Option Nat)}
    (accepted : ConfidentialTokenMintProcessorTranscript.checkPreimage a rows preimage = some checkedOutput) :
    preimage.activeTranscript.length =
      (rows.flatMap (ConfidentialTokenMintProcessorTranscript.activeFields a)).length := by
  unfold ConfidentialTokenMintProcessorTranscript.checkPreimage at accepted
  cases checked : ConfidentialTokenMintProcessorTranscript.check a rows preimage.activeTranscript with
  | none => simp [checked] at accepted
  | some result =>
    have checkedSound := ConfidentialTokenMintProcessorTranscript.check_sound checked
    have scannedLength := scan_active_length checkedSound.1
    rw [← checkedSound.2, scannedLength]

theorem checkPreimage_result {a : Assignment} {rows : List Row}
    {preimage : ConfidentialTokenMintProcessorTranscript.Preimage}
    {checkedOutput : List Scalar × List (Option Nat)}
    (accepted : ConfidentialTokenMintProcessorTranscript.checkPreimage a rows preimage =
      some checkedOutput) :
    ∃ result, ConfidentialTokenMintProcessorTranscript.scan a rows = some result ∧
      checkedOutput =
        (ConfidentialTokenMintProcessorTranscript.publicFields preimage.binding
          preimage.communicationCommitment result, result.skips) := by
  unfold ConfidentialTokenMintProcessorTranscript.checkPreimage at accepted
  cases checked : ConfidentialTokenMintProcessorTranscript.check a rows preimage.activeTranscript with
  | none => simp [checked] at accepted
  | some result =>
    simp [checked] at accepted
    cases accepted
    have checkedSound := ConfidentialTokenMintProcessorTranscript.check_sound checked
    exact ⟨result, checkedSound.1, rfl⟩

/-- For the rows produced by the mint ZKIR decoder, a successful upstream
preimage check and successful Rust execution consume exactly the active
transcript. The scalar schedule refines row by row, preserving field order,
zero padding, skips, and the related memory/group invariant. This theorem says
nothing about arithmetic, hashes, curves, or the compiler's whole execution. -/
theorem rustImpactRows_refines_checked_preimage
    {artifact : ArtifactBytes.Bytes} {program : MintProgram}
    (decoded : ConfidentialTokenMintRelation.decode (ArtifactBytes.tree artifact) = .ok program)
    (coverage : ConfidentialTokenMintProcessorTyped.checkCoverage artifact = Bool.true)
    {piPrefix : List Scalar} {a : Assignment}
    {preimage : ConfidentialTokenMintProcessorTranscript.Preimage}
    {checkedOutput : List Scalar × List (Option Nat)}
    {r nextR : RustImpactState} {l : ScalarState}
    (related : Related piPrefix r l)
    (memory : r.memory = fun name => some (a name))
    (startsAtBeginning : r.cursor = 0)
    (transcript : r.transcript = preimage.activeTranscript)
    (checked : ConfidentialTokenMintProcessorTranscript.checkPreimage a program.rows preimage = some checkedOutput)
    (accepted : rustImpactRows r program.rows = some nextR) :
    ∃ nextL, scalarImpactRows l program.rows = some nextL ∧
      Related piPrefix nextR nextL ∧
      nextR.cursor = preimage.activeTranscript.length ∧ nextL.activeTape = [] ∧
      program.rows.length = 317 ∧
      ConfidentialTokenMintProcessorTyped.coverage program = Bool.true := by
  obtain ⟨coveredProgram, coveredDecoded, rowCount, covered⟩ :=
    ConfidentialTokenMintProcessorTyped.checkCoverage_sound coverage
  have sameProgram : coveredProgram = program :=
    Except.ok.inj (coveredDecoded.symm.trans decoded)
  subst program
  obtain ⟨nextL, scalarAccepted, finalRelated⟩ :=
    rustImpactRows_refines related accepted
  have cursor := rustImpactRows_cursor memory accepted
  have activeLength := checkPreimage_active_length checked
  have finalCursor : nextR.cursor = preimage.activeTranscript.length := by
    rw [cursor, startsAtBeginning, activeLength]
    simp
  have finalTranscript := rustImpactRows_preserves_transcript accepted
  have remaining := finalRelated.remaining
  rw [finalTranscript, transcript, finalCursor] at remaining
  simp at remaining
  exact ⟨nextL, scalarAccepted, finalRelated, finalCursor, remaining,
    rowCount, covered⟩

/-- With the mint's two public header fields and empty processor groups as the
initial state, Rust's complete Impact schedule emits exactly the padded
public fields and skip entries accepted by `checkPreimage`. -/
theorem rustImpactRows_refines_mint_checked_output
    {artifact : ArtifactBytes.Bytes} {program : MintProgram}
    (decoded : ConfidentialTokenMintRelation.decode (ArtifactBytes.tree artifact) = .ok program)
    (coverage : ConfidentialTokenMintProcessorTyped.checkCoverage artifact = Bool.true)
    {a : Assignment} {preimage : ConfidentialTokenMintProcessorTranscript.Preimage}
    {checkedOutput : List Scalar × List (Option Nat)}
    {r nextR : RustImpactState} {l : ScalarState}
    (related : Related [preimage.binding, preimage.communicationCommitment] r l)
    (leanGroupsEmpty : l.groups = [])
    (leanSkipsEmpty : l.skips = [])
    (memory : r.memory = fun name => some (a name))
    (startsAtBeginning : r.cursor = 0)
    (transcript : r.transcript = preimage.activeTranscript)
    (checked : ConfidentialTokenMintProcessorTranscript.checkPreimage a program.rows preimage =
      some checkedOutput)
    (accepted : rustImpactRows r program.rows = some nextR) :
    ∃ nextL, scalarImpactRows l program.rows = some nextL ∧
      Related [preimage.binding, preimage.communicationCommitment] nextR nextL ∧
      nextR.cursor = preimage.activeTranscript.length ∧ nextL.activeTape = [] ∧
      program.rows.length = 317 ∧
      ConfidentialTokenMintProcessorTyped.coverage program = Bool.true ∧
      nextR.pis = checkedOutput.1 ∧ nextR.piSkips = checkedOutput.2 := by
  obtain ⟨nextL, scalarAccepted, finalRelated, finalCursor, emptyTape, rowCount, covered⟩ :=
    rustImpactRows_refines_checked_preimage decoded coverage related memory
      startsAtBeginning transcript checked accepted
  obtain ⟨result, scanAccepted, outputEq⟩ := checkPreimage_result checked
  have scanOutputs := rustImpactRows_scan_outputs memory accepted scanAccepted
  have initialPis : r.pis = [preimage.binding, preimage.communicationCommitment] := by
    rw [related.pis]
    simp [leanGroupsEmpty]
  have initialSkips : r.piSkips = [] := by
    rw [related.skips, leanSkipsEmpty]
  have exactPis : nextR.pis = checkedOutput.1 := by
    rw [scanOutputs.1, initialPis, outputEq]
    simp [ConfidentialTokenMintProcessorTranscript.publicFields]
  have exactSkips : nextR.piSkips = checkedOutput.2 := by
    rw [scanOutputs.2, initialSkips, outputEq]
    simp
  exact ⟨nextL, scalarAccepted, finalRelated, finalCursor, emptyTape,
    rowCount, covered, exactPis, exactSkips⟩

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

private def controlAssignment : Assignment
  | "guard" => one
  | "left" => scalar 7
  | "right" => scalar 9
  | _ => zero

private def controlMemory (assignment : Assignment) : String → Option Scalar :=
  fun name => some (assignment name)

private def controlRust (tape : List Scalar) : RustImpactState :=
  { memory := controlMemory controlAssignment, pis := [], piSkips := [],
    transcript := tape, cursor := 0 }

private def controlMintRust : RustImpactState :=
  { controlRust [scalar 7, scalar 9] with pis := [zero, zero] }

private def controlMintRustAfter : RustImpactState :=
  { controlMintRust with
    pis := [zero, zero, scalar 7, scalar 9]
    piSkips := [none]
    cursor := 2 }

private def controlRows : List Row :=
  [.scalar (.impact (.reference "guard") [.reference "left", .reference "right"])]

private def controlPreimage (tape : List Scalar) : ConfidentialTokenMintProcessorTranscript.Preimage :=
  ⟨zero, zero, tape⟩

example :
    rustImpactRows controlMintRust controlRows = some controlMintRustAfter ∧
      ConfidentialTokenMintProcessorTranscript.checkPreimage controlAssignment
        controlRows (controlPreimage [scalar 7, scalar 9]) =
          some ([zero, zero, scalar 7, scalar 9], [none]) := by
  constructor
  · simp [rustImpactRows, rustImpactRow, rustImpactStep, rustActive, rustRead,
      rustReadFields, compareFields, controlMintRust, controlMintRustAfter,
      controlRust, controlAssignment, controlMemory, controlRows, scalar_one_ne_zero]
  · simp [controlAssignment, controlRows, controlPreimage, Operand.read,
      ConfidentialTokenMintProcessorTranscript.checkPreimage,
      ConfidentialTokenMintProcessorTranscript.check,
      ConfidentialTokenMintProcessorTranscript.scan,
      ConfidentialTokenMintProcessorTranscript.impactStep,
      ConfidentialTokenMintProcessorTranscript.Result.cons,
      ConfidentialTokenMintProcessorTranscript.Result.empty,
      ConfidentialTokenMintProcessorTranscript.publicFields,
      scalar_one_ne_zero]

example :
    rustImpactRows { controlMintRust with transcript := [scalar 9, scalar 7] }
      controlRows = none ∧
    ConfidentialTokenMintProcessorTranscript.checkPreimage controlAssignment
      controlRows (controlPreimage [scalar 9, scalar 7]) = none := by
  constructor
  · simp [rustImpactRows, rustImpactRow, rustImpactStep, rustActive, rustRead,
      rustReadFields, compareFields, controlMintRust, controlRust, controlAssignment,
      controlMemory, controlRows, scalar_one_ne_zero, scalar_seven_ne_nine,
      scalar_nine_ne_seven]
  · simp [controlAssignment, controlRows, controlPreimage, Operand.read,
      ConfidentialTokenMintProcessorTranscript.checkPreimage,
      ConfidentialTokenMintProcessorTranscript.check,
      ConfidentialTokenMintProcessorTranscript.scan,
      ConfidentialTokenMintProcessorTranscript.impactStep,
      ConfidentialTokenMintProcessorTranscript.Result.cons,
      ConfidentialTokenMintProcessorTranscript.Result.empty,
      scalar_one_ne_zero, scalar_seven_ne_nine, scalar_nine_ne_seven]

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

example : (rustImpactRows mismatchRust
    [.scalar (.impact (.immediate zero) [.reference "%missing"])]).isSome = .true := by
  simp [rustImpactRows, rustImpactRow, rustImpactStep, mismatchRust,
    rustRead, rustInactive, scalar_zero_ne_one]

example : rustImpactRows mismatchRust
    [.scalar (.impact (.immediate one) [.reference "%missing"])] = none := by
  simp [rustImpactRows, rustImpactRow, rustImpactStep, mismatchRust,
    rustRead, rustActive, rustReadFields, compareFields, scalar_zero_ne_one,
    scalar_one_ne_zero]

example : rustImpactRows (controlRust [scalar 7]) controlRows = none := by
  simp [rustImpactRows, rustImpactRow, rustImpactStep, controlRust,
    controlMemory, controlAssignment, controlRows, rustRead, rustActive,
    rustReadFields, compareFields, scalar_zero_ne_one, scalar_one_ne_zero]

example :
    rustImpactRows (controlRust [scalar 7, scalar 9])
      [.scalar (.impact (.reference "guard") [.reference "right", .reference "left"])] = none := by
  simp [rustImpactRows, rustImpactRow, rustImpactStep, controlRust,
    controlMemory, controlAssignment, rustRead, rustActive, rustReadFields,
    compareFields, scalar_zero_ne_one, scalar_one_ne_zero,
    scalar_seven_ne_nine, scalar_nine_ne_seven]

example : rustImpactRows (controlRust [scalar 7, scalar 9])
    [.scalar (.impact (.reference "guard")
      [.reference "left", .reference "right", .immediate (scalar 11)])] = none := by
  simp [rustImpactRows, rustImpactRow, rustImpactStep, controlRust,
    controlMemory, controlAssignment, rustRead, rustActive, rustReadFields,
    compareFields, scalar_zero_ne_one, scalar_one_ne_zero,
    scalar_seven_ne_nine, scalar_nine_ne_seven]

example :
    (rustImpactRows (controlRust [scalar 7, scalar 9])
        [.scalar (.impact (.reference "guard") [.reference "left"])]).isSome = .true ∧
      ConfidentialTokenMintProcessorTranscript.checkPreimage controlAssignment
        [.scalar (.impact (.reference "guard") [.reference "left"])]
        (controlPreimage [scalar 7, scalar 9]) = none := by
  simp [rustImpactRows, rustImpactRow, rustImpactStep, controlRust,
    controlMemory, controlAssignment, controlPreimage, rustRead, rustActive,
    rustReadFields, compareFields, ConfidentialTokenMintProcessorTranscript.checkPreimage,
    ConfidentialTokenMintProcessorTranscript.check, ConfidentialTokenMintProcessorTranscript.scan,
    ConfidentialTokenMintProcessorTranscript.impactStep, ConfidentialTokenMintProcessorTranscript.Result.cons,
    ConfidentialTokenMintProcessorTranscript.Result.empty, ConfidentialTokenMintProcessorTranscript.activeFields,
    Operand.read, scalar_zero_ne_one, scalar_one_ne_zero]

example : rustImpactRows
    { (controlRust [scalar 7, scalar 9]) with
      memory := controlMemory (fun name =>
        if name = "guard" then scalar 2 else controlAssignment name) }
    controlRows = none := by
  simp [rustImpactRows, rustImpactRow, rustImpactStep, controlRust,
    controlMemory, controlAssignment, controlRows, rustRead, scalar_zero_ne_one,
    scalar_one_ne_zero, scalar_two_ne_zero, scalar_two_ne_one]

end OpenZeppelinPort.ConfidentialTokenMintRustImpactRefinement
