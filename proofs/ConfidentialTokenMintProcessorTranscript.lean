import proofs.ConfidentialTokenMintGroupAgreement

/-! A field-level model of the Impact branch in the pinned ZKIR 3.2.1
preprocessor. This module does not model its arithmetic, hash or curve
instructions. It starts with an independently supplied satisfying assignment
and computes the padded statement, active input tape and skip schedule. -/

namespace OpenZeppelinPort.ConfidentialTokenMintProcessorTranscript

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning

structure Step where
  padded : List Scalar
  active : List Scalar
  skip : Option Nat
  deriving Repr, DecidableEq

/-- Each guarded-off row reserves its full public width. An invalid guard
rejects rather than silently acting as false. -/
def impactStep (a : Assignment) : Row → Option (Option Step)
  | .scalar (.impact guard inputs) =>
    if guard.read a = one then
      let values := inputs.map (·.read a)
      some (some ⟨values, values, none⟩)
    else if guard.read a = zero then
      some (some ⟨List.replicate inputs.length zero, [], some inputs.length⟩)
    else none
  | .guardedImpact guard inputs =>
    let values := inputs.map (·.read a)
    if a guard = one then some (some ⟨values, values, none⟩)
    else if a guard = zero then
      some (some ⟨List.replicate inputs.length zero, [], some inputs.length⟩)
    else none
  | _ => some none

structure Result where
  groups : List (List Scalar)
  active : List Scalar
  skips : List (Option Nat)
  deriving Repr, DecidableEq

def Result.empty : Result := ⟨[], [], []⟩

def Result.cons (step : Step) (rest : Result) : Result :=
  ⟨step.padded :: rest.groups, step.active ++ rest.active, step.skip :: rest.skips⟩

/-- Process every decoded row in order. Non-Impact rows do not contribute a
public field or skip entry. -/
def scan (a : Assignment) : List Row → Option Result
  | [] => some Result.empty
  | row :: rows => do
    let item ← impactStep a row
    let rest ← scan a rows
    match item with
    | none => pure rest
    | some step => pure (Result.cons step rest)

/-- Match the active-only host transcript in addition to computing padded
public fields. This equality includes a full-consumption check. -/
def check (a : Assignment) (rows : List Row) (activeInputs : List Scalar) : Option Result := do
  let result ← scan a rows
  if result.active = activeInputs then some result else none

def publicFields (binding commitment : Scalar) (result : Result) : List Scalar :=
  [binding, commitment] ++ result.groups.flatten

structure Preimage where
  binding : Scalar
  communicationCommitment : Scalar
  activeTranscript : List Scalar

def checkPreimage (a : Assignment) (rows : List Row) (preimage : Preimage) :
    Option (List Scalar × List (Option Nat)) := do
  let result ← check a rows preimage.activeTranscript
  return (publicFields preimage.binding preimage.communicationCommitment result, result.skips)

theorem check_sound {a : Assignment} {rows : List Row} {activeInputs : List Scalar}
    {result : Result} (accepted : check a rows activeInputs = some result) :
    scan a rows = some result ∧ result.active = activeInputs := by
  cases scanned : scan a rows with
  | none => simp [check, scanned] at accepted
  | some observed =>
    by_cases same : observed.active = activeInputs
    · simp [check, scanned, same] at accepted
      cases accepted
      exact ⟨rfl, same⟩
    · simp [check, scanned, same] at accepted

theorem scan_shape {a : Assignment} {rows : List Row} {result : Result}
    (accepted : scan a rows = some result) :
    result.groups.length = result.skips.length := by
  induction rows generalizing result with
  | nil =>
    simp [scan, Result.empty] at accepted
    cases accepted
    rfl
  | cons row rest ih =>
    unfold scan at accepted
    cases item : impactStep a row with
    | none => simp [item] at accepted
    | some observation =>
      cases tail : scan a rest with
      | none => simp [item, tail] at accepted
      | some later =>
        cases observation with
        | none =>
          simp [item, tail] at accepted
          cases accepted
          exact ih tail
        | some step =>
          simp [item, tail] at accepted
          cases accepted
          simp [Result.cons, ih tail]

/-- Independently read the active-only tape and activity schedule from the
decoded rows. The schedule records every Impact row, even when inactive. -/
def activeFields (a : Assignment) : Row → List Scalar
  | .scalar (.impact guard inputs) =>
    if guard.read a = one then inputs.map (·.read a) else []
  | .guardedImpact guard inputs =>
    if a guard = one then inputs.map (·.read a) else []
  | _ => []

def skipEntry (a : Assignment) : Row → List (Option Nat)
  | .scalar (.impact guard inputs) =>
    [if guard.read a = one then none else some inputs.length]
  | .guardedImpact guard inputs =>
    [if a guard = one then none else some inputs.length]
  | _ => []

variable {ctx : EvalContext} {hash : Hash} {p : MintProgram} {w : Witness}
    {args : List Scalar} {streams : InputStreams} {groups : List (List Scalar)}

private theorem step_agrees (row : Row) (holds : Holds ctx hash w row) :
    ∃ item, impactStep w.native row = some item ∧
      item.map Step.padded = impactFields w.native row ∧
      item.toList.flatMap Step.active = activeFields w.native row ∧
      item.toList.map Step.skip = skipEntry w.native row := by
  cases row with
  | scalar instruction =>
    cases instruction <;> try exact ⟨none, rfl, rfl, rfl, rfl⟩
    case impact guard inputs =>
      change guard.read w.native = zero ∨ guard.read w.native = one at holds
      rcases holds with no | yes
      · refine ⟨some ⟨List.replicate inputs.length zero, [], some inputs.length⟩,
          ?_, ?_, ?_, ?_⟩
        · simp [impactStep, no, zero_ne_one]
        · simp [impactFields, no, zero_ne_one]
        · simp [activeFields, no, zero_ne_one]
        · simp [skipEntry, no, zero_ne_one]
      · refine ⟨some ⟨inputs.map (·.read w.native), inputs.map (·.read w.native), none⟩,
          ?_, ?_, ?_, ?_⟩
        · simp [impactStep, yes]
        · simp [impactFields, yes]
        · simp [activeFields, yes]
        · simp [skipEntry, yes]
  | guardedImpact guard inputs =>
    rcases holds with no | yes
    · refine ⟨some ⟨List.replicate inputs.length zero, [], some inputs.length⟩,
        ?_, ?_, ?_, ?_⟩
      · simp [impactStep, no, zero_ne_one]
      · simp [impactFields, no, zero_ne_one]
      · simp [activeFields, no, zero_ne_one]
      · simp [skipEntry, no, zero_ne_one]
    · refine ⟨some ⟨inputs.map (·.read w.native), inputs.map (·.read w.native), none⟩,
        ?_, ?_, ?_, ?_⟩
      · simp [impactStep, yes]
      · simp [impactFields, yes]
      · simp [activeFields, yes]
      · simp [skipEntry, yes]
  | _ => exact ⟨none, rfl, rfl, rfl, rfl⟩

theorem scan_groups (rows : List Row)
    (holds : ∀ row ∈ rows, Holds ctx hash w row) :
    ∃ result, scan w.native rows = some result ∧
      result.groups = rows.filterMap (impactFields w.native) ∧
      result.active = rows.flatMap (activeFields w.native) ∧
      result.skips = rows.flatMap (skipEntry w.native) := by
  induction rows with
  | nil => exact ⟨Result.empty, rfl, rfl, rfl, rfl⟩
  | cons row rest ih =>
    obtain ⟨item, step, fields, active, skips⟩ :=
      step_agrees row (holds row (by simp))
    obtain ⟨later, tail, groupsEq, activeEq, skipsEq⟩ :=
      ih (fun found h => holds found (by simp [h]))
    cases item with
    | none =>
      simp only [Option.map_none] at fields
      simp only [Option.toList_none, List.flatMap_nil] at active
      simp only [Option.toList_none, List.map_nil] at skips
      refine ⟨later, by simp [scan, step, tail], ?_, ?_, ?_⟩
      · simp [← fields, groupsEq]
      · simp [← active, activeEq]
      · simp [← skips, skipsEq]
    | some first =>
      simp only [Option.map_some] at fields
      refine ⟨Result.cons first later, ?_, ?_, ?_, ?_⟩
      · simp [scan, step, tail]
      · change first.padded :: later.groups = (row :: rest).filterMap (impactFields w.native)
        simp [← fields, groupsEq]
      · change first.active ++ later.active = (row :: rest).flatMap (activeFields w.native)
        simp [← active, activeEq]
      · change first.skip :: later.skips = (row :: rest).flatMap (skipEntry w.native)
        simp [← skips, skipsEq]

theorem checked_groups (sat : Satisfies ctx hash p w args streams groups) :
    ∃ result, scan w.native p.rows = some result ∧ result.groups = groups ∧
      result.active = p.rows.flatMap (activeFields w.native) ∧
      result.skips = p.rows.flatMap (skipEntry w.native) := by
  obtain ⟨result, run, eq, active, skips⟩ := scan_groups p.rows sat.constraints
  exact ⟨result, run, eq.trans sat.impacts, active, skips⟩

theorem checked_active_tape (sat : Satisfies ctx hash p w args streams groups) :
    ∃ result,
      check w.native p.rows (p.rows.flatMap (activeFields w.native)) = some result ∧
      result.groups = groups ∧
      result.active = p.rows.flatMap (activeFields w.native) ∧
      result.skips = p.rows.flatMap (skipEntry w.native) ∧
      result.groups.length = result.skips.length := by
  obtain ⟨result, scanned, emitted, active, skips⟩ := checked_groups sat
  refine ⟨result, ?_, emitted, active, skips, scan_shape scanned⟩
  simp [check, scanned, active]

/-- A changed, missing or extra active field cannot pass preprocessing for
the same satisfying assignment. This covers full tape consumption. -/
theorem changed_tape_rejected (sat : Satisfies ctx hash p w args streams groups)
    (changed : List Scalar)
    (different : changed ≠ p.rows.flatMap (activeFields w.native)) :
    check w.native p.rows changed = none := by
  obtain ⟨result, scanned, _, active, _⟩ := checked_groups sat
  simp [check, scanned, active, different.symm]

/-- The static Impact plan has 75 slots containing 298 fields. With the
binding and communication commitment, this is the 300-field public vector
of the pinned upstream prover interface. -/
theorem checked_statement {zkir impact : ArtifactBytes.Bytes}
    {plan : ConfidentialTokenMintImpactPlan.Plan}
    (reads : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (guards : ConfidentialTokenMintNativeGuards.check zkir = Bool.true)
    (planCheck : ConfidentialTokenMintImpactPlan.check impact = Bool.true)
    (decoded : decode (ArtifactBytes.tree zkir) = .ok p)
    (planDecoded : ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree impact) = .ok plan)
    (sat : Satisfies ctx hash p w args streams groups)
    (preimage : Preimage)
    (binding : Scalar) (commitment : Scalar)
    (bindingOk : preimage.binding = binding)
    (commitmentOk : preimage.communicationCommitment = commitment)
    (activeOk : preimage.activeTranscript = p.rows.flatMap (activeFields w.native)) :
    ∃ result,
      checkPreimage w.native p.rows preimage =
        some (publicFields binding commitment result, result.skips) ∧
      result.groups = groups ∧ result.groups.length = 75 ∧
      result.active = preimage.activeTranscript ∧
      result.skips = p.rows.flatMap (skipEntry w.native) ∧
      result.skips.length = 75 ∧
      (publicFields binding commitment result).length = 300 := by
  obtain ⟨result, accepted, emitted, active, skips, matching⟩ := checked_active_tape sat
  have projected := ConfidentialTokenMintGroupAgreement.checked_project
    reads guards decoded planDecoded sat
  have shape := ConfidentialTokenMintImpactGroups.checked_shape planCheck planDecoded projected
  have width : (ConfidentialTokenMintImpactGroups.planWidths
      ConfidentialTokenMintImpactPlan.expected).sum = 298 := by decide +kernel
  have count : result.groups.length = 75 := by rw [emitted]; exact shape.2
  refine ⟨result, ?_, emitted, count, active.trans activeOk.symm, skips,
    matching.symm.trans count, ?_⟩
  · simp [checkPreimage, activeOk, accepted, bindingOk, commitmentOk]
  simp [publicFields, List.length_flatten, emitted, shape.1, width]

private def sampleAssignment : Assignment
  | "off" => zero
  | "x" => scalar 7
  | "y" => scalar 9
  | _ => zero

private def sampleRows : List Row :=
  [.scalar (.impact (.immediate one) [.reference "x", .reference "y"]),
   .guardedImpact "off" [.reference "x", .reference "y"]]

private def sampleResult : Result :=
  ⟨[[scalar 7, scalar 9], [zero, zero]], [scalar 7, scalar 9], [none, some 2]⟩

example : scan sampleAssignment sampleRows = some sampleResult := by decide
example : check sampleAssignment sampleRows [scalar 7, scalar 9] = some sampleResult := by decide
example : check sampleAssignment sampleRows [scalar 9, scalar 7] = none := by decide
example : check sampleAssignment sampleRows [scalar 7] = none := by decide
example : check sampleAssignment sampleRows [scalar 7, scalar 9, zero] = none := by decide
example : check (fun name => if name = "off" then one else sampleAssignment name)
    sampleRows [scalar 7, scalar 9] = none := by decide
example : scan (fun name => if name = "off" then one else sampleAssignment name)
    sampleRows ≠ some sampleResult := by decide
example : scan (fun name => if name = "off" then scalar 2 else sampleAssignment name)
    sampleRows = none := by decide
example : scan sampleAssignment sampleRows ≠
    some ⟨[[scalar 7, scalar 9], [scalar 7, scalar 9]], [scalar 7, scalar 9],
      [none, some 2]⟩ := by decide
example : scan sampleAssignment
    [.scalar (.impact (.immediate one) [.reference "x", .reference "y"]),
     .guardedImpact "off" [.reference "x"]] ≠ some sampleResult := by decide

private def zeroScalarRows : List Row :=
  [.scalar (.impact (.immediate zero) [.reference "unresolved", .reference "x"])]

private def zeroScalarResult : Result :=
  ⟨[[zero, zero]], [], [some 2]⟩

example : scan sampleAssignment zeroScalarRows = some zeroScalarResult := by decide
example : check sampleAssignment zeroScalarRows [] = some zeroScalarResult := by decide
example : check sampleAssignment zeroScalarRows [zero] = none := by decide
example : scan sampleAssignment
    [.scalar (.impact (.immediate (scalar 2)) [.reference "x"])] = none := by decide
example : scan sampleAssignment zeroScalarRows ≠
    some ⟨[[zero, zero]], [], [none]⟩ := by decide

end OpenZeppelinPort.ConfidentialTokenMintProcessorTranscript
