import proofs.ConfidentialTokenMintRustImpactRefinement

namespace OpenZeppelinPort.ConfidentialTokenMintRustImpactCompleteness

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorScalar
open ConfidentialTokenMintProcessorTranscript ConfidentialTokenMintRustImpactRefinement

theorem compareFields_complete (fields rest : List Scalar) :
    compareFields fields (fields ++ rest) = some rest := by
  induction fields with
  | nil => rfl
  | cons field tail ih => simp [compareFields, ih]

private theorem step_exists {r : RustImpactState} {a : Assignment}
    (memory : r.memory = fun name => some (a name))
    (guard : Operand) (inputs : List Operand) {item : Option Step}
    (accepted : impactStep a (.scalar (.impact guard inputs)) = some item)
    (tail : List Scalar)
    (tape : r.transcript.drop r.cursor = item.toList.flatMap Step.active ++ tail) :
    ∃ next, rustImpactStep r guard inputs = some next ∧
      next.transcript.drop next.cursor = tail := by
  have guardRead := rustRead_assignment r memory guard
  by_cases onGuard : guard.read a = one
  · simp [impactStep, onGuard] at accepted
    subst item
    have fields := rustReadFields_assignment r memory inputs
    have tapeEq : r.transcript.drop r.cursor = inputs.map (·.read a) ++ tail := by
      simpa using tape
    have nonzero : (one : Scalar) ≠ zero := by decide
    let values := inputs.map (·.read a)
    refine ⟨{ r with
      pis := r.pis ++ values
      piSkips := r.piSkips ++ [none]
      cursor := r.cursor + values.length }, ?_, ?_⟩
    · simp [rustImpactStep, guardRead, onGuard, nonzero, rustActive, fields, tapeEq,
        compareFields_complete, values]
    · change r.transcript.drop (r.cursor + (inputs.map (·.read a)).length) = tail
      rw [← List.drop_drop, tapeEq, List.drop_left]
  · by_cases off : guard.read a = zero
    · simp [impactStep, off, show (zero : Scalar) ≠ one by decide] at accepted
      subst item
      refine ⟨rustInactive r inputs.length, by simp [rustImpactStep, guardRead, off], ?_⟩
      simpa [rustInactive] using tape
    · simp [impactStep, onGuard, off] at accepted

private theorem row_exists {r : RustImpactState} {a : Assignment}
    (memory : r.memory = fun name => some (a name))
    (row : Row) {item : Option Step}
    (accepted : impactStep a row = some item)
    (tail : List Scalar)
    (tape : r.transcript.drop r.cursor = item.toList.flatMap Step.active ++ tail) :
    ∃ next, rustImpactRow r row = some next ∧ next.transcript.drop next.cursor = tail := by
  cases row with
  | scalar instruction =>
    cases instruction with
    | impact guard inputs => exact step_exists memory guard inputs accepted tail tape
    | _ =>
      simp [impactStep] at accepted
      subst item
      exact ⟨r, rfl, by simpa using tape⟩
  | guardedImpact guard inputs =>
    exact step_exists memory (.reference guard) inputs accepted tail tape
  | _ =>
    simp [impactStep] at accepted
    subst item
    exact ⟨r, rfl, by simpa using tape⟩

/-- Construct a run for the scanned active fields at an arbitrary cursor,
leaving any later transcript untouched. No prior execution premise. -/
theorem run_of_scan {r : RustImpactState} {a : Assignment} {rows : List Row} {result : Result}
    (memory : r.memory = fun name => some (a name))
    (scanned : scan a rows = some result)
    (suffix : List Scalar)
    (tape : r.transcript.drop r.cursor = result.active ++ suffix) :
    ∃ next, rustImpactRows r rows = some next ∧ next.transcript.drop next.cursor = suffix := by
  induction rows generalizing r result with
  | nil =>
    simp [scan] at scanned
    subst result
    exact ⟨r, rfl, by simpa [Result.empty] using tape⟩
  | cons row rows ih =>
    cases head : impactStep a row with
    | none => simp [scan, head] at scanned
    | some item =>
      cases rest : scan a rows with
      | none => simp [scan, head, rest] at scanned
      | some after =>
        have input : r.transcript.drop r.cursor =
            item.toList.flatMap Step.active ++ (after.active ++ suffix) := by
          cases item <;> simp [scan, head, rest] at scanned <;> subst result <;>
            simpa [Result.cons, List.append_assoc] using tape
        obtain ⟨middle, first, remaining⟩ := row_exists memory row head _ input
        obtain ⟨next, run, finalTape⟩ :=
          ih ((rustImpactRow_preserves_frame first).1.trans memory) rest remaining
        exact ⟨next, by simp [rustImpactRows, first, run], finalTape⟩

def initial (a : Assignment) (p : Preimage) : RustImpactState :=
  ⟨fun name => some (a name), [p.binding, p.communicationCommitment], [], p.activeTranscript, 0⟩

def initialScalar (a : Assignment) (p : Preimage) : ScalarState :=
  ⟨fun name => some (a name), [], [], p.activeTranscript, [], []⟩

open ConfidentialTokenMintNativeMeaning

/-- Run the modeled upstream Impact branch from a satisfying assignment and
the active tape. Both header fields are supplied externally. No successful
processor run, padded public fields or skip positions are assumed. -/
theorem mint_impact_complete {zkir impact : ArtifactBytes.Bytes}
    {plan : ConfidentialTokenMintImpactPlan.Plan} {program : MintProgram}
    {ctx : EvalContext} {hash : Hash} {w : Witness} {args : List Scalar}
    {streams : InputStreams} {groups : List (List Scalar)}
    (reads : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (guards : ConfidentialTokenMintNativeGuards.check zkir = Bool.true)
    (planCheck : ConfidentialTokenMintImpactPlan.check impact = Bool.true)
    (decoded : decode (ArtifactBytes.tree zkir) = .ok program)
    (planDecoded : ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree impact) = .ok plan)
    (coverage : ConfidentialTokenMintProcessorTyped.checkCoverage zkir = Bool.true)
    (sat : Satisfies ctx hash program w args streams groups)
    (p : Preimage) (active : p.activeTranscript = program.rows.flatMap (activeFields w.native)) :
    ∃ next scalarNext,
      rustImpactRows (initial w.native p) program.rows = some next ∧
      scalarImpactRows (initialScalar w.native p) program.rows = some scalarNext ∧
      Related [p.binding, p.communicationCommitment] next scalarNext ∧
      next.cursor = p.activeTranscript.length ∧ scalarNext.activeTape = [] ∧
      program.rows.length = 317 ∧
      next.pis = [p.binding, p.communicationCommitment] ++ groups.flatten ∧
      next.piSkips = program.rows.flatMap (skipEntry w.native) ∧
      next.pis.length = 300 ∧ next.piSkips.length = 75 := by
  obtain ⟨result, checked, emitted, _, _, skips, count, width⟩ :=
    checked_statement reads guards planCheck decoded planDecoded sat p
      p.binding p.communicationCommitment rfl rfl active
  obtain ⟨observed, scanned, _, tapeEq, _⟩ := checked_groups sat
  obtain ⟨next, run, _⟩ := run_of_scan (r := initial w.native p) rfl scanned []
    (by simp [initial, tapeEq, active])
  have related : Related [p.binding, p.communicationCommitment]
      (initial w.native p) (initialScalar w.native p) :=
    ⟨rfl, rfl, rfl, rfl, Nat.zero_le _⟩
  obtain ⟨scalarNext, scalarRun, relation, exhausted, emptyTape, rows, _, fields, positions⟩ :=
    rustImpactRows_refines_mint_checked_output decoded coverage related rfl rfl rfl rfl rfl checked run
  refine ⟨next, scalarNext, run, scalarRun, relation, exhausted, emptyTape, rows, ?_, ?_, ?_, ?_⟩
  · simpa [publicFields, emitted] using fields
  · exact positions.trans skips
  · rw [fields]; exact width
  · rw [positions]; exact count

private theorem active_prefix {r next : RustImpactState} {a : Assignment}
    (memory : r.memory = fun name => some (a name)) (guard : Operand) (inputs : List Operand)
    (accepted : rustImpactStep r guard inputs = some next) :
    r.transcript.drop r.cursor =
      (if guard.read a = one then inputs.map (·.read a) else []) ++
        next.transcript.drop next.cursor := by
  have guardRead := rustRead_assignment r memory guard
  by_cases onGuard : guard.read a = one
  · have nonzero : (one : Scalar) ≠ zero := by decide
    have fields := rustReadFields_assignment r memory inputs
    cases compared : compareFields (inputs.map (·.read a)) (r.transcript.drop r.cursor) with
    | none => simp [rustImpactStep, guardRead, onGuard, nonzero, rustActive, fields, compared] at accepted
    | some tail =>
      simp [rustImpactStep, guardRead, onGuard, nonzero, rustActive, fields, compared] at accepted
      subst next
      have tape := compareFields_sound compared
      rw [ite_eq_left onGuard]
      change r.transcript.drop r.cursor = inputs.map (·.read a) ++
        r.transcript.drop (r.cursor + inputs.length)
      rw [← List.drop_drop, tape, ← List.length_map (f := fun x : Operand => x.read a), List.drop_left]
  · by_cases off : guard.read a = zero
    · simp [rustImpactStep, guardRead, off] at accepted
      subst next
      simp [onGuard, rustInactive]
    · simp [rustImpactStep, guardRead, onGuard, off] at accepted

private theorem row_prefix {r next : RustImpactState} {a : Assignment} {row : Row}
    (memory : r.memory = fun name => some (a name))
    (accepted : rustImpactRow r row = some next) :
    r.transcript.drop r.cursor = activeFields a row ++ next.transcript.drop next.cursor := by
  cases row with
  | scalar instruction =>
    cases instruction with
    | impact guard inputs => exact active_prefix memory guard inputs accepted
    | _ => simp [rustImpactRow] at accepted; subst next; rfl
  | guardedImpact guard inputs =>
    exact active_prefix memory (.reference guard) inputs accepted
  | _ => simp [rustImpactRow] at accepted; subst next; rfl

theorem consumed_fields {r next : RustImpactState} {a : Assignment} {rows : List Row}
    (memory : r.memory = fun name => some (a name))
    (accepted : rustImpactRows r rows = some next) :
    r.transcript.drop r.cursor = rows.flatMap (activeFields a) ++
      next.transcript.drop next.cursor := by
  induction rows generalizing r with
  | nil => simp [rustImpactRows] at accepted; subst next; rfl
  | cons row rows ih =>
    cases first : rustImpactRow r row with
    | none => simp [rustImpactRows, first] at accepted
    | some middle =>
      simp [rustImpactRows, first] at accepted
      have rest := ih ((rustImpactRow_preserves_frame first).1.trans memory) accepted
      rw [row_prefix memory first, rest, List.flatMap_cons, List.append_assoc]

/-- A successful run with full consumption excludes every changed, missing
or surplus active field, even if the altered tape has the right length. -/
theorem changed_tape_no_finished_run (a : Assignment) (p : Preimage) (rows : List Row)
    (different : p.activeTranscript ≠ rows.flatMap (activeFields a)) :
    ¬ ∃ next, rustImpactRows (initial a p) rows = some next ∧
      next.cursor = p.activeTranscript.length := by
  rintro ⟨next, run, exhausted⟩
  have exactTape := consumed_fields (a := a) rfl run
  rw [rustImpactRows_preserves_transcript run, exhausted] at exactTape
  exact different (by simpa [initial] using exactTape)

end OpenZeppelinPort.ConfidentialTokenMintRustImpactCompleteness
