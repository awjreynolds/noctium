import proofs.ConfidentialTokenMintProcessorRun

/-! Run-level frame facts for the typed mint processor. Accepted rows only
extend write-once scalar, exponent, point, and digest lanes. This module does
not identify the processor with the Rust witness VM. -/

namespace OpenZeppelinPort.ConfidentialTokenMintProcessorWhole

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintNativeCredit ConfidentialTokenMintNativeSeed
open ConfidentialTokenMintNativeSupply
open ConfidentialTokenMintProcessorScalar ConfidentialTokenMintProcessorTyped
open ConfidentialTokenMintProcessorStepSound ConfidentialTokenMintProcessorRun

structure TypedExtends (before after : TypedState) : Prop where
  scalar : ScalarExtends before.scalar after.scalar
  exponent : ∀ name value, before.exponent name = some value → after.exponent name = some value
  point : ∀ name value, before.point name = some value → after.point name = some value
  digest : ∀ name value, before.digest name = some value → after.digest name = some value

theorem typed_extends_refl (s : TypedState) : TypedExtends s s :=
  ⟨scalar_extends_refl s.scalar, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem typed_extends_trans {a b c : TypedState}
    (ab : TypedExtends a b) (bc : TypedExtends b c) : TypedExtends a c :=
  ⟨scalar_extends_trans ab.scalar bc.scalar,
   fun n v h => bc.exponent n v (ab.exponent n v h),
   fun n v h => bc.point n v (ab.point n v h),
   fun n v h => bc.digest n v (ab.digest n v h)⟩

theorem putExponent_extends {s next : TypedState} {name : String}
    {value : Fin Jubjub.scalarOrder}
    (accepted : putExponent s name value = some next) : TypedExtends s next := by
  cases h : s.exponent name with
  | some _ => simp [putExponent, h] at accepted
  | none =>
    simp [putExponent, h] at accepted
    cases accepted
    refine ⟨scalar_extends_refl _, ?_, fun _ _ found => found,
      fun _ _ found => found⟩
    intro other old found
    by_cases same : other = name
    · subst other
      rw [h] at found
      cases found
    · simpa [same] using found

theorem putPoint_extends {s next : TypedState} {name : String}
    {value : Nat × Nat}
    (accepted : putPoint s name value = some next) : TypedExtends s next := by
  obtain ⟨fresh, _, scalarEq, exponentEq, digestEq, frame⟩ := putPoint_frame accepted
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [scalarEq] using scalar_extends_refl s.scalar
  · intro other old found
    simpa [exponentEq] using found
  · intro other old found
    by_cases same : other = name
    · subst other
      rw [fresh] at found
      cases found
    · rw [frame other same]
      exact found
  · intro other old found
    simpa [digestEq] using found

theorem putDigest_extends {s next : TypedState} {name : String}
    {value : List Nat}
    (accepted : putDigest s name value = some next) : TypedExtends s next := by
  cases h : s.digest name with
  | some _ => simp [putDigest, h] at accepted
  | none =>
    simp [putDigest, h] at accepted
    cases accepted
    refine ⟨scalar_extends_refl _, fun _ _ found => found,
      fun _ _ found => found, ?_⟩
    intro other old found
    by_cases same : other = name
    · subst other
      rw [h] at found
      cases found
    · simpa [same] using found

theorem putNative_extends {s next : TypedState} {name : String}
    {value : Scalar}
    (accepted : putNative s name value = some next) : TypedExtends s next := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨scalar, written, result⟩
  cases result
  exact ⟨put_extends written, fun _ _ found => found,
    fun _ _ found => found, fun _ _ found => found⟩

theorem scalar_step_extends {ctx : EvalContext} {s next : TypedState}
    {instruction : Instruction}
    (accepted : stepTyped ctx s (.scalar instruction) = some next) :
    TypedExtends s next := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨scalar, executed, result⟩
  cases result
  exact ⟨step_extends executed, fun _ _ found => found,
    fun _ _ found => found, fun _ _ found => found⟩

theorem guarded_step_extends {ctx : EvalContext} {s next : TypedState}
    {guard : String} {inputs : List Operand}
    (accepted : stepTyped ctx s (.guardedImpact guard inputs) = some next) :
    TypedExtends s next := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨scalar, executed, result⟩
  cases result
  exact ⟨step_extends executed, fun _ _ found => found,
    fun _ _ found => found, fun _ _ found => found⟩

theorem stepTyped_extends {ctx : EvalContext} {s next : TypedState} {row : Row}
    (accepted : stepTyped ctx s row = some next) : TypedExtends s next := by
  cases row with
  | scalar instruction => exact scalar_step_extends accepted
  | guardedImpact guard inputs => exact guarded_step_extends accepted
  | fromCoordinates x y dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, result⟩
    split at result
    · split at result
      · exact putPoint_extends result
      · cases result
    · cases result
  | intoCoordinates source x y =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, result⟩
    split at result
    · cases result
    · rcases Option.bind_eq_some_iff.mp result with ⟨middle, first, second⟩
      exact typed_extends_trans (putNative_extends first) (putNative_extends second)
  | scalarFromNative value dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, result⟩
    exact putExponent_extends result
  | mulGenerator source dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, result⟩
    split at result
    · exact putPoint_extends result
    · cases result
  | pointMul point exponent dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, result⟩
    split at result
    · cases result
    · rcases Option.bind_eq_some_iff.mp result with ⟨_, _, result⟩
      split at result
      · exact putPoint_extends result
      · cases result
  | pointAdd a b dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, result⟩
    split at result
    · cases result
    · rcases Option.bind_eq_some_iff.mp result with ⟨_, _, result⟩
      split at result
      · exact putPoint_extends result
      · cases result
  | persistentHash alignment inputs dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨_, _, result⟩
    split at result
    · exact putDigest_extends result
    · cases result
  | bytesIntoNatives source lo hi =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, result⟩
    split at result
    · cases result
    · rcases Option.bind_eq_some_iff.mp result with ⟨middle, first, second⟩
      exact typed_extends_trans (putNative_extends first) (putNative_extends second)
  | encode source dst =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨_, _, result⟩
    exact putNative_extends result

theorem runTyped_extends {ctx : EvalContext} {s next : TypedState}
    {rows : List Row} (accepted : runTyped ctx s rows = some next) :
    TypedExtends s next := by
  induction rows generalizing s with
  | nil =>
    simp [runTyped] at accepted
    cases accepted
    exact typed_extends_refl _
  | cons row rest ih =>
    rcases Option.bind_eq_some_iff.mp accepted with ⟨middle, head, tail⟩
    exact typed_extends_trans (stepTyped_extends head) (ih tail)

def finishTyped (s : TypedState) : Option TypedState :=
  if s.scalar.publicTape.isEmpty && s.scalar.privateTape.isEmpty &&
      s.scalar.activeTape.isEmpty then some s else none

def runFinished (ctx : EvalContext) (initial : TypedState) (rows : List Row) :
    Option TypedState := do
  let result ← runTyped ctx initial rows
  finishTyped result

theorem finishTyped_exact_tapes {s final : TypedState}
    (accepted : finishTyped s = some final) :
    final = s ∧ s.scalar.publicTape = [] ∧ s.scalar.privateTape = [] ∧
      s.scalar.activeTape = [] := by
  simp [finishTyped] at accepted
  obtain ⟨⟨⟨publicEmpty, privateEmpty⟩, activeEmpty⟩, same⟩ := accepted
  exact ⟨same.symm, publicEmpty, privateEmpty, activeEmpty⟩

theorem runFinished_extends {ctx : EvalContext} {initial final : TypedState}
    {rows : List Row} (accepted : runFinished ctx initial rows = some final) :
    TypedExtends initial final := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨middle, ran, finished⟩
  obtain ⟨same, _, _, _⟩ := finishTyped_exact_tapes finished
  subst final
  exact runTyped_extends ran

theorem runFinished_consumes_tapes {ctx : EvalContext} {initial final : TypedState}
    {rows : List Row} (accepted : runFinished ctx initial rows = some final) :
    final.scalar.publicTape = [] ∧ final.scalar.privateTape = [] ∧
      final.scalar.activeTape = [] := by
  rcases Option.bind_eq_some_iff.mp accepted with ⟨middle, _, finished⟩
  obtain ⟨same, publicEmpty, privateEmpty, activeEmpty⟩ :=
    finishTyped_exact_tapes finished
  subst final
  exact ⟨publicEmpty, privateEmpty, activeEmpty⟩

/-- The current artifact gate combines dispatch coverage with the fixed credit
and seed segments. In particular, a swapped digest limb row at position 90
changes the seed layout. -/
def checkedArtifact (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  checkCoverage bytes && ConfidentialTokenMintNativeCredit.check bytes &&
    ConfidentialTokenMintNativeSeed.check bytes

theorem checkedArtifact_sound {bytes : ArtifactBytes.Bytes}
    (checked : checkedArtifact bytes = .true) :
    ∃ program, decode (ArtifactBytes.tree bytes) = .ok program ∧
      program.rows.length = 317 ∧ coverage program = .true ∧
      CreditLayout program ∧ SeedLayout program ∧
      (program.rows.drop 87).take 4 = typedRows := by
  obtain ⟨both, seedCheck⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨coverageCheck, creditCheck⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨program, decoded, count, covered⟩ := checkCoverage_sound coverageCheck
  obtain ⟨_, other, sameDecode, credit⟩ :=
    ConfidentialTokenMintNativeCredit.check_sound creditCheck
  rw [decoded] at sameDecode
  cases Except.ok.inj sameDecode
  obtain ⟨_, _, seed⟩ :=
    ConfidentialTokenMintNativeSeed.check_sound seedCheck decoded
  exact ⟨program, decoded, count, covered, credit, seed,
    rows_are_typed program credit seed⟩

def runSupplyFrom (s : ScalarState) : Option ScalarState := do
  let final ← runRows s (supplyProgram.instructions.map Row.scalar)
  finish final

/-- Mutation controls run only after checking a freshly emitted 317-row mint
artifact. The execution controls exercise the authenticated supply projection;
the typed-lane control mutates the checked seed layout. -/
def runProjectionControls (zkirPath : System.FilePath) : IO Unit := do
  let bytes := (← IO.FS.readBinFile zkirPath).data.toList
  unless checkedArtifact bytes do
    throw (IO.userError "current mint processor artifact failed coverage and layout")
  let .ok program := decode (ArtifactBytes.tree bytes)
    | throw (IO.userError "mint decode failed after artifact check")
  let raw := ArtifactBytes.tree bytes
  let rootFields ← IO.ofExcept raw.getObj?
  let rows ← IO.ofExcept (NativeRelationJson.arrayField raw "instructions")
  let some originalImpact := rows[305]?
    | throw (IO.userError "missing supply Impact mutation target")
  let impactFieldsObj ← IO.ofExcept originalImpact.getObj?
  let alterGuard (encoded : String) : Lean.Json :=
    .obj (rootFields.insert "instructions" (.arr (rows.set! 305
      (.obj (impactFieldsObj.insert "guard" (.str encoded))))))
  let .ok zeroProgram := decode (alterGuard "0x00")
    | throw (IO.userError "canonical zero Impact failed decoded mint program")
  let some zeroRow := zeroProgram.rows[305]?
    | throw (IO.userError "decoded zero Impact row disappeared")
  match zeroRow with
  | .scalar (.impact (.immediate guard) inputs) =>
    if guard ≠ zero then
      throw (IO.userError "decoded zero Impact guard changed")
    let observedAssignment : Assignment := fun _ => scalar 7
    if impactFields observedAssignment zeroRow ≠ some (List.replicate inputs.length zero) then
      throw (IO.userError "decoded zero Impact padding changed")
    if impactSkip observedAssignment zeroRow ≠ some (some inputs.length) then
      throw (IO.userError "decoded zero Impact skip changed")
  | _ => throw (IO.userError "decoded zero Impact changed instruction kind")
  let .error "Impact literal guard must be zero or one" := decode (alterGuard "0x02") |
    throw (IO.userError "non-Boolean Impact guard decoded")
  let swapped := { program with
    rows := program.rows.set 90 (.bytesIntoNatives "%v11" "%v13" "%v12") }
  if decide (SeedLayout swapped) then
    throw (IO.userError "swapped digest limbs passed the seed layout")
  let old := scalar 7
  let amount := scalar 8
  let tape := suffixTape old amount
  unless (runSupply old amount tape).isSome do
    throw (IO.userError "valid supply projection rejected")
  if (runSupplyFrom { startSupply old amount tape with publicTape := [] }).isSome then
    throw (IO.userError "missing public input tape accepted")
  if (runSupplyFrom { startSupply old amount tape with privateTape := [zero] }).isSome then
    throw (IO.userError "extra private input tape accepted")
  if (runSupply old amount (tape ++ [zero])).isSome then
    throw (IO.userError "extra active tape field accepted")
  if (runSupply old amount (scalar 49 :: tape.drop 1)).isSome then
    throw (IO.userError "changed active Impact group accepted")
  let maxOld := scalar (2 ^ 128 - 1)
  if (runSupply maxOld one (suffixTape maxOld one)).isSome then
    throw (IO.userError "overflowing supply accepted")
  let offBefore := startSupply old amount [scalar 7]
  let offRow : Row := .scalar (.impact (.immediate zero)
    [.reference "%unresolved", .immediate one])
  let .some offAfter := step offBefore offRow
    | throw (IO.userError "inactive scalar Impact rejected unresolved operand")
  unless offAfter.groups == [[zero, zero]] && offAfter.skips == [some 2] &&
      offAfter.activeTape == [scalar 7] do
    throw (IO.userError "inactive scalar Impact padding or skip changed")
  let .some onAfter := step offBefore (.scalar (.impact (.immediate one) [.immediate (scalar 7)]))
    | throw (IO.userError "active scalar Impact rejected its own field")
  unless onAfter.groups == [[scalar 7]] && onAfter.skips == [none] && onAfter.activeTape.isEmpty do
    throw (IO.userError "active scalar Impact kept the inactive skip")
  if (step offBefore (.scalar (.impact (.immediate (scalar 2))
      [.immediate one]))).isSome then
    throw (IO.userError "non-Boolean scalar Impact guard accepted")
  IO.println "mint processor: artifact and mutation controls passed"

/-! `ConfidentialTokenMintProcessorSound.checked_run_satisfies` proves the
whole decoded processor relation after an admitted successful run. The
artifact gate pins selected layouts and dispatch coverage. Rust VM refinement,
source behavior, ledger settlement, and a concrete accepted full run remain
separate obligations. -/

end OpenZeppelinPort.ConfidentialTokenMintProcessorWhole
