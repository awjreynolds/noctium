import proofs.ConfidentialTokenMintFailureRelease
import proofs.ConfidentialTokenMintRustImpactCompleteness

/-! The accepted mint channel below covers the public success bit and the two
membership-presence releases from the production mint entry. It binds those
releases to the padded fields accepted by the checked preimage and emitted by
the modeled Rust Impact run. It excludes refusal text, timing, fees, proof
metadata, unrelated public inputs, host/provider traffic and ledger finality.
The source failure model separately shows that a private amount can change
the authorized success bit through overflow. -/

namespace OpenZeppelinPort.ConfidentialTokenMintNativeRelease

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintSupply (MintHistory mintEntry uint128Max)
open ConfidentialTokenMintProcessorTranscript
open ConfidentialTokenMintProcessorScalar (ScalarState)
open ConfidentialTokenMintRustImpactRefinement
open ConfidentialTokenMintRelease
open ConfidentialTokenMintRunExamples

abbrev Groups := ConfidentialTokenMintImpactGroups.Groups

deriving instance DecidableEq for ConfidentialTokenMintRelease.Release

def splitGroupsByWidths : List Nat → List Scalar → Option Groups
  | [], [] => some []
  | [], _ :: _ => none
  | width :: widths, fields =>
    if fields.length < width then none
    else do
      let rest ← splitGroupsByWidths widths (fields.drop width)
      pure (fields.take width :: rest)

theorem splitGroupsByWidths_flatten (groups : Groups) (widths : List Nat)
    (shape : groups.map List.length = widths) :
    splitGroupsByWidths widths groups.flatten = some groups := by
  induction groups generalizing widths with
  | nil =>
    cases widths with
    | nil => rfl
    | cons width widths => simp at shape
  | cons group rest ih =>
    cases widths with
    | nil => simp at shape
    | cons width widths =>
      rw [List.flatten_cons]
      simp only [List.map_cons, List.cons.injEq] at shape
      obtain ⟨widthEq, restShape⟩ := shape
      subst width
      have lengthBound : group.length ≤ (group ++ rest.flatten).length := by simp
      have takeAppend : (group ++ rest.flatten).take group.length = group := by simp
      have dropAppend : (group ++ rest.flatten).drop group.length = rest.flatten := by simp
      rw [splitGroupsByWidths.eq_3]
      simp [takeAppend, dropAppend, ih widths restShape]

example : splitGroupsByWidths [2, 1] [one, zero, scalar 7] =
    some [[one, zero], [scalar 7]] := by decide

example : splitGroupsByWidths [2, 1] [one, zero] = none := by decide

example : splitGroupsByWidths [2, 1] [one, zero, scalar 7, scalar 8] = none := by decide

example : splitGroupsByWidths [2, 1] [zero, one, scalar 7] =
    some [[zero, one], [scalar 7]] ∧
    splitGroupsByWidths [2, 1] [one, zero, scalar 7] ≠
      splitGroupsByWidths [2, 1] [zero, one, scalar 7] := by decide

def mintOutputWidths : List Nat :=
  ConfidentialTokenMintImpactGroups.planWidths ConfidentialTokenMintImpactPlan.expected

def releaseFromPublicFields (fields : List Scalar) : Option Release :=
  match fields with
  | _binding :: _commitment :: padded => do
    let groups ← splitGroupsByWidths mintOutputWidths padded
    recover (ConfidentialTokenMintRelease.observe groups)
  | _ => none

theorem releaseFromPublicFields_flatten (binding commitment : Scalar) (groups : Groups)
    (shape : groups.map List.length = mintOutputWidths) :
    releaseFromPublicFields ([binding, commitment] ++ groups.flatten) =
      recover (ConfidentialTokenMintRelease.observe groups) := by
  simp [releaseFromPublicFields, splitGroupsByWidths_flatten groups mintOutputWidths shape]

private def zeroGroups (widths : List Nat) : Groups :=
  widths.map fun width => List.replicate width zero

private def controlAddress : List Nat := 9 :: List.replicate 31 0

private def controlRelease : Release := ⟨controlAddress, Bool.false, Bool.false⟩

private def controlPrefix : Groups := zeroGroups (mintOutputWidths.take 28)

private def controlMiddle : Groups := ConfidentialTokenMintRelease.allowed controlRelease

private def controlSuffix : Groups := zeroGroups (mintOutputWidths.drop 46)

private def controlGroups : Groups :=
  controlPrefix ++ controlMiddle ++ controlSuffix

private def controlOutput : List Scalar := [zero, one] ++ controlGroups.flatten

private def replaceGroupHead : Groups → Nat → Scalar → Groups
  | [], _, _ => []
  | group :: rest, 0, value =>
    match group with
    | [] => [] :: rest
    | _ :: tail => (value :: tail) :: rest
  | group :: rest, index + 1, value => group :: replaceGroupHead rest index value

private def changedMemoMiddle : Groups := replaceGroupHead controlMiddle 5 zero

private def changedMemoGroups : Groups := controlPrefix ++ changedMemoMiddle ++ controlSuffix

private def changedMemoOutput : List Scalar := [zero, one] ++ changedMemoGroups.flatten

private theorem controlGroupsHaveWidths : controlGroups.map List.length = mintOutputWidths := by
  decide +kernel

private theorem changedMemoGroupsHaveWidths :
    changedMemoGroups.map List.length = mintOutputWidths := by
  decide +kernel

private theorem controlAddressValid : ValidDigest controlAddress := by
  decide +kernel

private theorem controlPrefixLength : controlPrefix.length = 28 := by
  have widthsLong : 28 ≤ mintOutputWidths.length := by decide +kernel
  simp [controlPrefix, zeroGroups, widthsLong]

private theorem controlMiddleLength : controlMiddle.length = 18 := by
  decide +kernel

private theorem changedMemoMiddleLength : changedMemoMiddle.length = 18 := by
  decide +kernel

private theorem controlView : ConfidentialTokenMintRelease.observe controlGroups = controlMiddle := by
  have dropPrefix : (controlPrefix ++ (controlMiddle ++ controlSuffix)).drop 28 =
      controlMiddle ++ controlSuffix := by
    rw [List.drop_append_of_le_length (l₁ := controlPrefix)
      (l₂ := controlMiddle ++ controlSuffix) (i := 28)
      (by rw [controlPrefixLength]; exact Nat.le_refl _)]
    rw [← controlPrefixLength, List.drop_length, List.nil_append]
  have takeMiddle : (controlMiddle ++ controlSuffix).take 18 = controlMiddle := by
    rw [List.take_append_of_le_length (l₁ := controlMiddle)
      (l₂ := controlSuffix) (i := 18)
      (by rw [controlMiddleLength]; exact Nat.le_refl _)]
    rw [← controlMiddleLength, List.take_length]
  unfold ConfidentialTokenMintRelease.observe controlGroups
  rw [List.append_assoc, dropPrefix, takeMiddle]

private theorem changedMemoView :
    ConfidentialTokenMintRelease.observe changedMemoGroups = changedMemoMiddle := by
  have dropPrefix : (controlPrefix ++ (changedMemoMiddle ++ controlSuffix)).drop 28 =
      changedMemoMiddle ++ controlSuffix := by
    rw [List.drop_append_of_le_length (l₁ := controlPrefix)
      (l₂ := changedMemoMiddle ++ controlSuffix) (i := 28)
      (by rw [controlPrefixLength]; exact Nat.le_refl _)]
    rw [← controlPrefixLength, List.drop_length, List.nil_append]
  have takeMiddle : (changedMemoMiddle ++ controlSuffix).take 18 = changedMemoMiddle := by
    rw [List.take_append_of_le_length (l₁ := changedMemoMiddle)
      (l₂ := controlSuffix) (i := 18)
      (by rw [changedMemoMiddleLength]; exact Nat.le_refl _)]
    rw [← changedMemoMiddleLength, List.take_length]
  unfold ConfidentialTokenMintRelease.observe changedMemoGroups
  rw [List.append_assoc, dropPrefix, takeMiddle]

theorem controlOutput_decodes_policy :
    releaseFromPublicFields controlOutput = some controlRelease := by
  rw [show controlOutput = [zero, one] ++ controlGroups.flatten from rfl]
  rw [releaseFromPublicFields_flatten zero one controlGroups controlGroupsHaveWidths]
  rw [controlView]
  exact ConfidentialTokenMintRelease.recover_release controlRelease controlAddressValid

theorem public_presence_field_mutation_changes_policy :
    releaseFromPublicFields controlOutput = some controlRelease ∧
    releaseFromPublicFields changedMemoOutput =
      some { controlRelease with hasMemos := Bool.true } := by
  refine ⟨controlOutput_decodes_policy, ?_⟩
  have recovered :
      recover (ConfidentialTokenMintRelease.observe changedMemoGroups) =
        some { controlRelease with hasMemos := Bool.true } := by
    rw [changedMemoView]
    decide +kernel
  rw [show changedMemoOutput = [zero, one] ++ changedMemoGroups.flatten from rfl]
  rw [releaseFromPublicFields_flatten zero one changedMemoGroups changedMemoGroupsHaveWidths]
  exact recovered

example : releaseFromPublicFields (controlOutput.dropLast) = none := by decide +kernel

example : releaseFromPublicFields (controlOutput ++ [scalar 7]) = none := by decide +kernel

private def swapFirstTwo (fields : List Scalar) : List Scalar :=
  match fields with
  | first :: second :: rest => second :: first :: rest
  | _ => fields

example :
    splitGroupsByWidths [2, 1] [one, zero, scalar 7] =
      some [[one, zero], [scalar 7]] ∧
    splitGroupsByWidths [2, 1] [zero, one, scalar 7] =
      some [[zero, one], [scalar 7]] ∧
    splitGroupsByWidths [2, 1] (swapFirstTwo [one, zero, scalar 7]) ≠
      splitGroupsByWidths [2, 1] [one, zero, scalar 7] := by decide

structure NativeTrace where
  state : LedgerState
  address : List Nat
  groups : Groups
  zkir : ArtifactBytes.Bytes
  impact : ArtifactBytes.Bytes
  program : ConfidentialTokenMintRelation.MintProgram
  ctx : EvalContext
  hash : Hash
  w : Witness
  args : List Scalar
  streams : InputStreams
  memoHistory : Option (List (List Value))
  epochHistory : Option Nat
  verified : ConfidentialTokenMintSoundness.check zkir impact = Bool.true
  decoded : ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir) = .ok program
  sat : Satisfies ctx hash program w args streams groups
  matched : ConfidentialTokenMintCompleteness.Matched state w memoHistory epochHistory
  recipient : address = ConfidentialTokenMintNativeReads.recipient w.native
  digestValid : ValidDigest address
  history : MintHistory state address memoHistory epochHistory
  typedCoverage : ConfidentialTokenMintProcessorTyped.checkCoverage zkir = Bool.true
  preimage : Preimage
  activeInputs : preimage.activeTranscript =
    program.rows.flatMap (activeFields w.native)
  checkedOutput : List Scalar × List (Option Nat)
  checkedPreimage : checkPreimage w.native program.rows preimage = some checkedOutput
  rustStart : RustImpactState
  rustFinal : RustImpactState
  scalarStart : ScalarState
  related : Related [preimage.binding, preimage.communicationCommitment] rustStart scalarStart
  scalarGroupsEmpty : scalarStart.groups = []
  scalarSkipsEmpty : scalarStart.skips = []
  rustMemory : rustStart.memory = fun name => some (w.native name)
  cursorZero : rustStart.cursor = 0
  transcript : rustStart.transcript = preimage.activeTranscript
  rustAccepted : rustImpactRows rustStart program.rows = some rustFinal

def observeAccepted (trace : NativeTrace) : _root_.Bool × Option Release :=
  (_root_.Bool.true, releaseFromPublicFields trace.rustFinal.pis)

def HasSourceSuccess (trace : NativeTrace) : Prop :=
  ∃ env outputs next,
    mintEntry.run trace.ctx env trace.state = .ok (outputs, next)

private theorem artifactChecks (trace : NativeTrace) :
    ConfidentialTokenMintNativeReads.check trace.zkir trace.impact = Bool.true ∧
    ConfidentialTokenMintNativeGuards.check trace.zkir = Bool.true ∧
    ConfidentialTokenMintImpactPlan.check trace.impact = Bool.true ∧
    ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree trace.impact) =
      .ok ConfidentialTokenMintImpactPlan.expected := by
  have parts := trace.verified
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨reads, _⟩, _⟩, guards⟩ := parts
  have readParts := reads
  simp only [ConfidentialTokenMintNativeReads.check, Bool.and_eq_true] at readParts
  obtain ⟨⟨⟨_, plan⟩, _⟩, _⟩ := readParts
  exact ⟨reads, guards, plan,
    (ConfidentialTokenMintImpactPlan.check_sound plan).2⟩

private theorem parsedProgram (trace : NativeTrace) :
    (ArtifactBytes.parse trace.zkir).bind ConfidentialTokenMintRelation.decode = .ok trace.program := by
  obtain ⟨reads, _, _, _⟩ := artifactChecks trace
  rw [(ConfidentialTokenMintNativeReads.check_sound reads).1]
  simp [Except.bind, trace.decoded]

theorem source_success (trace : NativeTrace) : HasSourceSuccess trace := by
  obtain ⟨env, outputs, next, _, _, successful, _, _, _⟩ :=
    ConfidentialTokenMintSoundness.native_to_source trace.verified (parsedProgram trace)
      trace.sat trace.matched.account trace.matched.supplyCell
  exact ⟨env, outputs, next, successful⟩

theorem success_signal_is_authorized (trace : NativeTrace) :
    (observeAccepted trace).1 = _root_.Bool.true ∧ HasSourceSuccess trace := by
  exact ⟨rfl, source_success trace⟩

theorem checked_fields_exact (trace : NativeTrace) :
    trace.rustFinal.pis = trace.checkedOutput.1 ∧
    trace.rustFinal.piSkips = trace.checkedOutput.2 ∧
    trace.checkedOutput.1 =
      [trace.preimage.binding, trace.preimage.communicationCommitment] ++ trace.groups.flatten ∧
    trace.groups.map List.length = mintOutputWidths ∧
    trace.groups.length = 75 := by
  obtain ⟨reads, guards, planCheck, planDecoded⟩ := artifactChecks trace
  obtain ⟨result, preimageAccepted, groupsEq, groupsLength, active, skips,
      skipsLength, _⟩ := ConfidentialTokenMintProcessorTranscript.checked_statement
    reads guards planCheck trace.decoded planDecoded trace.sat trace.preimage
    trace.preimage.binding trace.preimage.communicationCommitment rfl rfl
    trace.activeInputs
  have expectedOutput :
      trace.checkedOutput =
        (ConfidentialTokenMintProcessorTranscript.publicFields
          trace.preimage.binding trace.preimage.communicationCommitment result,
         result.skips) := by
    exact (Option.some.inj (preimageAccepted.symm.trans trace.checkedPreimage)).symm
  have native := ConfidentialTokenMintRustImpactRefinement.rustImpactRows_refines_mint_checked_output
    trace.decoded trace.typedCoverage trace.related trace.scalarGroupsEmpty
    trace.scalarSkipsEmpty trace.rustMemory trace.cursorZero trace.transcript
    trace.checkedPreimage trace.rustAccepted
  obtain ⟨_, _, _, _, _, groupsCount, _, exactPis, exactSkips⟩ := native
  have projected := ConfidentialTokenMintGroupAgreement.checked_project
    reads guards trace.decoded planDecoded trace.sat
  have shape := ConfidentialTokenMintImpactGroups.checked_shape planCheck planDecoded projected
  refine ⟨exactPis, exactSkips, ?_, ?_, ?_⟩
  · rw [expectedOutput]
    simp [ConfidentialTokenMintProcessorTranscript.publicFields, groupsEq]
  · simpa [mintOutputWidths] using shape.1
  · simpa [groupsEq] using groupsLength

theorem source_policy_exact (trace : NativeTrace) :
    ConfidentialTokenMintRelease.observe trace.groups =
      ConfidentialTokenMintRelease.allowed
        (ConfidentialTokenMintRelease.release trace.state trace.address) ∧
    recover (ConfidentialTokenMintRelease.observe trace.groups) =
      some (ConfidentialTokenMintRelease.release trace.state trace.address) := by
  have admitted : ConfidentialTokenMintRelease.Admitted trace.state trace.address trace.groups :=
    ⟨trace.zkir, trace.impact, trace.program, trace.ctx, trace.hash, trace.w,
      trace.args, trace.streams, trace.memoHistory, trace.epochHistory,
      trace.verified, parsedProgram trace, trace.sat, trace.matched, trace.recipient⟩
  exact ConfidentialTokenMintRelease.exact_view admitted

theorem decoded_native_groups_exact (trace : NativeTrace) :
    splitGroupsByWidths mintOutputWidths (trace.rustFinal.pis.drop 2) = some trace.groups := by
  have fields := checked_fields_exact trace
  have serialized : trace.rustFinal.pis.drop 2 = trace.groups.flatten := by
    rw [fields.1, fields.2.2.1]
    simp
  rw [serialized]
  exact splitGroupsByWidths_flatten trace.groups mintOutputWidths fields.2.2.2.1

private theorem public_fields_decode_to_source_groups (trace : NativeTrace) :
    splitGroupsByWidths mintOutputWidths
      (([trace.preimage.binding, trace.preimage.communicationCommitment] ++
        trace.groups.flatten).drop 2) = some trace.groups := by
  have exactOutput := decoded_native_groups_exact trace
  have fields := checked_fields_exact trace
  rw [show trace.rustFinal.pis =
    [trace.preimage.binding, trace.preimage.communicationCommitment] ++ trace.groups.flatten
      from fields.1.trans fields.2.2.1] at exactOutput
  simpa using exactOutput

private theorem public_fields_release_exact (trace : NativeTrace) :
    releaseFromPublicFields trace.rustFinal.pis =
      recover (ConfidentialTokenMintRelease.observe trace.groups) := by
  have fields := checked_fields_exact trace
  rw [show trace.rustFinal.pis =
    [trace.preimage.binding, trace.preimage.communicationCommitment] ++ trace.groups.flatten
      from fields.1.trans fields.2.2.1]
  change (splitGroupsByWidths mintOutputWidths
    (([trace.preimage.binding, trace.preimage.communicationCommitment] ++
      trace.groups.flatten).drop 2)).bind
      (fun groups => recover (ConfidentialTokenMintRelease.observe groups)) = _
  rw [public_fields_decode_to_source_groups trace]
  rfl

theorem accepted_observe_exact (trace : NativeTrace) :
    observeAccepted trace =
      (_root_.Bool.true,
        some (ConfidentialTokenMintRelease.release trace.state trace.address)) := by
  change (_root_.Bool.true, releaseFromPublicFields trace.rustFinal.pis) = _
  rw [public_fields_release_exact]
  exact congrArg (Prod.mk _root_.Bool.true) (source_policy_exact trace).2

/-- Construct the accepted observer from matched ledger reads and a satisfying
assignment. The supplied tape carries only active fields and two external
headers. Neither a processor result nor a successful run is a premise. -/
theorem matched_observer_complete
    {zkir impact : ArtifactBytes.Bytes} {program : ConfidentialTokenMintRelation.MintProgram}
    {ctx : EvalContext} {hash : Hash} {w : Witness} {args : List Scalar}
    {streams : InputStreams} {groups : Groups} {state : LedgerState}
    {ms : Option (List (List Value))} {old : Option Nat}
    (verified : ConfidentialTokenMintSoundness.check zkir impact = Bool.true)
    (decoded : ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir) = .ok program)
    (coverage : ConfidentialTokenMintProcessorTyped.checkCoverage zkir = Bool.true)
    (sat : Satisfies ctx hash program w args streams groups)
    (matched : ConfidentialTokenMintCompleteness.Matched state w ms old)
    (p : Preimage)
    (active : p.activeTranscript = program.rows.flatMap (activeFields w.native)) :
    ∃ t : NativeTrace, t.state = state ∧
      t.address = ConfidentialTokenMintNativeReads.recipient w.native ∧
      t.zkir = zkir ∧ t.impact = impact ∧ t.program = program ∧ t.ctx = ctx ∧
      t.hash = hash ∧ t.w = w ∧ t.args = args ∧ t.streams = streams ∧
      t.groups = groups ∧ t.preimage = p ∧
      t.rustFinal.cursor = p.activeTranscript.length ∧
      observeAccepted t = (_root_.Bool.true, some (ConfidentialTokenMintRelease.release
        state (ConfidentialTokenMintNativeReads.recipient w.native))) := by
  have parts := verified
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨reads, _⟩, _⟩, guards⟩ := parts
  have readParts := reads
  simp only [ConfidentialTokenMintNativeReads.check, Bool.and_eq_true] at readParts
  obtain ⟨⟨⟨_, plan⟩, _⟩, _⟩ := readParts
  have planDecoded := (ConfidentialTokenMintImpactPlan.check_sound plan).2
  obtain ⟨result, checked, _⟩ := checked_statement reads guards plan decoded planDecoded
    sat p p.binding p.communicationCommitment rfl rfl active
  obtain ⟨final, _, run, _, _, exhausted, _⟩ :=
    ConfidentialTokenMintRustImpactCompleteness.mint_impact_complete
      reads guards plan decoded planDecoded coverage sat p active
  let t : NativeTrace := {
    state, address := ConfidentialTokenMintNativeReads.recipient w.native
    groups, zkir, impact, program, ctx, hash, w, args, streams
    memoHistory := ms, epochHistory := old, verified, decoded, sat, matched
    recipient := rfl
    digestValid := ConfidentialTokenMintNativeReads.recipient_valid
      (ConfidentialTokenMintNativeGuards.check_sound guards decoded).2.1 sat
    history := matched.account.history
    typedCoverage := coverage, preimage := p, activeInputs := active
    checkedOutput := (publicFields p.binding p.communicationCommitment result, result.skips)
    checkedPreimage := checked
    rustStart := ConfidentialTokenMintRustImpactCompleteness.initial w.native p
    rustFinal := final
    scalarStart := ConfidentialTokenMintRustImpactCompleteness.initialScalar w.native p
    related := ⟨rfl, rfl, rfl, rfl, Nat.zero_le _⟩
    scalarGroupsEmpty := rfl, scalarSkipsEmpty := rfl, rustMemory := rfl
    cursorZero := rfl, transcript := rfl, rustAccepted := run }
  exact ⟨t, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    exhausted, accepted_observe_exact t⟩

/-- Two accepted runs expose the same decision and recipient-presence fields
whenever those authorized source values agree. The theorem does not assume
equality of the native observers or of their private witness data. -/
theorem two_run {left right : NativeTrace}
    (sameRelease :
      ConfidentialTokenMintRelease.release left.state left.address =
      ConfidentialTokenMintRelease.release right.state right.address) :
    observeAccepted left = observeAccepted right := by
  rw [accepted_observe_exact left, accepted_observe_exact right, sameRelease]

theorem two_run_iff {left right : NativeTrace} :
    observeAccepted left = observeAccepted right ↔
      ConfidentialTokenMintRelease.release left.state left.address =
      ConfidentialTokenMintRelease.release right.state right.address := by
  rw [accepted_observe_exact left, accepted_observe_exact right]
  simp

theorem changed_authorized_release_rejected {left right : NativeTrace}
    (different :
      ConfidentialTokenMintRelease.release left.state left.address ≠
      ConfidentialTokenMintRelease.release right.state right.address) :
    observeAccepted left ≠ observeAccepted right := by
  intro same
  exact different (two_run_iff.mp same)

private def withoutValue (env : EvalEnv) : EvalEnv :=
  env.filter fun (name, _) => name != "value"

private def withValue (amount : Nat) : EvalEnv :=
  (inputs 6 1).map fun (name, value) =>
    if name == "value" then (name, Value.uint uint128Max amount) else (name, value)

private def capAttempt : ConfidentialTokenMintFailureRelease.Attempt :=
  ⟨testContext, inputs 6 1, initial (uint128Max - 1)⟩

private def doubledAttempt : ConfidentialTokenMintFailureRelease.Attempt :=
  { capAttempt with env := withValue 2 }

private theorem capAttemptAccepted :
    ConfidentialTokenMintFailureRelease.decision capAttempt = _root_.Bool.true := by
  change (mintEntry.run testContext (inputs 6 1) (initial (uint128Max - 1))).isOk = _
  rw [mint_run_at_cap]
  rfl

private theorem doubledAttemptRejected :
    ConfidentialTokenMintFailureRelease.decision doubledAttempt = _root_.Bool.false := by
  change (mintEntry.run testContext (withValue 2) (initial (uint128Max - 1))).isOk = _
  have run : mintEntry.run testContext (withValue 2) (initial (uint128Max - 1)) =
      .error "scalar conversion exceeds unsigned bound" := by
    with_unfolding_all rfl
  rw [run]
  rfl

/-- The public success bit is an authorized release. Holding the entire
entering state and every other source input fixed, changing only private
`value` from 1 to 2 at the supply cap changes success into overflow refusal. -/
theorem private_value_overflow_changes_success_signal :
    withoutValue capAttempt.env = withoutValue doubledAttempt.env ∧
    capAttempt.state = doubledAttempt.state ∧
    ConfidentialTokenMintFailureRelease.recipient capAttempt =
      ConfidentialTokenMintFailureRelease.recipient doubledAttempt ∧
    ConfidentialTokenMintFailureRelease.observe capAttempt ≠
      ConfidentialTokenMintFailureRelease.observe doubledAttempt := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro equal
  have bits := congrArg Prod.fst equal
  simp [ConfidentialTokenMintFailureRelease.observe, capAttemptAccepted,
    doubledAttemptRejected] at bits

end OpenZeppelinPort.ConfidentialTokenMintNativeRelease
