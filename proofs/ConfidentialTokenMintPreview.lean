import Noctium.Verification.ImpactPreviewBinding
import proofs.ConfidentialTokenMintCompilerImpact
import proofs.ConfidentialTokenMintPair

/-! Compare the ledger's two-part call preview with the mint processor.
Each pre-preview operation is represented by its native field group. -/
namespace OpenZeppelinPort.ConfidentialTokenMintPreview

open Noctium Noctium.Verification NativeRelation
open ImpactCallPreview ImpactCallStatement ImpactNoopPreview ImpactStatementPayload
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorTranscript

abbrev Groups := List (List Scalar)

/-- Retain active operation boundaries even when a group contains only zeros. -/
def activeGroups : Groups → List (Option Nat) → Groups
  | group :: groups, none :: skips => group :: activeGroups groups skips
  | _ :: groups, some _ :: skips => activeGroups groups skips
  | _, _ => []

private theorem step_shape {a : Assignment} {row : Row} {step : Step}
    (ok : impactStep a row = some (some step)) :
    (∃ fields, step = ⟨fields, fields, none⟩) ∨
    (∃ n, step = ⟨List.replicate n zero, [], some n⟩) := by
  cases row
  case' scalar instruction => cases instruction
  all_goals simp [impactStep] at ok
  all_goals
    split at ok
    · exact Or.inl ⟨_, (Option.some.inj (Option.some.inj ok)).symm⟩
    · split at ok
      · exact Or.inr ⟨_, (Option.some.inj (Option.some.inj ok)).symm⟩
      · contradiction

/-- The same active program supplies the processor tape and, after inserting
the declared skip widths, all of the padded public fields. -/
theorem scan_schedule {a : Assignment} {rows : List Row} {result : Result}
    (scanned : scan a rows = some result) :
    (activeGroups result.groups result.skips).flatten = result.active ∧
    scheduledPayload id (activeGroups result.groups result.skips) result.skips =
      some result.groups.flatten := by
  induction rows generalizing result with
  | nil =>
    simp [scan] at scanned
    subst result
    exact ⟨rfl, rfl⟩
  | cons row rows ih =>
    cases first : impactStep a row with
    | none => simp [scan, first] at scanned
    | some item =>
      cases tail : scan a rows with
      | none => simp [scan, first, tail] at scanned
      | some rest =>
        obtain ⟨tape, fields⟩ := ih tail
        cases item with
        | none =>
          simp [scan, first, tail] at scanned
          subst result
          exact ⟨tape, fields⟩
        | some step =>
          simp [scan, first, tail] at scanned
          subst result
          rcases step_shape first with ⟨values, rfl⟩ | ⟨width, rfl⟩ <;>
            simp [Result.cons, activeGroups, scheduledPayload, tape, fields]

def program (part : Option (Transcript (List Scalar))) : Groups :=
  (part.map Transcript.program).getD []

private theorem merged_length (raw : List (PreviewEntry (List Scalar))) :
    (coalesceNoops raw).length ≤ (rawActivity raw).length := by
  induction raw with
  | nil => exact Nat.le_refl _
  | cons item tail ih =>
    cases item with
    | active op => exact Nat.succ_le_succ ih
    | noop n =>
      have shrink : (coalesceNoops (.noop n :: tail)).length ≤
          (coalesceNoops tail).length + 1 := by
        cases n with
        | zero => exact Nat.le_succ _
        | succ n =>
          simp only [coalesceNoops]
          cases coalesceNoops tail with
          | nil => exact Nat.le_refl _
          | cons head rest =>
            cases head
            · exact Nat.le_refl _
            · exact Nat.le_succ _
      exact Nat.le_trans shrink (Nat.succ_le_succ ih)

private theorem expansion {cost : ImpactPreviewGas.CostModel}
    {before : Option (Transcript (List Scalar))}
    {after : Option (Transcript (PreviewEntry (List Scalar)))} {used : List (Option Nat)}
    (matched : PartMatches cost before after used) :
    ∃ raw, activeProjection raw = program before ∧ rawActivity raw = used ∧
      payload id raw = payload id (partitionEntries after) ∧
      (partitionEntries after).length ≤ used.length := by
  cases before <;> cases after <;> simp only [PartMatches] at matched
  · exact ⟨[], rfl, matched.symm, rfl, Nat.zero_le _⟩
  · obtain ⟨raw, merged, active, markers⟩ := previewProgram_expansion matched.1
    refine ⟨raw, active, markers, ?_, ?_⟩
    · simp [partitionEntries, merged, coalesceNoops_preserves_payload]
    · simpa [partitionEntries, merged, markers] using merged_length raw

private theorem raw_append (left right : List (PreviewEntry (List Scalar))) :
    activeProjection (left ++ right) = activeProjection left ++ activeProjection right ∧
    rawActivity (left ++ right) = rawActivity left ++ rawActivity right ∧
    payload id (left ++ right) = payload id left ++ payload id right := by
  induction left with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons head tail ih =>
    cases head <;> simp [activeProjection, rawActivity, payload, ih.1, ih.2.1, ih.2.2]

/-- Preview inserts and merges Noops independently in each partition. Both
partitions together implement exactly the single ordered mint schedule. -/
theorem preview_payload {cost : ImpactPreviewGas.CostModel}
    {before : CallTranscripts (List Scalar)}
    {after : CallTranscripts (PreviewEntry (List Scalar))}
    {a : Assignment} {rows : List Row} {result : Result}
    (scanned : scan a rows = some result)
    (partitioned : program before.guaranteed ++ program before.fallible =
      activeGroups result.groups result.skips)
    (previewed : previewCall cost before result.skips = some after) :
    payload id (partitionEntries after.guaranteed) ++
      payload id (partitionEntries after.fallible) = result.groups.flatten ∧
    (partitionEntries after.guaranteed).length + (partitionEntries after.fallible).length ≤
      result.skips.length := by
  obtain ⟨_, _, split, left, right, _⟩ := previewCall_sound cost before _ previewed
  obtain ⟨l, la, ls, lp, ll⟩ := expansion left
  obtain ⟨r, ra, rs, rp, rl⟩ := expansion right
  obtain ⟨active, markers, fields⟩ := raw_append l r
  have whole := scheduledPayload_rawActivity id (l ++ r)
  rw [active, la, ra, partitioned, markers, ls, rs, split, fields, lp, rp,
    (scan_schedule scanned).2] at whole
  refine ⟨(Option.some.inj whole).symm, ?_⟩
  rw [← split, List.length_append]
  exact Nat.add_le_add ll rl

open ConfidentialTokenMintInputCompleteness (Inputs Bounds high_exact low_exact amount_exact)
open ConfidentialTokenMintCaller (Request Valid)
open ConfidentialTokenMintPair (Intent agrees)
open ConfidentialTokenMintSupply

/-- The decoded mint call has no return fields. Its transient hash commits
to a nonzero opening followed by the three argument fields, in wire order. -/
def communication (ctx : EvalContext) (opening : Nat) (args : List Scalar) : Option Scalar := do
  guard (0 < opening ∧ opening < Field.modulus)
  let digest ← (ctx.transientHash (opening :: args.map Fin.val)).toOption
  guard (digest < Field.modulus)
  pure (scalar digest)

/-- Reconstruct the caller's claim from the callee's packed arguments.
Private input agreement is explicit. No injectivity of the oracle is used. -/
theorem communication_eq_claim {ctx : EvalContext} {i : Inputs} {intent : Intent}
    {req : Request} {digest : Nat} (bounds : Bounds ctx i)
    (valid : Valid ctx req intent.token.address digest)
    (same : agrees intent req i = Bool.true) (nonzero : intent.opening ≠ 0) :
    communication ctx intent.opening i.arguments = some (scalar digest) ∧
    ConfidentialTokenMintCaller.evaluateClaim ctx
      (ConfidentialTokenMintCaller.bindings req intent.token.address)
      ConfidentialTokenMintCaller.claimEffect =
      .ok ⟨intent.token.address, ConfidentialTokenMintCaller.mintSelector, (scalar digest).val⟩ := by
  simp only [agrees, decide_eq_true_eq] at same
  obtain ⟨_, _, _, _, opening, recipient, amount⟩ := same
  have hashed := valid.hashed
  unfold Request.preimage at hashed
  rw [opening, recipient, amount] at hashed
  change ctx.transientHash [intent.opening, i.high, i.low, i.value] = .ok digest at hashed
  have small := valid.opening
  rw [opening] at small
  constructor
  · simp [communication, guard, Nat.pos_of_ne_zero nonzero, small, Inputs.arguments,
      high_exact bounds, low_exact bounds, amount_exact bounds, hashed,
      Except.toOption, valid.digestRange]
  · rw [show (scalar digest).val = digest from Nat.mod_eq_of_lt valid.digestRange]
    exact ConfidentialTokenMintCaller.claim_prepared valid

/-- Rebuild the complete public vector from the pre-preview call. The
address and entrypoint must identify the mint from the agreed intent. The
runtime supplies cost counters, effects and the serialized parent Pedersen. -/
def statement (ctx : EvalContext) (intent : Intent) (args : List Scalar)
    (cost : ImpactPreviewGas.CostModel) (metadata : ImpactPreviewBinding.Metadata)
    (before : CallTranscripts (List Scalar)) (activity : List (Option Nat)) :
    Option (List Scalar) := do
  guard (metadata.address.data.toList.map UInt8.toNat = intent.token.address)
  guard (metadata.entryPoint = mintEntry.name.toUTF8)
  let commitment ← communication ctx intent.opening args
  let after ← previewCall cost before activity
  let header ← ImpactPreviewBinding.header metadata after commitment
  publicInputs id header after

private theorem preview_admitted {after : CallTranscripts (PreviewEntry (List Scalar))}
    {result : Result}
    (fields : payload id (partitionEntries after.guaranteed) ++
      payload id (partitionEntries after.fallible) = result.groups.flatten)
    (entries : (partitionEntries after.guaranteed).length +
      (partitionEntries after.fallible).length ≤ result.skips.length)
    (width : result.groups.flatten.length = 298) (count : result.skips.length = 75) :
    publicInputsLength id after ≤ maxPublicInputs := by
  have size := congrArg List.length fields
  rw [List.length_append, payload_length_eq_payloadWidth, payload_length_eq_payloadWidth,
    width] at size
  rw [count] at entries
  simp only [publicInputsLength, maxPublicInputs]
  omega

/-- The previewed, coalesced transcript determines the binding, including its
updated gas and program length. Neither header field is a free input. -/
theorem statement_eq {ctx : EvalContext} {intent : Intent} {args : List Scalar}
    {cost : ImpactPreviewGas.CostModel} {metadata : ImpactPreviewBinding.Metadata}
    {before : CallTranscripts (List Scalar)}
    {after : CallTranscripts (PreviewEntry (List Scalar))}
    {serialized : ImpactBindingInput.SerializedInputs} {commitment : Scalar}
    {a : Assignment} {rows : List Row} {result : Result}
    (scanned : scan a rows = some result)
    (width : result.groups.flatten.length = 298) (count : result.skips.length = 75)
    (address : metadata.address.data.toList.map UInt8.toNat = intent.token.address)
    (name : metadata.entryPoint = mintEntry.name.toUTF8)
    (committed : communication ctx intent.opening args = some commitment)
    (partitioned : program before.guaranteed ++ program before.fallible =
      activeGroups result.groups result.skips)
    (previewed : previewCall cost before result.skips = some after)
    (encoded : ImpactPreviewBinding.serialize metadata after = some serialized) :
    statement ctx intent args cost metadata before result.skips =
      some (publicFields (ImpactBindingInput.bindingInput serialized) commitment result) := by
  obtain ⟨fields, entries⟩ := preview_payload scanned partitioned previewed
  have admitted := preview_admitted fields entries width count
  simp [statement, guard, address, name, committed, previewed, ImpactPreviewBinding.header,
    encoded, publicInputs, admitted, Header.ofBindingInput, publicFields, ← fields]

open ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintComparison (Files)
open ConfidentialTokenMintImpactMachine (Ledger execute encode)
open ConfidentialTokenMintPlanEvaluation (trace)
open ConfidentialTokenMintRustImpactRefinement (rustImpactRows)
open ConfidentialTokenMintRustImpactCompleteness (initial mint_impact_complete)
open ConfidentialTokenMintTranscript (instantiateTranscript)
open ConfidentialTokenMintNativeMemo (readOutputs)

/-- One source execution supplies the comparison build's assignment, ledger
transition and processor tape. Every valid runtime partition of those active
groups yields the same 300 fields as the modeled Impact processor initialized
with the recomputed binding and the evaluated caller claim. Native metadata,
the field encoding of each active operation and the crypto oracles are trusted.
No execution of the remaining Rust instructions or proof verification is assumed. -/
theorem source_preview_complete
    {baseline optimized : Files}
    (comparison : ConfidentialTokenMintComparison.check baseline optimized = Bool.true)
    (verified : ConfidentialTokenMintSoundness.check
      baseline.relation.toList baseline.impact.toList = Bool.true)
    (coverage : ConfidentialTokenMintProcessorTyped.checkCoverage
      optimized.relation.toList = Bool.true)
    {ctx : EvalContext} (laws : ConfidentialTokenMintOracles.Laws ctx)
    (hash : Hash) (i : Inputs) (outputs : EvalEnv)
    {state next : LedgerState} {ms : Option (List (List Value))} {old : Option Nat}
    (history : MintHistory state i.recipient ms old)
    (room : (ms.getD []).length < 2 ^ 64 - 1)
    {supply : Scalar}
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply.val))
    (supplyBound : supply.val ≤ uint128Max)
    {before : Ledger} (encoded : encode state = some before)
    (success : mintEntry.run ctx i.source state = .ok (outputs, next))
    {intent : Intent} {req : Request} {digest : Nat}
    (valid : Valid ctx req intent.token.address digest)
    (same : agrees intent req i = Bool.true) (nonzero : intent.opening ≠ 0) :
    ∃ p plan after w, ∃ result : Result, ∃ ops,
      decode (ArtifactBytes.tree optimized.relation.toList) = .ok p ∧
      ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree optimized.impact.toList) =
        .ok plan ∧
      encode next = some after ∧
      Satisfies ctx hash p w i.arguments (i.streams w) result.groups ∧
      readOutputs result.groups = some outputs ∧
      instantiateTranscript ctx plan i.arguments (i.streams w) result.groups = some ops ∧
      execute before ops = some ⟨after, (trace w.native).reads⟩ ∧
      scan w.native p.rows = some result ∧
      (activeGroups result.groups result.skips).flatten = result.active ∧
      communication ctx intent.opening i.arguments = some (scalar digest) ∧
      ConfidentialTokenMintCaller.evaluateClaim ctx
        (ConfidentialTokenMintCaller.bindings req intent.token.address)
        ConfidentialTokenMintCaller.claimEffect =
        .ok ⟨intent.token.address, ConfidentialTokenMintCaller.mintSelector, (scalar digest).val⟩ ∧
      ∀ (cost : ImpactPreviewGas.CostModel) (metadata : ImpactPreviewBinding.Metadata)
        (call : CallTranscripts (List Scalar)) preview serialized,
        metadata.address.data.toList.map UInt8.toNat = intent.token.address →
        metadata.entryPoint = mintEntry.name.toUTF8 →
        program call.guaranteed ++ program call.fallible =
          activeGroups result.groups result.skips →
        previewCall cost call result.skips = some preview →
        ImpactPreviewBinding.serialize metadata preview = some serialized →
        ∃ final,
          rustImpactRows (initial w.native
            ⟨ImpactBindingInput.bindingInput serialized, scalar digest, result.active⟩)
            p.rows = some final ∧
          final.cursor = result.active.length ∧ final.piSkips = result.skips ∧
          final.pis = publicFields (ImpactBindingInput.bindingInput serialized)
            (scalar digest) result ∧
          statement ctx intent i.arguments cost metadata call result.skips = some final.pis ∧
          p.rows.length = 317 ∧ final.pis.length = 300 ∧ final.piSkips.length = 75 := by
  obtain ⟨_, circuit, _⟩ := mint_run_steps ctx _ state outputs next success
  have bounds := ConfidentialTokenMintInputCompleteness.bounds laws.modulus
    (ConfidentialTokenMintInputCompleteness.of_run circuit)
  obtain ⟨committed, claim⟩ := communication_eq_claim bounds valid same nonzero
  obtain ⟨_, _, _, _, _, _, eq⟩ := ConfidentialTokenMintComparison.check_sound comparison
  rw [eq] at verified
  have gates := verified
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at gates
  obtain ⟨⟨⟨reads, _⟩, _⟩, guards⟩ := gates
  have planCheck := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp reads).1).1).2
  obtain ⟨parsed, parsedPlan, planDecoded, _, p, decoded, _⟩ :=
    ConfidentialTokenMintNativeReads.check_sound reads
  obtain ⟨after, post, w, groups, ops, sat, _, _, reported, transcript, machine⟩ :=
    ConfidentialTokenMintPreservation.source_execution verified
      (by rw [parsed]; exact decoded)
      (by rw [parsedPlan]; exact planDecoded)
      laws hash i outputs history room supplyCell supplyBound encoded success
  obtain ⟨result, scanned, emitted, active, skips⟩ := checked_groups sat
  subst groups
  refine ⟨p, _, after, w, result, ops, decoded, planDecoded, post, sat,
    reported, transcript, machine, scanned, (scan_schedule scanned).1, committed, claim, ?_⟩
  intro cost metadata call preview serialized address name partitioned previewed serializedOk
  obtain ⟨final, _, run, _, _, exhausted, _, rows, fields, positions, width, count⟩ :=
    mint_impact_complete reads guards planCheck decoded planDecoded coverage sat
      ⟨ImpactBindingInput.bindingInput serialized, scalar digest, result.active⟩ active
  have schedule := positions.trans skips.symm
  refine ⟨final, run, exhausted, schedule, fields, ?_, rows, width, count⟩
  have payloadWidth : result.groups.flatten.length = 298 := by
    rw [fields, List.length_append, List.length_cons, List.length_cons, List.length_nil] at width
    omega
  rw [fields]
  exact statement_eq scanned payloadWidth (schedule ▸ count) address name committed
    partitioned previewed serializedOk

end OpenZeppelinPort.ConfidentialTokenMintPreview
