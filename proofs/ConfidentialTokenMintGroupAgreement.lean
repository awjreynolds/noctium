import proofs.ConfidentialTokenMintPlanEvaluation

namespace OpenZeppelinPort.ConfidentialTokenMintGroupAgreement

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintNativeMeaning ConfidentialTokenMintRelation
open ConfidentialTokenMintImpactExecution ConfidentialTokenMintImpactGroups
open ConfidentialTokenMintImpactPlan (Plan Scheduled operations expected)
open ConfidentialTokenMintPlanEvaluation (scheduledOps actualOps memos epochs)
open ConfidentialTokenMintNativeGuards (GuardLayout guard_facts expectedRows)
open ConfidentialTokenMintNativeReads (recipient environment)
open ConfidentialTokenMintNativeMemo (pack_le impact_count)
open ConfidentialTokenMintNativeSupply (supplyProgram)
open ConfidentialTokenMintTranscript (results)

variable {ctx : EvalContext} {hash : Hash} {p : MintProgram} {w : Witness}
    {args : List Scalar} {streams : InputStreams} {groups : Groups}
    {zkir impact : ArtifactBytes.Bytes} {plan : Plan}

private def grouped (steps : List Scheduled) (ops : List (List Concrete)) : Groups :=
  (List.zipWith padded steps ops).flatten

private theorem projected_rows (ctx : EvalContext) (env : EvalEnv)
    {steps : List Scheduled} {ops : List (List Concrete)}
    (evaluated : steps.mapM (evaluateScheduled ctx env) = some ops) :
    projectRows ctx env steps = some (ops.flatten, grouped steps ops) := by
  induction steps generalizing ops with
  | nil =>
    simp at evaluated
    subst ops
    rfl
  | cons step steps ih =>
    rw [List.mapM_cons] at evaluated
    cases head : evaluateScheduled ctx env step <;> rw [head] at evaluated
    · contradiction
    cases tail : steps.mapM (evaluateScheduled ctx env) <;> rw [tail] at evaluated
    · contradiction
    cases evaluated
    rw [projectRows, head, ih tail]
    rfl

private def nativeGroups (a : Assignment) :=
  expectedRows.filterMap (impactFields a) ++ supplyProgram.groups a

private theorem native_groups (layout : Layout p) (guards : GuardLayout p)
    (sat : Satisfies ctx hash p w args streams groups) : nativeGroups w.native = groups := by
  have count := layout.2.2.2.2.1
  have width : expectedRows.countP isImpact = 69 := by decide +kernel
  have splitRows : p.rows.take 305 = p.rows.take 189 ++ expectedRows := by
    rw [← guards.2.2]
    exact List.take_add (i := 189) (j := 116)
  rw [splitRows, List.countP_append, width] at count
  have earlier : (p.rows.take 189).filterMap (impactFields w.native) = [] :=
    List.length_eq_zero_iff.mp (by rw [impact_count]; omega)
  have full := sat.impacts
  rw [← List.take_append_drop 305 p.rows, splitRows, List.filterMap_append, List.filterMap_append,
    earlier, List.nil_append, layout.2.2.2.2.2] at full
  exact full

private theorem scalar_val (x : Scalar) : scalar x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

private theorem recipient_fields (layout : Layout p) (sat : Satisfies ctx hash p w args streams groups) :
    bytesFields (recipient w.native) =
      [one, scalar 32, w.native "%input_recipient_call_chunk_0",
        w.native "%input_recipient_call_chunk_1"] := by
  obtain ⟨_, small, _⟩ := typed_inputs layout sat
  obtain ⟨value, size⟩ := pack_le _ 31 small
  simp only [bytesFields, recipient, List.drop_left' size, List.take_left' size, value,
    NativeRelationJson.littleEndianValue, Nat.mul_zero, Nat.add_zero, scalar_val]

private theorem selected (guard : GuardLayout p) (sat : Satisfies ctx hash p w args streams groups)
    (idx : Nat) (name : String) (yes : Operand) (dst : String)
    (atRow : expectedRows[idx]? = some (.scalar (.select (.reference name) yes (.immediate zero) dst))) :
    w.native dst = (if w.native name = one then yes.read w.native else zero) := by
  have mem := List.mem_of_getElem? atRow
  rw [← guard.2.2] at mem
  exact (sat.constraints _ (List.mem_of_mem_drop (List.mem_of_mem_take mem))).2

/- Reduce the native rows to four ordered segments. This exposes the selected
key chunks and flags for rewriting. The kernel checks the entire expansion
against the native operand lists in segments. -/
private def tag := scalar (Field.modulus - 2)
private def key (a : Assignment) : List Scalar := [one, scalar 32,
  a "%input_recipient_call_chunk_0", a "%input_recipient_call_chunk_1"]

private def echo (x : Scalar) : Groups :=
  [[scalar 16, one, one, tag, x], [scalar 12, one, tag, x]]

private def memberGroups (a : Assignment) (slot : Nat) (out : Scalar) : Groups :=
  [[scalar 48], [scalar 80, one, tag, scalar slot], scalar 16 :: one :: key a,
    [scalar 24], [scalar 12, one, one, out]]

private def masked (enabled : Scalar) (fields : List Scalar) :=
  if enabled = one then fields else List.replicate fields.length zero

private def resetGroups (slot : Nat) (active : Scalar) (keyFields value : List Scalar) : Groups :=
  [masked active [scalar 112, one, tag, scalar slot],
   masked active (scalar 16 :: one :: keyFields),
   masked active value, masked active [scalar 146]]

private def prefixGroups (a : Assignment) : Groups :=
  echo (a "%v1") ++ echo (a "%v2") ++ echo (a "%input_previousC1X") ++
  echo (a "%input_previousC1Y") ++ echo (a "%input_previousC2X") ++
  echo (a "%input_previousC2Y") ++ echo (a "%input_epoch") ++
  [[scalar 48], [scalar 80, one, tag, scalar 5], [scalar 12, one, tag, a "%input_isInitialized"]] ++
  memberGroups a 0 (a "%v126") ++
  [[scalar 48], [scalar 81, one, tag, zero] ++ key a,
   [scalar 12, scalar 2, tag, tag, a "%input_recipientKey_x", a "%input_recipientKey_y"],
   [scalar 48], [scalar 81, one, tag, scalar 2] ++ key a,
   [scalar 12, scalar 4, tag, tag, tag, tag, a "%input_previousPending_c1x",
    a "%input_previousPending_c1y", a "%input_previousPending_c2x", a "%input_previousPending_c2y"]]

private def memoGroups (a : Assignment) : Groups :=
  memberGroups a 3 (a "%v127") ++ resetGroups 3 (a "%v129") [one, scalar 32, a "%v131", a "%v130"]
    ([17, 51, 0, 0, 1, 1, 8, 0].map scalar)

private def epochGroups (a : Assignment) : Groups :=
  memberGroups a 4 (a "%v132") ++ resetGroups 4 (a "%v134") [one, scalar 32, a "%v136", a "%v135"]
    ([17, 1, 1, 8, 0].map scalar)

private def writeGroups (a : Assignment) (epoch : Scalar) : Groups :=
  [[scalar 113, one, tag, scalar 4] ++ key a, [scalar 14, one], [scalar 146], [scalar 48],
   [scalar 81, one, tag, scalar 4] ++ key a, [scalar 12, one, scalar 8, epoch],
   [scalar 113, one, tag, scalar 3] ++ key a, [scalar 48], [scalar 80, one, one, scalar 2],
   [scalar 14, one], [scalar 17, scalar 51, one, scalar 3, tag, tag, tag,
     a "%v114", a "%v115", a "%v116", zero, zero],
   [scalar 64], [scalar 16, one, one, one, scalar 2], [scalar 64], [scalar 145], [scalar 64],
   [scalar 16, one, one, one, one], [scalar 64], [scalar 147],
   [scalar 112, one, tag, scalar 2], scalar 16 :: one :: key a,
   [scalar 17, one, scalar 4, tag, tag, tag, tag, a "%v110", a "%v111", a "%v112", a "%v113"],
   [scalar 146]] ++ supplyProgram.groups a

set_option maxRecDepth 4096 in
private theorem segments (a : Assignment) : nativeGroups a =
    prefixGroups a ++ memoGroups a ++ epochGroups a ++ writeGroups a (a "%input_actualEpoch") := by rfl

private theorem reset_eq (a : Assignment) (slot : Nat) (active : Scalar) (value : List Scalar) :
    resetGroups slot active [one, scalar 32,
      if active = one then a "%input_recipient_call_chunk_0" else zero,
      if active = one then a "%input_recipient_call_chunk_1" else zero] value =
    resetGroups slot active (key a) value := by
  by_cases h : active = one <;>
    simp only [resetGroups, masked, key, h, List.length_cons,
      List.length_nil, ↓reduceIte]

private theorem selected_bit (guard : GuardLayout p) (sat : Satisfies ctx hash p w args streams groups)
    (idx : Nat) (name dst : String)
    (atRow : expectedRows[idx]? = some (.scalar (.select (.reference name) (.immediate one)
      (.immediate zero) dst))) :
    w.native dst = bit (decide (w.native name = one)) := by
  rw [selected guard sat idx _ _ _ atRow]
  simp [bit, Operand.read]

private theorem chunk (guard : GuardLayout p) (sat : Satisfies ctx hash p w args streams groups)
    (idx : Nat) (name src dst : String)
    (atRow : expectedRows[idx]? = some (.scalar (.select (.reference name) (.reference src)
      (.immediate zero) dst))) :
    w.native dst = (if w.native name = one then w.native src else zero) :=
  selected guard sat idx name (.reference src) dst atRow

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem projection (layout : Layout p) (guard : GuardLayout p)
    (sat : Satisfies ctx hash p w args streams groups) :
    grouped operations (scheduledOps w.native) = nativeGroups w.native := by
  have facts := guard_facts guard sat
  have x : w.native "%input_recipientPk_x" = w.native "%v1" :=
    sat.constraints _ (List.mem_of_getElem? guard.1)
  have y : w.native "%input_recipientPk_y" = w.native "%v2" :=
    sat.constraints _ (List.mem_of_getElem? guard.2.1)
  have fields : key w.native = bytesFields (recipient w.native) := (recipient_fields layout sat).symm
  rw [segments, prefixGroups, memoGroups, epochGroups,
    selected_bit guard sat 57 "%input_registered" "%v126" rfl,
    selected_bit guard sat 69 "%input_memoListPresent" "%v127" rfl,
    selected_bit guard sat 83 "%input_epochPresent" "%v132" rfl,
    chunk guard sat 74 "%v129" "%input_recipient_call_chunk_1" "%v130" rfl,
    chunk guard sat 75 "%v129" "%input_recipient_call_chunk_0" "%v131" rfl,
    chunk guard sat 88 "%v134" "%input_recipient_call_chunk_1" "%v135" rfl,
    chunk guard sat 89 "%v134" "%input_recipient_call_chunk_0" "%v136" rfl,
    reset_eq w.native 3, reset_eq w.native 4, ← x, ← y, facts.initialized, facts.registered,
    facts.keyX, facts.keyY, facts.previous1X, facts.previous1Y, facts.previous2X, facts.previous2Y,
    facts.epoch, show writeGroups w.native (w.native "%input_epoch") =
      writeGroups w.native (scalar (w.native "%input_epoch").val) by rw [scalar_val],
    writeGroups, facts.resetMemos, facts.resetEpoch]
  simp only [memberGroups, fields, scheduledOps, memos, epochs]
  rcases facts.memoPresent with hm | hm <;> rcases facts.epochPresent with he | he
  all_goals simp only [hm, he, zero_ne_one, decide_true, decide_false, ↓reduceIte]
  all_goals rfl

private theorem masked_length (e : Scalar) (fields : List Scalar) :
    (masked e fields).length = fields.length := by
  unfold masked
  split <;> simp

private theorem shape (a : Assignment) :
    (nativeGroups a).map List.length = planWidths expected := by
  rw [segments, memoGroups, epochGroups, resetGroups, resetGroups]
  simp only [List.map_append, List.map_cons, List.map_nil, masked_length]
  rfl

/-- For a satisfying native assignment, Impact evaluates all enabled operations
and reconstructs the complete padded statement, including both reset branches. -/
theorem checked_project (reads : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (guards : ConfidentialTokenMintNativeGuards.check zkir = Bool.true)
    (decoded : decode (ArtifactBytes.tree zkir) = .ok p)
    (planDecoded : ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree impact) = .ok plan)
    (sat : Satisfies ctx hash p w args streams groups) :
    project ctx (environment w.native (results w)) plan = some (actualOps w.native, groups) := by
  obtain ⟨passed, evaluated⟩ := ConfidentialTokenMintPlanEvaluation.evaluated
    reads guards decoded planDecoded sat
  have actual := (ConfidentialTokenMintNativeReads.check_sound reads).2.2.1
  rw [planDecoded] at actual
  cases actual
  obtain ⟨_, layout, guard⟩ := ConfidentialTokenMintNativeGuards.check_sound guards decoded
  have emitted := native_groups layout guard sat
  have run := projected_rows _ _ evaluated
  change projectRows _ _ operations = some (_, grouped operations (scheduledOps w.native)) at run
  rw [projection layout guard sat] at run
  rw [← emitted]
  simp [project, sat.modulus, passed, _root_.guard, show expected.operations = operations by rfl,
    run, shape, actualOps]

/-- The public statement supplies the seven results and the public tape binds
the reads. No separate assumption about the success of the transcript check
is needed. -/
theorem checked_transcript (reads : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (guards : ConfidentialTokenMintNativeGuards.check zkir = Bool.true)
    (decoded : decode (ArtifactBytes.tree zkir) = .ok p)
    (planDecoded : ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree impact) = .ok plan)
    (sat : Satisfies ctx hash p w args streams groups) :
    ConfidentialTokenMintTranscript.instantiateTranscript ctx plan args streams groups =
      some (actualOps w.native) := by
  have outputs : ConfidentialTokenMintNativeMemo.readOutputs groups = some (results w) :=
    ConfidentialTokenMintNativeMemo.checked_output_bindings guards decoded sat
  have bound := (ConfidentialTokenMintNativeReads.checked_bind reads decoded planDecoded sat (results w)).1
  have run := checked_project reads guards decoded planDecoded sat
  simp [ConfidentialTokenMintTranscript.instantiateTranscript, outputs, bound, run, _root_.guard]

end OpenZeppelinPort.ConfidentialTokenMintGroupAgreement
