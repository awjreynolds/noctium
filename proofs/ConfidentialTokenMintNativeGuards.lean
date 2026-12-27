import proofs.ConfidentialTokenMintNativeMeaning

namespace OpenZeppelinPort.ConfidentialTokenMintNativeGuards

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning

private def ref := Operand.reference
private def lit (n : Nat) := Operand.immediate (scalar n)
private def fieldTag := lit (Field.modulus - 2)
private def high := ref "%input_recipient_call_chunk_0"
private def low := ref "%input_recipient_call_chunk_1"

private def emit (xs : List Operand) : Row := .scalar (.impact (.immediate one) xs)
private def dup : Row := emit [lit 48]
private def slotRead (slot : Nat) : Row := emit [lit 80, lit 1, lit 1, lit slot]
private def singleRead (name : String) : Row := emit [lit 12, lit 1, fieldTag, ref name]
private def accountOp (op slot : Nat) : Row :=
  emit [lit op, lit 1, lit 1, lit slot, lit 1, lit 32, high, low]
private def accountKey := emit [lit 16, lit 1, lit 1, lit 32, high, low]
private def echo (name : String) : List Row :=
  [emit [lit 16, lit 1, lit 1, fieldTag, ref name], singleRead name]

private def required (lhs : String) (rhs : Operand) (wire : String) : List Row :=
  [.scalar (.testEq (ref lhs) rhs wire), .scalar (.assert (ref wire))]

private def inputs : List Row := [
  .scalar (.input .public "%input_isInitialized"), .scalar (.boolean (ref "%input_isInitialized")),
  .scalar (.input .public "%input_registered"), .scalar (.boolean (ref "%input_registered")),
  .scalar (.input .public "%input_recipientKey_x"), .scalar (.input .public "%input_recipientKey_y"),
  .scalar (.input .public "%input_previousPending_c1x"),
  .scalar (.input .public "%input_previousPending_c1y"),
  .scalar (.input .public "%input_previousPending_c2x"),
  .scalar (.input .public "%input_previousPending_c2y"),
  .scalar (.input .public "%input_memoListPresent"),
  .scalar (.boolean (ref "%input_memoListPresent")),
  .scalar (.input .public "%input_epochPresent"), .scalar (.boolean (ref "%input_epochPresent")),
  .scalar (.input .public "%input_actualEpoch"), .scalar (.bits (ref "%input_actualEpoch") 64),
  .scalar (.input .public "%input_oldSupply"), .scalar (.bits (ref "%input_oldSupply") 128)]

private def checks : List Row :=
  required "%input_isInitialized" (lit 1) "%v117" ++
  required "%input_registered" (lit 1) "%v118" ++
  required "%input_recipientKey_x" (ref "%v1") "%v119" ++
  required "%input_recipientKey_y" (ref "%v2") "%v120" ++
  required "%input_previousPending_c1x" (ref "%input_previousC1X") "%v121" ++
  required "%input_previousPending_c1y" (ref "%input_previousC1Y") "%v122" ++
  required "%input_previousPending_c2x" (ref "%input_previousC2X") "%v123" ++
  required "%input_previousPending_c2y" (ref "%input_previousC2Y") "%v124" ++
  required "%input_actualEpoch" (ref "%input_epoch") "%v125"

private def membership (slot : Nat) (flag dst : String) : List Row :=
  [dup, slotRead slot, accountKey, emit [lit 24],
    .scalar (.select (ref flag) (lit 1) (lit 0) dst), emit [lit 12, lit 1, lit 1, ref dst]]

private def guardedReset (slot : Nat) (flag test enabled lo hi : String)
    (payload : List Operand) : List Row := [
  .scalar (.testEq (ref flag) (lit 0) test),
  .scalar (.select (lit 1) (ref test) (lit 0) enabled),
  .guardedImpact enabled [lit 112, lit 1, lit 1, lit slot],
  .scalar (.select (ref enabled) low (lit 0) lo),
  .scalar (.select (ref enabled) high (lit 0) hi),
  .guardedImpact enabled [lit 16, lit 1, lit 1, lit 32, ref hi, ref lo],
  .guardedImpact enabled payload, .guardedImpact enabled [lit 146]]

/-- Ordered rows 189 through 304, including the two independently guarded
resets. Every lookup and write uses the original recipient chunks, or their
guarded projections for the active reset. -/
def expectedRows : List Row :=
  inputs ++ checks ++
  echo "%v1" ++ echo "%v2" ++ echo "%input_previousC1X" ++ echo "%input_previousC1Y" ++
  echo "%input_previousC2X" ++ echo "%input_previousC2Y" ++ echo "%input_epoch" ++
  [dup, slotRead 5, emit [lit 12, lit 1, lit 1, ref "%input_isInitialized"]] ++
  membership 0 "%input_registered" "%v126" ++
  [dup, accountOp 81 0, emit [lit 12, lit 2, fieldTag, fieldTag,
      ref "%input_recipientKey_x", ref "%input_recipientKey_y"],
   dup, accountOp 81 2, emit [lit 12, lit 4, fieldTag, fieldTag, fieldTag, fieldTag,
      ref "%input_previousPending_c1x", ref "%input_previousPending_c1y",
      ref "%input_previousPending_c2x", ref "%input_previousPending_c2y"]] ++
  membership 3 "%input_memoListPresent" "%v127" ++
  guardedReset 3 "%input_memoListPresent" "%v128" "%v129" "%v130" "%v131"
    [lit 17, lit 51, lit 0, lit 0, lit 1, lit 1, lit 8, lit 0] ++
  membership 4 "%input_epochPresent" "%v132" ++
  guardedReset 4 "%input_epochPresent" "%v133" "%v134" "%v135" "%v136"
    [lit 17, lit 1, lit 1, lit 8, lit 0] ++
  [accountOp 113 4, emit [lit 14, lit 1], emit [lit 146],
   dup, accountOp 81 4, emit [lit 12, lit 1, lit 8, ref "%input_actualEpoch"],
   accountOp 113 3, dup, emit [lit 80, lit 1, lit 1, lit 2], emit [lit 14, lit 1],
   emit [lit 17, lit 51, lit 1, lit 3, fieldTag, fieldTag, fieldTag,
     ref "%v114", ref "%v115", ref "%v116", lit 0, lit 0],
   emit [lit 64], emit [lit 16, lit 1, lit 1, lit 1, lit 2], emit [lit 64],
   emit [lit 145], emit [lit 64], emit [lit 16, lit 1, lit 1, lit 1, lit 1],
   emit [lit 64], emit [lit 147], emit [lit 112, lit 1, lit 1, lit 2], accountKey,
   emit [lit 17, lit 1, lit 4, fieldTag, fieldTag, fieldTag, fieldTag,
     ref "%v110", ref "%v111", ref "%v112", ref "%v113"], emit [lit 146]]

/-- Rows 7 and 8 connect the projected key coordinates used by the assertions
to the public key on the input tape. -/
abbrev GuardLayout (p : MintProgram) : Prop :=
  p.rows[7]? = some (.scalar (.equal (ref "%input_recipientPk_x") (ref "%v1"))) ∧
  p.rows[8]? = some (.scalar (.equal (ref "%input_recipientPk_y") (ref "%v2"))) ∧
  (p.rows.drop 189).take 116 = expectedRows

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  ConfidentialTokenMintNativeMeaning.check bytes &&
    match decode (ArtifactBytes.tree bytes) with
    | .ok program => decide (GuardLayout program)
    | .error _ => Bool.false

variable {ctx : EvalContext} {hash : Hash} {p : MintProgram} {w : Witness}
    {args : List Scalar} {streams : InputStreams} {groups : List (List Scalar)}
    {bytes : ArtifactBytes.Bytes}

theorem check_sound (checked : check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p) :
    ArtifactBytes.parse bytes = .ok (ArtifactBytes.tree bytes) ∧ Layout p ∧ GuardLayout p := by
  obtain ⟨base, extra⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨parsed, program, ok, _, _, _, layout⟩ := ConfidentialTokenMintNativeMeaning.check_sound base
  rw [decoded] at ok extra
  cases Except.ok.inj ok
  exact ⟨parsed, layout, of_decide_eq_true extra⟩

private theorem slice_holds (layout : GuardLayout p) (sat : Satisfies ctx hash p w args streams groups)
    (i : Nat) (row : Row) (atIndex : expectedRows[i]? = some row) :
    Holds ctx hash w row := by
  have belongs := List.mem_of_getElem? atIndex
  rw [← layout.2.2] at belongs
  exact sat.constraints row (List.mem_of_mem_drop (List.mem_of_mem_take belongs))

private theorem asserted (layout : GuardLayout p) (sat : Satisfies ctx hash p w args streams groups)
    (i : Nat) (left : String) (right : Operand) (dst : String)
    (tested : expectedRows[i]? = some (.scalar (.testEq (ref left) right dst)))
    (requiredRow : expectedRows[i+1]? = some (.scalar (.assert (ref dst)))) :
    w.native left = right.read w.native :=
  test_eq_assert_sound _ _ (w.native dst) (slice_holds layout sat _ _ tested)
    (slice_holds layout sat _ _ requiredRow)

/-- Equalities forced by the assertions, before interpreting the public tape. -/
structure GuardFacts (w : Witness) : Prop where
  initialized : w.native "%input_isInitialized" = one
  registered : w.native "%input_registered" = one
  keyX : w.native "%input_recipientKey_x" = w.native "%input_recipientPk_x"
  keyY : w.native "%input_recipientKey_y" = w.native "%input_recipientPk_y"
  previous1X : w.native "%input_previousPending_c1x" = w.native "%input_previousC1X"
  previous1Y : w.native "%input_previousPending_c1y" = w.native "%input_previousC1Y"
  previous2X : w.native "%input_previousPending_c2x" = w.native "%input_previousC2X"
  previous2Y : w.native "%input_previousPending_c2y" = w.native "%input_previousC2Y"
  epoch : w.native "%input_actualEpoch" = w.native "%input_epoch"
  width : (w.native "%input_actualEpoch").val < 2 ^ 64
  memoPresent : w.native "%input_memoListPresent" = zero ∨ w.native "%input_memoListPresent" = one
  epochPresent : w.native "%input_epochPresent" = zero ∨ w.native "%input_epochPresent" = one
  resetMemos : w.native "%v129" = bit (decide (w.native "%input_memoListPresent" = zero))
  resetEpoch : w.native "%v134" = bit (decide (w.native "%input_epochPresent" = zero))

private theorem reset_value (layout : GuardLayout p) (sat : Satisfies ctx hash p w args streams groups)
    (i : Nat) (present test enabled : String)
    (tested : expectedRows[i]? = some (.scalar (.testEq (ref present) (lit 0) test)))
    (selected : expectedRows[i+1]? =
      some (.scalar (.select (lit 1) (ref test) (lit 0) enabled))) :
    w.native enabled = bit (decide (w.native present = zero)) := by
  have selectRow := slice_holds layout sat _ _ selected
  change (_ ∨ _) ∧ w.native enabled = (if one = one then w.native test else zero) at selectRow
  rw [selectRow.2, ite_eq_left rfl]
  exact slice_holds layout sat _ _ tested

theorem guard_facts (layout : GuardLayout p) (sat : Satisfies ctx hash p w args streams groups) :
    GuardFacts w := by
  have x : w.native "%input_recipientPk_x" = w.native "%v1" :=
    sat.constraints _ (List.mem_of_getElem? layout.1)
  have y : w.native "%input_recipientPk_y" = w.native "%v2" :=
    sat.constraints _ (List.mem_of_getElem? layout.2.1)
  exact ⟨asserted layout sat 18 "%input_isInitialized" (lit 1) "%v117" rfl rfl,
    asserted layout sat 20 "%input_registered" (lit 1) "%v118" rfl rfl,
    (asserted layout sat 22 "%input_recipientKey_x" (ref "%v1") "%v119" rfl rfl).trans x.symm,
    (asserted layout sat 24 "%input_recipientKey_y" (ref "%v2") "%v120" rfl rfl).trans y.symm,
    asserted layout sat 26 "%input_previousPending_c1x" (ref "%input_previousC1X") "%v121" rfl rfl,
    asserted layout sat 28 "%input_previousPending_c1y" (ref "%input_previousC1Y") "%v122" rfl rfl,
    asserted layout sat 30 "%input_previousPending_c2x" (ref "%input_previousC2X") "%v123" rfl rfl,
    asserted layout sat 32 "%input_previousPending_c2y" (ref "%input_previousC2Y") "%v124" rfl rfl,
    asserted layout sat 34 "%input_actualEpoch" (ref "%input_epoch") "%v125" rfl rfl,
    slice_holds layout sat 15 (.scalar (.bits (ref "%input_actualEpoch") 64)) rfl,
    slice_holds layout sat 11 (.scalar (.boolean (ref "%input_memoListPresent"))) rfl,
    slice_holds layout sat 13 (.scalar (.boolean (ref "%input_epochPresent"))) rfl,
    reset_value layout sat 71 "%input_memoListPresent" "%v128" "%v129" rfl rfl,
    reset_value layout sat 85 "%input_epochPresent" "%v133" "%v134" rfl rfl⟩

/-- The public tape carries the supplied values at 0–6 and the ledger
observations at 7–18. These equalities compare the two portions of that
tape. They do not assume a particular host or ledger execution. -/
structure PublicGuards (tape : List Scalar) : Prop where
  width : tape.length = 19
  initialized : tape[7]? = some one
  registered : tape[8]? = some one
  keyX : tape[9]? = tape[0]?
  keyY : tape[10]? = tape[1]?
  previous1X : tape[11]? = tape[2]?
  previous1Y : tape[12]? = tape[3]?
  previous2X : tape[13]? = tape[4]?
  previous2Y : tape[14]? = tape[5]?
  memoPresent : tape[15]? = some zero ∨ tape[15]? = some one
  epochPresent : tape[16]? = some zero ∨ tape[16]? = some one
  epoch : tape[17]? = tape[6]?
  epochWidth : ∃ n : Scalar, tape[17]? = some n ∧ n.val < 2 ^ 64

theorem checked_guards (checked : check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    GuardFacts w ∧ PublicGuards streams.publicValues := by
  obtain ⟨_, layout, guards⟩ := check_sound checked decoded
  have facts := guard_facts guards sat
  obtain ⟨_, _, _, _, tape⟩ := typed_inputs layout sat
  rw [tape]
  exact ⟨facts, rfl, congrArg some facts.initialized, congrArg some facts.registered,
    congrArg some facts.keyX, congrArg some facts.keyY, congrArg some facts.previous1X,
    congrArg some facts.previous1Y, congrArg some facts.previous2X, congrArg some facts.previous2Y,
    facts.memoPresent.imp (congrArg some) (congrArg some),
    facts.epochPresent.imp (congrArg some) (congrArg some),
    congrArg some facts.epoch, w.native "%input_actualEpoch", rfl, facts.width⟩

/-- A failed registration or any stale key, prior ciphertext coordinate or
epoch rules out every satisfying assignment for the supplied public tape. -/
theorem stale_rejected (checked : check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (stale : ¬ PublicGuards streams.publicValues) :
    ¬ Satisfies ctx hash p w args streams groups :=
  fun sat => stale (checked_guards checked decoded sat).2

private theorem active_iff_absent (flag : Scalar) :
    bit (decide (flag = zero)) = one ↔ some flag = some zero := by
  by_cases h : flag = zero <;> simp [bit, h, zero_ne_one]

/-- Each reset activates exactly when the corresponding membership read
returned false, independently of the other membership read. -/
theorem reset_activity (checked : check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    (w.native "%v129" = one ↔ streams.publicValues[15]? = some zero) ∧
    (w.native "%v134" = one ↔ streams.publicValues[16]? = some zero) := by
  obtain ⟨_, layout, guards⟩ := check_sound checked decoded
  have facts := guard_facts guards sat
  obtain ⟨_, _, _, _, tape⟩ := typed_inputs layout sat
  rw [tape, facts.resetMemos, facts.resetEpoch]
  exact ⟨active_iff_absent (w.native "%input_memoListPresent"),
    active_iff_absent (w.native "%input_epochPresent")⟩

private def compareGuardRows (p : MintProgram) : Except String Unit := do
  unless p.rows[7]? = some (.scalar (.equal (ref "%input_recipientPk_x") (ref "%v1"))) do
    throw "mint guard row 7 differs"
  unless p.rows[8]? = some (.scalar (.equal (ref "%input_recipientPk_y") (ref "%v2"))) do
    throw "mint guard row 8 differs"
  for (row, i) in expectedRows.zipIdx 189 do
    unless p.rows[i]? = some row do throw s!"mint guard row {i} differs"

private def reject (raw : Lean.Json) (index : Nat) (field replacement : String) : IO Unit := do
  let rows ← IO.ofExcept (NativeRelationJson.arrayField raw "instructions")
  let some original := rows[index]? | throw (IO.userError "missing mint guard mutation target")
  let changed := Lean.Json.obj ((← IO.ofExcept original.getObj?).insert field (.str replacement))
  let candidate := Lean.Json.obj ((← IO.ofExcept raw.getObj?).insert "instructions"
    (.arr (rows.set! index changed)))
  let bytes := candidate.compress.toUTF8.data.toList
  unless ConfidentialTokenMintNativeMeaning.check bytes do
    throw (IO.userError s!"mint mutation {index} failed before guard comparison")
  let program ← IO.ofExcept (decode candidate)
  let .error message := compareGuardRows program | throw (IO.userError "unchanged mint guard rows")
  unless message == s!"mint guard row {index} differs" do throw (IO.userError message)
  if check bytes then throw (IO.userError s!"mint guard check accepted changed row {index}")

def run (zkirPath : System.FilePath) : IO Unit := do
  let bytes := (← IO.FS.readBinFile zkirPath).data.toList
  unless check bytes do throw (IO.userError "mint guard rows or public input layout mismatch")
  let raw := ArtifactBytes.tree bytes
  reject raw 7 "b" "%v2"
  reject raw 210 "cond" "%v117"
  reject raw 219 "b" "%input_previousC1Y"
  reject raw 223 "b" "%input_actualEpoch"
  reject raw 262 "guard" "%input_memoListPresent"
  reject raw 276 "guard" "%input_epochPresent"
  IO.println "mint guards: 116 ordered rows and two key copies checked, six typed changes rejected"

end OpenZeppelinPort.ConfidentialTokenMintNativeGuards
