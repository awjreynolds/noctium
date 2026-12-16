import proofs.ConfidentialTokenMintNativeMeaning
import proofs.ConfidentialTokenMintDecryption

namespace OpenZeppelinPort.ConfidentialTokenMintNativeCredit

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintSupply

/-! Check the positions and types of the mint credit equations against the
full decoder. The selected instructions bind the public key, both previous
points, the credited amount, the shared mask and the output coordinates.
Hash and curve evaluation use the oracles of the decoded relation. -/

def inputRows : List Row := [
  .scalar (.input .public "%input_recipientPk_x"),
  .scalar (.input .public "%input_recipientPk_y"),
  .fromCoordinates (.reference "%input_recipientPk_x") (.reference "%input_recipientPk_y") "%v0",
  .intoCoordinates "%v0" "%v1" "%v2",
  .scalar (.equal (.reference "%input_recipientPk_x") (.reference "%v1")),
  .scalar (.equal (.reference "%input_recipientPk_y") (.reference "%v2")),
  .scalar (.input .public "%input_previousC1X"),
  .scalar (.input .public "%input_previousC1Y"),
  .scalar (.input .public "%input_previousC2X"),
  .scalar (.input .public "%input_previousC2Y"),
  .scalar (.input .public "%input_epoch"),
  .scalar (.bits (.reference "%input_epoch") 64)]

def previousRows : List Row := [
  .fromCoordinates (.reference "%input_previousC1X") (.reference "%input_previousC1Y") "%v3",
  .intoCoordinates "%v3" "%v4" "%v5",
  .scalar (.equal (.reference "%input_previousC1X") (.reference "%v4")),
  .scalar (.equal (.reference "%input_previousC1Y") (.reference "%v5")),
  .fromCoordinates (.reference "%input_previousC2X") (.reference "%input_previousC2Y") "%v6",
  .intoCoordinates "%v6" "%v7" "%v8",
  .scalar (.equal (.reference "%input_previousC2X") (.reference "%v7")),
  .scalar (.equal (.reference "%input_previousC2Y") (.reference "%v8")),
  .scalarFromNative (.reference "%input_value") "%v9",
  .mulGenerator "%v9" "%v10"]

private def tag (text : String) : Operand :=
  .immediate (scalar (NativeRelationJson.littleEndianValue (text.toUTF8.data.toList.map UInt8.toNat)))

private def maskHash (domain dst : String) : Row :=
  .persistentHash [.bytes32, .bytes32, .bytes32, .bytes32]
    [.reference "%input_$helper8_byte_31", .reference "%v73", .immediate zero, tag domain,
     .reference "%input_recipient_call_chunk_0", .reference "%input_recipient_call_chunk_1",
     .reference "%v13", .reference "%v12"] dst

private def eqRow (name : String) (value : Scalar) (dst : String) : Row :=
  .scalar (.testEq (.reference name) (.immediate value) dst)

def creditRows : List Row := [
  maskHash "credit_balance" "%v74",
  .bytesIntoNatives "%v74" "%v75" "%v76",
  .scalarFromNative (.reference "%v75") "%v77",
  maskHash "credit_memo" "%v78",
  .bytesIntoNatives "%v78" "%v79" "%v80",
  .scalarFromNative (.reference "%v79") "%v81",
  .encode "%v77" "%v82",
  eqRow "%v82" zero "%v83", eqRow "%v83" zero "%v84", eqRow "%v84" one "%v85",
  .scalar (.assert (.reference "%v85")),
  .encode "%v81" "%v86",
  eqRow "%v86" zero "%v87", eqRow "%v87" zero "%v88", eqRow "%v88" one "%v89",
  .scalar (.assert (.reference "%v89")),
  eqRow "%input_recipient_call_chunk_0" zero "%v90",
  eqRow "%input_recipient_call_chunk_1" zero "%v91",
  .scalar (.select (.reference "%v90") (.reference "%v91") (.immediate zero) "%v92"),
  eqRow "%v92" zero "%v93", eqRow "%v93" one "%v94",
  .scalar (.assert (.reference "%v94")),
  .mulGenerator "%v77" "%v95",
  .pointAdd "%v3" "%v95" "%v96",
  .pointAdd "%v6" "%v10" "%v97",
  .pointMul "%v0" "%v77" "%v98",
  .pointAdd "%v97" "%v98" "%v99",
  .mulGenerator "%v81" "%v100",
  .pointMul "%v0" "%v81" "%v101",
  .intoCoordinates "%v101" "%v102" "%v103",
  .persistentHash [.field, .field] [.reference "%v102", .reference "%v103"] "%v104",
  .bytesIntoNatives "%v104" "%v105" "%v106",
  .persistentHash [.bytes32, .bytes32]
    [.reference "%v106", .reference "%v105", .immediate zero, tag "OZ_CFT_ecdh_memo_v1"] "%v107",
  .bytesIntoNatives "%v107" "%v108" "%v109",
  .intoCoordinates "%v96" "%v110" "%v111",
  .intoCoordinates "%v99" "%v112" "%v113",
  .intoCoordinates "%v100" "%v114" "%v115",
  .scalar (.add (.reference "%input_value") (.reference "%v108") "%v116")]

abbrev CreditLayout (p : MintProgram) : Prop :=
  (p.rows.drop 3).take 12 = inputRows ∧
  (p.rows.drop 79).take 10 = previousRows ∧
  (p.rows.drop 151).take 38 = creditRows

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  ConfidentialTokenMintNativeMeaning.check bytes &&
    match decode (ArtifactBytes.tree bytes) with
    | .ok p => decide (CreditLayout p)
    | .error _ => Bool.false

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    ConfidentialTokenMintNativeMeaning.check bytes = Bool.true ∧
    ∃ p, decode (ArtifactBytes.tree bytes) = .ok p ∧ CreditLayout p := by
  obtain ⟨meaning, tested⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨_, p, decoded, _⟩ := ConfidentialTokenMintNativeMeaning.check_sound meaning
  rw [decoded] at tested
  exact ⟨meaning, p, decoded, of_decide_eq_true tested⟩

variable {ctx : EvalContext} {hash : Hash} {p : MintProgram} {w : Witness}
    {args : List Scalar} {streams : InputStreams} {groups : List (List Scalar)}

private theorem row_holds {offset count : Nat} {rows : List Row}
    (slice : (p.rows.drop offset).take count = rows)
    (sat : Satisfies ctx hash p w args streams groups)
    (i : Nat) (h : i < rows.length) : Holds ctx hash w rows[i] := by
  apply sat.constraints
  have membership : rows[i] ∈ (p.rows.drop offset).take count := by
    rw [slice]
    exact List.getElem_mem h
  exact List.mem_of_mem_drop (List.mem_of_mem_take membership)

def coordinates (w : Witness) (x y : String) : Nat × Nat :=
  ((w.native x).val, (w.native y).val)

def publicKey (w : Witness) := coordinates w "%input_recipientPk_x" "%input_recipientPk_y"
def previous1 (w : Witness) := coordinates w "%input_previousC1X" "%input_previousC1Y"
def previous2 (w : Witness) := coordinates w "%input_previousC2X" "%input_previousC2Y"
def next1 (w : Witness) := coordinates w "%v110" "%v111"
def next2 (w : Witness) := coordinates w "%v112" "%v113"

/-- Read the credited public key and prior ciphertext directly from the
wire assignment. Output pairs use the fields destined for the pending map.
Neither the source run nor an intermediate oracle equation is a premise. -/
theorem checked_mint_credit {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    MintCredit ctx (w.native "%input_value").val (publicKey w) (previous1 w) (previous2 w)
      (next1 w) (next2 w) (w.exponent "%v77").val := by
  obtain ⟨meaning, actual, parsed, keySlice, priorSlice, creditSlice⟩ := check_sound checked
  rw [decoded] at parsed
  cases Except.ok.inj parsed
  obtain ⟨_, actual, parsed, _, _, selected, _⟩ := ConfidentialTokenMintNativeMeaning.check_sound meaning
  rw [decoded] at parsed
  cases Except.ok.inj parsed
  have bounded := (ConfidentialTokenMintNativeSupply.supply_sound
    (supply_projection selected sat)).2.2.2.1
  have key : w.point "%v0" = publicKey w := (row_holds keySlice sat 2 (by decide)).1
  have amount : (w.exponent "%v9").val = (w.native "%input_value").val % Jubjub.scalarOrder :=
    row_holds priorSlice sat 8 (by decide)
  have first : next1 w = w.point "%v96" := (row_holds creditSlice sat 34 (by decide)).2
  have second : next2 w = w.point "%v99" := (row_holds creditSlice sat 35 (by decide)).2
  refine ⟨bounded, (w.exponent "%v77").isLt, w.point "%v3", w.point "%v6", w.point "%v95",
    w.point "%v10", w.point "%v97", w.point "%v98", ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (row_holds priorSlice sat 0 (by decide)).2.1
  · exact (row_holds priorSlice sat 4 (by decide)).2.1
  · exact (row_holds creditSlice sat 22 (by decide)).1
  · rw [first]
    exact (row_holds creditSlice sat 23 (by decide)).2.2.1
  · rw [← amount]
    exact (row_holds priorSlice sat 9 (by decide)).1
  · exact (row_holds creditSlice sat 24 (by decide)).2.2.1
  · rw [← key]
    exact (row_holds creditSlice sat 25 (by decide)).2.1
  · rw [second]
    exact (row_holds creditSlice sat 26 (by decide)).2.2.1

/-- The group's decryption equation follows for every satisfying witness
under the stated oracle laws and the recipient key relation. -/
theorem checked_credit_delta {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups)
    {G : Type} (model : MintJubjubModel ctx G) (secret : Nat)
    (key : model.point (publicKey w) = model.encode secret) :
    model.decrypt secret (next1 w) (next2 w) =
      model.group.add (model.decrypt secret (previous1 w) (previous2 w))
        (model.encode (w.native "%input_value").val) :=
  mint_credit_decryption_delta model (checked_mint_credit checked decoded sat) key

private theorem mask_nonzero {scalarName a b c d : String}
    (encoded : Holds ctx hash w (.encode scalarName a))
    (test1 : Holds ctx hash w (eqRow a zero b))
    (test2 : Holds ctx hash w (eqRow b zero c))
    (test3 : Holds ctx hash w (eqRow c one d))
    (required : Holds ctx hash w (.scalar (.assert (.reference d)))) :
    (w.exponent scalarName).val ≠ 0 := by
  intro isZero
  have same : w.native a = zero := Fin.ext (encoded.trans isZero)
  change w.native b = bit (decide (w.native a = zero)) at test1
  change w.native c = bit (decide (w.native b = zero)) at test2
  change w.native d = bit (decide (w.native c = one)) at test3
  change w.native d ≠ zero at required
  apply required
  rw [test3, test2, test1, same]
  decide

/-- Both scalar encodings feed a comparison chain ending in a required
nonzero assertion. The conclusion makes no randomness assumption. -/
theorem checked_credit_masks {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    (w.exponent "%v77").val ≠ 0 ∧ (w.exponent "%v81").val ≠ 0 := by
  obtain ⟨_, actual, parsed, _, _, slice⟩ := check_sound checked
  rw [decoded] at parsed
  cases Except.ok.inj parsed
  constructor
  · exact mask_nonzero (a := "%v82") (b := "%v83") (c := "%v84") (d := "%v85")
      (ctx := ctx) (hash := hash) (row_holds slice sat 6 (by decide))
      (row_holds slice sat 7 (by decide)) (row_holds slice sat 8 (by decide))
      (row_holds slice sat 9 (by decide)) (row_holds slice sat 10 (by decide))
  · exact mask_nonzero (a := "%v86") (b := "%v87") (c := "%v88") (d := "%v89")
      (ctx := ctx) (hash := hash) (row_holds slice sat 11 (by decide))
      (row_holds slice sat 12 (by decide)) (row_holds slice sat 13 (by decide))
      (row_holds slice sat 14 (by decide)) (row_holds slice sat 15 (by decide))

/-- Each replacement has the correct SSA type and leaves the supply projection
unchanged. Rejection must come from the credit slice comparison. -/
private def rejectOperand (raw : Lean.Json) (index : Nat) (field value : String) : IO Unit := do
  let fields ← IO.ofExcept raw.getObj?
  let rows ← IO.ofExcept (raw.getObjVal? "instructions" >>= Lean.Json.getArr?)
  let some row := rows[index]? | throw (IO.userError "missing mint credit row")
  let changed := Lean.Json.obj ((← IO.ofExcept row.getObj?).insert field (.str value))
  let json := Lean.Json.obj (fields.insert "instructions" (.arr (rows.setIfInBounds index changed)))
  let bytes := json.compress.toUTF8.data.toList
  unless ConfidentialTokenMintNativeMeaning.check bytes do
    throw (IO.userError s!"mint credit control at {index} failed before the slice check")
  if check bytes then
    throw (IO.userError s!"mint credit accepted an altered operand at row {index}")

def run (zkirPath : System.FilePath) : IO Unit := do
  let bytes := (← IO.FS.readBinFile zkirPath).data.toList
  unless check bytes do throw (IO.userError "mint credit projection mismatch")
  let raw := ArtifactBytes.tree bytes
  rejectOperand raw 87 "native" "%input_epoch"
  rejectOperand raw 176 "scalar" "%v81"

end OpenZeppelinPort.ConfidentialTokenMintNativeCredit
