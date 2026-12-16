import proofs.ConfidentialTokenBurnFromNativeDerivation

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeProgram

open Noctium Verification NativeRelation
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open NativeOpening (wire)
open NativeDerivation (binding identityRows secretRows deriveRows spenderTag ownerTag memoTag)

def decodePoint (name : String) (i : Nat) : Step :=
  .shared (.fromCoordinates (.reference ("%input_" ++ name ++ "_x"))
    (.reference ("%input_" ++ name ++ "_y")) (wire i))

def spenderUpdate : List Step :=
  [.shared (.mulGenerator "%v224" "%v233"),
   .pointNeg "%v233" "%v234",
   .shared (.pointAdd "%v3" "%v234" "%v235"),
   .shared (.pointMul "%v142" "%v224" "%v236"),
   .shared (.pointAdd "%v157" "%v236" "%v237"),
   .pointNeg "%v237" "%v238",
   .shared (.pointAdd "%v6" "%v238" "%v239")]

private def block (b : NativeBytes.Block) : List (Nat × Step) :=
  (List.range' (b.inputOffset + 1) 32 2).zip b.widths ++
  (List.range' b.roundsOffset 60).zip ((List.range 30).flatMap b.roundRows)

private def fragment (indices : List Nat) (p : Program) :=
  indices.zip (p.instructions.map FullCircuit.lift)

/-- Require each position to have an expected instruction. Some input and
width rows also occur in a ledger fragment or a decryption check. -/
def indexed : List (Nat × Step) :=
  Streams.declarations.map (fun (i, row) => (i, FullCircuit.lift row)) ++
  fragment ([14,15,20,21,26,27,32,33,38,39] ++ List.range' 557 26) Arguments.fragment ++
  fragment (List.range' 488 10 ++ List.range' 521 14 ++ List.range' 583 21) Registration.fragment ++
  fragment (List.range' 498 15 ++ List.range' 535 4 ++ List.range' 604 15) EscrowRead.fragment ++
  fragment (List.range' 513 2 ++ List.range' 619 15) EpochOwner.fragment ++
  fragment (List.range' 515 2 ++ List.range' 634 16) EpochInit.fragment ++
  fragment ([40,41,517,518,555,556] ++ List.range' 650 6) SpendEpoch.fragment ++
  fragment (List.range' 656 4) NativeEscrow.projection ++
  fragment ([8,9,376,519,520] ++ List.range' 660 8) NativeSupply.fragment ++
  ([367,377,378] ++ List.range' 482 6).zip (NativeEscrow.producers.map Step.shared) ++
  (List.range' 367 9).zip (NativeOpening.opening "%v3" "%v6" NativeEscrow.balance 147) ++
  (378 :: List.range' 473 8).zip (NativeOpening.opening "%v235" "%v239" NativeEscrow.remainder 257) ++
  [361,481,13].zip NativeRecord.pointRows ++
  (19 :: List.range' 539 4).zip (NativeRecord.pair "%input_oldEscrow_spenderCtC1" 3 286) ++
  (25 :: List.range' 543 4).zip (NativeRecord.pair "%input_oldEscrow_spenderCtC2" 6 288) ++
  (31 :: List.range' 547 4).zip (NativeRecord.pair "%input_oldEscrow_ownerCtC1" 9 290) ++
  (37 :: List.range' 551 4).zip (NativeRecord.pair "%input_oldEscrow_ownerCtC2" 12 292) ++
  ([379,380] ++ List.range' 459 7).zip NativeOwner.updates ++
  (List.range' 466 7).zip NativeMemo.rows ++
  block NativeBytes.identity ++ block NativeBytes.secret ++ block NativeBytes.seed ++
  ([296,297] ++ List.range' 362 5).zip identityRows ++
  (List.range' 358 3).zip secretRows ++
  [1,3,5,7,381,382].zip binding ++
  (List.range' 443 3).zip (deriveRows spenderTag 221) ++
  (List.range' 446 3).zip (deriveRows ownerTag 225) ++
  (List.range' 449 3).zip (deriveRows memoTag 229) ++
  (List.range' 452 7).zip spenderUpdate ++
  [(12, decodePoint "ownerPk" 0), (18, decodePoint "spenderC1" 3), (24, decodePoint "spenderC2" 6),
   (30, decodePoint "ownerC1" 9), (36, decodePoint "ownerC2" 12),
   (171, .shared (.scalar (.bits (.reference NativeEscrow.balance) 248))),
   (668, .shared (.scalar (.output (Relation.caller.map Operand.reference))))]

def expected : List Step := (List.range 669).filterMap fun i => indexed.lookup i

abbrev Layout (steps : List Step) : Prop :=
  steps = expected ∧ steps.length = 669 ∧ NativeBytes.Checked steps ∧ NativeDerivation.Layout steps

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  match Relation.decodeBytes bytes with
  | .ok steps => decide (Layout steps)
  | .error _ => Bool.false

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    Relation.decodeBytes bytes = .ok expected ∧ Layout expected := by
  unfold check at checked
  cases h : Relation.decodeBytes bytes with
  | error _ => rw [h] at checked; contradiction
  | ok steps =>
    rw [h] at checked
    have layout : Layout steps := of_decide_eq_true checked
    have eq := layout.1
    subst steps
    exact ⟨rfl, layout⟩

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let steps ← IO.ofExcept (Relation.decodeBytes bytes)
  for i in [:669] do
    unless (indexed.lookup i) == steps[i]? do throw <| IO.userError s!"unexpected row {i}"
  unless check bytes do throw <| IO.userError "wrong burnFrom program"
  for (i, row) in indexed do
    unless steps[i]? == some row do throw <| IO.userError s!"conflicting expectation at {i}"
  let json ← IO.ofExcept (ArtifactBytes.parseWithLimit (96 * 1024) bytes)
  let root ← IO.ofExcept json.getObj?
  let body ← IO.ofExcept (NativeRelationJson.arrayField json "instructions")
  let swap := fun (name : String) => Lean.toJson ["%input_" ++ name ++ "_y", "%input_" ++ name ++ "_x"]
  for (i, key, v) in [(12, "inputs", swap "ownerPk"), (18, "inputs", swap "spenderC1"),
      (24, "inputs", swap "spenderC2"), (30, "inputs", swap "ownerC1"), (36, "inputs", swap "ownerC2"),
      (171, "bits", Lean.toJson 247), (452, "scalar", .str "%v228"), (453, "a", .str "%v142"),
      (454, "a", .str "%v6"), (455, "a", .str "%v0"), (456, "a", .str "%v151"),
      (457, "a", .str "%v236"), (458, "b", .str "%v237")] do
    let some row := body[i]? | throw <| IO.userError "missing full program target"
    let obj ← IO.ofExcept row.getObj?
    let changed := body.set! i (.obj (obj.insert key v))
    let decoded ← IO.ofExcept (Relation.decode (.obj (root.insert "instructions" (.arr changed))))
    unless decide (NativeBytes.Checked decoded ∧ NativeDerivation.Layout decoded) do
      throw <| IO.userError s!"mutation altered a prior layout at {i}"
    if decide (Layout decoded) then throw <| IO.userError s!"accepted program drift at {i}"

open ConfidentialTokenTransferConservation (TransferJubjubModel)
open ConfidentialTokenMintNativeMeaning (Witness)

/-- Under the Jubjub model, a matching owner secret and agreement of the
incoming copies, a successful byte check and a satisfying assignment yield
both new openings, the public debit and the masked remainder. -/
theorem checked_burn {ctx : EvalContext} {hash : Hash} {w : Witness} {G : Type}
    {steps : List Step} {streams : InputStreams} {bytes : ArtifactBytes.Bytes}
    (model : TransferJubjubModel ctx G) (checked : check bytes = Bool.true)
    (decoded : Relation.decodeBytes bytes = .ok steps)
    (sat : FullCircuit.Satisfies ctx hash steps w streams) (secret : Nat)
    (key : model.base.point ((w.native Registration.ox).val, (w.native Registration.oy).val) =
      model.base.encode secret)
    (previous : model.base.decrypt secret (NativeRecord.coords w "%input_oldEscrow_ownerCtC1")
      (NativeRecord.coords w "%input_oldEscrow_ownerCtC2") =
      model.base.decrypt (w.exponent "%v141").val (NativeRecord.coords w "%input_oldEscrow_spenderCtC1")
        (NativeRecord.coords w "%input_oldEscrow_spenderCtC2")) :
    let n := (w.native NativeEscrow.balance).val
    let cost := (w.native NativeSupply.debit).val
    FullCircuit.Projections ctx hash w streams ∧ NativeMemo.Mask ctx w ∧
    cost ≤ n ∧ cost ≤ (w.native NativeSupply.current).val ∧
    model.base.decrypt secret (w.point "%v242") (w.point "%v246") = model.base.encode (n - cost) ∧
    model.base.decrypt (w.exponent "%v141").val (w.point "%v235") (w.point "%v239") =
      model.base.encode (n - cost) ∧
    (w.native NativeSupply.result).val = (w.native NativeSupply.current).val - cost := by
  obtain ⟨matched, layout⟩ := check_sound checked
  have same := Except.ok.inj (decoded.symm.trans matched)
  have actual : Layout steps := same.symm ▸ layout
  obtain ⟨_, _, ⟨⟨full, opening, record, owner⟩, memo, _⟩, _⟩ := actual
  exact ⟨FullCircuit.derive full sat, NativeMemo.derive full record memo sat,
    NativeOwner.copies_agree model full opening record owner sat secret key previous⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeProgram
