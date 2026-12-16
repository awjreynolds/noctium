import proofs.ConfidentialTokenBurnBalance
import proofs.ConfidentialTokenBurnGuards
import proofs.ConfidentialTokenBurnCaller

namespace OpenZeppelinPort.ConfidentialTokenBurn.NativeProgram

open Noctium Verification NativeRelation
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open ConfidentialTokenBurnFrom.FullCircuit (lift)
open ConfidentialTokenBurnFrom.NativeBytes (Block)
open ConfidentialTokenMintNativeMeaning (Witness)
open Circuit (decode decodeBytes)

private def block (b : Block) : List (Nat × Step) :=
  (List.range' b.inputOffset 32 2).zip ((List.range 32).map fun i =>
    .shared (.scalar (.input .private (b.byteName i)))) ++
  (List.range' (b.inputOffset + 1) 32 2).zip b.widths ++
  (List.range' b.roundsOffset 60).zip ((List.range 30).flatMap b.roundRows)

private def before := NativeOpening.opening "%v0" "%v3" NativeOpening.balance
  "%v228" "%v229" "%v230" "%v231" "%v232" "%v233" "%v234"
private def after := NativeOpening.opening "%v207" "%v211" NativeOpening.remainder
  "%v212" "%v213" "%v214" "%v215" "%v216" "%v235" "%v236"

/-- Disjoint positional expectations. The two opening width checks are
shared with the private input and subtraction fragments. -/
def indexed : List (Nat × Step) :=
  Circuit.readIndices.zip (ReadCircuit.fragment.instructions.map lift) ++
  Circuit.settlementIndices.zip (Settlement.fragment.instructions.map lift) ++
  block Circuit.identity ++ block Circuit.secret ++ block Circuit.seed ++
  [(202, .shared (.scalar (.input .private NativeOpening.balance))),
   (515, .shared (.scalar (.output (Circuit.caller.map Operand.reference))))] ++
  (List.range' 204 8).zip Balance.inputs ++
  [341,447,448,449].zip Balance.coordinates ++
  ([345,346] ++ List.range' 410 7).zip Balance.update ++
  (List.range' 338 3).zip Derivation.secretRows ++
  (List.range' 407 3).zip Derivation.seedRows ++
  [343,344].zip (NativeOpening.debitRows.drop 2) ++
  (203 :: List.range' 436 8).zip before ++
  (List.range' 417 5 ++ List.range' 444 3).zip after.tail ++
  (List.range' 212 4 ++ List.range' 427 9).zip Guards.rows ++
  [276,277].zip NativeCaller.identityRows ++ (List.range' 422 5).zip NativeCaller.limbRows

def expected : List Step := (List.range 516).filterMap fun i => indexed.lookup i

abbrev Layout (steps : List Step) : Prop :=
  steps = expected ∧ steps.length = 516 ∧ NativeCaller.Layout steps ∧ Guards.Layout steps ∧
  Circuit.Layout steps ∧
  Derivation.Layout steps ∧ NativeOpening.Layout steps ∧ Balance.Layout steps

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  match decodeBytes bytes with
  | .ok steps => decide (Layout steps)
  | .error _ => Bool.false

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    ∃ steps, decodeBytes bytes = .ok steps ∧ Layout steps := by
  unfold check at checked
  split at checked
  · exact ⟨_, by assumption, of_decide_eq_true checked⟩
  · contradiction

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burn.zkir"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let steps ← IO.ofExcept (decodeBytes bytes)
  unless (indexed.map Prod.fst).mergeSort == List.range 516 do
    throw <| IO.userError "missing or repeated direct burn row"
  for (i, row) in indexed do
    unless steps[i]? == some row do throw <| IO.userError s!"unexpected direct burn row {i}"
  unless check bytes do throw <| IO.userError "wrong direct burn layout"
  let json ← IO.ofExcept (ArtifactBytes.parseWithLimit (96 * 1024) bytes)
  let root ← IO.ofExcept json.getObj?
  let body ← IO.ofExcept (NativeRelationJson.arrayField json "instructions")
  for (i, key, v) in [(11, "bits", Lean.toJson 9), (203, "bits", Lean.toJson 247),
      (204, "inputs", Lean.toJson ["%input_balanceC1Y", "%input_balanceC1X"]),
      (278, "a", .str "0x01"), (340, "native", .str "%v134"),
      (343, "b", .str "%input_value"), (345, "native", .str "%v138"),
      (407, "inputs", Lean.toJson ["%input_$helper8_byte_31", "%v131", "0x00", "0x01"]),
      (410, "scalar", .str "%v135"), (413, "a", .str "%v0"), (417, "a", .str "%v0"),
      (422, "b", .str "%v70"), (427, "b", .str "%v0"), (431, "input", .str "%v135"),
      (436, "a", .str "%v207"), (448, "point", .str "%v211"),
      (495, "bit", .str "%input_isInitialized"), (514, "guard", .str "0x00")] do
    let some row := body[i]? | throw <| IO.userError "missing mutation target"
    let changed := body.set! i (row.setObjVal! key v)
    let decoded ← IO.ofExcept (decode (.obj (root.insert "instructions" (.arr changed))))
    if decide (Layout decoded) then throw <| IO.userError s!"accepted changed direct burn row {i}"
  let bad := body.set! 515 (body[515]!.setObjVal! "vals" (Lean.toJson Circuit.caller.reverse))
  for altered in [json.setObjVal! "instructions" (.arr bad),
      json.setObjVal! "instructions" (.arr body.pop),
      json.setObjVal! "do_communications_commitment" (.bool Bool.false)] do
    if (decode altered).isOk then throw <| IO.userError "accepted invalid direct burn structure"
  IO.println "Direct burn verified 516 typed rows, 18 well-typed mutations and 3 structural changes rejected"

end OpenZeppelinPort.ConfidentialTokenBurn.NativeProgram
