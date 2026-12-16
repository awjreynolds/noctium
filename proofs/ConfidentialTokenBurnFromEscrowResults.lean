import proofs.ConfidentialTokenBurnFromEscrowGroups

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeEscrow

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness Holds ValidPoint)
open ConfidentialTokenMintRelation (Row)
open NativeSupply (debit current negative result)

def balance := "%input_$helper18"
def remainder := "%v155"
def mask := "%v255"

def producers : List Row :=
  [.scalar (.bits (.reference balance) 128),
   .scalar (.add (.reference balance) (.reference negative) remainder),
   .scalar (.bits (.reference remainder) 128),
   .intoCoordinates "%v235" "%v266" "%v267",
   .intoCoordinates "%v239" "%v268" "%v269",
   .intoCoordinates "%v242" "%v270" "%v271",
   .intoCoordinates "%v246" "%v272" "%v273",
   .intoCoordinates "%v247" "%v274" "%v275",
   .scalar (.add (.reference remainder) (.reference mask) "%v276")]

private def decodeProducer (raw : Lean.Json) : Except String Row := do
  if (← NativeRelationJson.stringField raw "op") == "into_coordinates" then
    NativeRelationJson.exactFields raw ["op", "point", "outputs"]
    let #[x, y] ← NativeRelationJson.arrayField raw "outputs" | throw "expected two coordinates"
    return .intoCoordinates (← NativeRelationJson.stringField raw "point") (← x.getStr?) (← y.getStr?)
  return .scalar (← NativeRelationJson.decodeInstruction raw)

def checkProducers (instructions : Array Lean.Json) : Except String Unit := do
  unless instructions.size == 669 do throw "unexpected burnFrom size"
  let indices := [367, 377, 378] ++ List.range' 482 6
  let decoded ← indices.mapM fun i => do
    let some row := instructions[i]? | throw "missing burnFrom producer"
    decodeProducer row
  unless decoded == producers do throw "burnFrom escrow producers differ"

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR"
    | throw (IO.userError "provide fresh token artifacts via the transfer replay")
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  let relation ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let body ← IO.ofExcept (NativeRelationJson.arrayField relation "instructions")
  IO.ofExcept (checkProducers body)
  let reject := fun (i : Nat) (key : String) (v : Lean.Json) => do
    if (checkProducers (body.set! i (body[i]!.setObjVal! key v))).isOk then
      throw (IO.userError s!"accepted modified escrow producer at {i}")
  reject 377 "b" (.str debit)
  reject 378 "bits" (Lean.toJson 129)
  reject 482 "point" (.str "%v242")
  reject 487 "b" (.str "%v256")

def points (w : Witness) : List (Nat × Nat) :=
  [w.point "%v235", w.point "%v239", w.point "%v242", w.point "%v246", w.point "%v247"]

/-- The same debit reduces the private balance and public supply. The last
record field adds the low mask limb in the native field. The origin of the
points, private balance and mask is outside these selected constraints. -/
theorem produced_fields {ctx : EvalContext} {hash : Hash} {w : Witness}
    {streams : InputStreams} {observed : List (List Scalar)}
    (sat : CircuitSatisfies hash NativeSupply.fragment streams w.native observed)
    (holds : ∀ row ∈ producers, Holds ctx hash w row) :
    (w.native debit).val ≤ (w.native balance).val ∧
    (w.native debit).val ≤ (w.native current).val ∧
    w.native result = scalar ((w.native current).val - (w.native debit).val) ∧
    (∀ p ∈ points w, ValidPoint ctx p) ∧
    (resultFields w.native).map Fin.val =
      (points w).flatMap (fun p => [p.1, p.2]) ++
      [(scalar (((w.native balance).val - (w.native debit).val) + (w.native mask).val)).val] := by
  simp only [producers, List.forall_mem_cons, List.not_mem_nil, false_implies] at holds
  obtain ⟨initial, added, final, a, b, c, d, e, memo, _⟩ := holds
  have width := sat.instructions (.bits (.reference debit) 128) (by simp [NativeSupply.fragment])
  have neg := sat.instructions (.neg (.reference debit) negative) (by simp [NativeSupply.fragment])
  obtain ⟨fits, _, rest⟩ := NativeSupply.bounded_debit (cost := w.native debit)
    (initialValue := w.native balance) (negValue := w.native negative)
    (after := w.native remainder) width initial final neg added
  obtain ⟨enough, _, supply⟩ := NativeSupply.exact_debit sat
  refine ⟨fits, enough, supply, ?_, ?_⟩
  · simp only [points, List.forall_mem_cons]
    exact ⟨a.1, b.1, c.1, d.1, e.1, by simp⟩
  · change w.native "%v276" = scalar ((w.native remainder).val + (w.native mask).val) at memo
    have small : (w.native balance).val - (w.native debit).val < Field.modulus :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (w.native balance).isLt
    rw [rest, scalar_no_wrap _ small] at memo
    unfold points
    rw [← a.2, ← b.2, ← c.2, ← d.2, ← e.2, ← memo]
    rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeEscrow
