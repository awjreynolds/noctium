import proofs.LedgerReadTranscript
import tests.UInt128BoundProbe
import tests.NestedRecordKeyByteValues

open Noctium Noctium.Verification NativeRelation LedgerReadTranscript
open Noctium.Backend.LedgerReadOptimization

run_cmd do
  for root in [``uint_equivalent, ``record_equivalent] do
    let axioms ← Lean.collectAxioms root
    Lean.logInfo m!"{root} axioms: {axioms}"
    for name in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "unapproved axiom {name} in {root}"

private def maximum : List UInt8 := List.replicate 16 255
private def supply : List Scalar := [scalar 12, one, scalar 16, scalar (2^128 - 1)]

example : UIntRead [[], supply] 1 maximum := by unfold UIntRead; decide
example : ¬ UIntRead [[], supply] 0 maximum := by unfold UIntRead; decide
example : ¬ UIntRead [supply] 0 (maximum.drop 1) := by unfold UIntRead; decide
example : ¬ UIntRead [supply] 0 (0 :: maximum.drop 1) := by unfold UIntRead; decide
example : ¬ UIntRead [[scalar 12, one, scalar 16, scalar (2^128)]] 0 maximum := by
  unfold UIntRead
  decide

private def certificate : Backend.LedgerReadBound.RecordCertificate :=
  ⟨"profiles", "profile", [1,33], [("label",8),("high",16),("low",248)], 1⟩
private def chunks : List (List UInt8) := [[3], [1,2], List.replicate 31 0]
private def group : List Scalar := [12,2,1,33,3,513,0].map scalar

example : RecordRead [[],group] certificate chunks := by unfold RecordRead; decide
example : ¬ RecordRead [group,[]] certificate chunks := by unfold RecordRead; decide
example : ¬ RecordRead [[],group] certificate [[3],[2,1],List.replicate 31 0] := by
  unfold RecordRead
  decide
example : ¬ RecordRead [[],group] certificate [[3],[1,2],List.replicate 30 0] := by
  unfold RecordRead
  decide
example : ¬ RecordRead [[],group] certificate [[3],[1,2]] := by unfold RecordRead; decide

-- Check the retained group index against both strict and optimized decodes.
#guard match lower UInt128BoundProbe "readSupply" "totalSupply" "current" with
  | .error _ => Bool.false
  | .ok op => [op.strict, op.optimized].all fun raw =>
    match NativeRelationJson.decode raw with
    | .error _ => Bool.false
    | .ok p => (impactRows p)[op.popeqGroup]? == some (.immediate one, uintPopeq op.proofInput)

#guard match lowerRecordMap NestedRecordKeyByteValues "lookup" "profile" with
  | .error _ => Bool.false
  | .ok op => [op.strict, op.optimized].all fun raw =>
    match NativeRelationJson.decodeScalarCall raw with
    | .error _ => Bool.false
    | .ok p => (impactRows p.body)[op.certificate.popeqGroup]? ==
        some (.immediate one, recordPopeq op.certificate)

private def lookup (dir : String) : IO Lean.Json := do
  let raw ← IO.FS.readFile (dir ++ "/noctium.json")
  let result : Except String Lean.Json := do
    let contracts ← (← (← Lean.Json.parse raw).getObjVal? "contracts").getArr?
    let [contract] := contracts.toList | throw "expected one record contract"
    let entries ← (← contract.getObjVal? "entrypoints").getArr?
    let [operation] := entries.toList.filter (fun j =>
      (j.getObjValAs? String "name").toOption == some "lookup")
      | throw "expected one lookup"
    return operation
  IO.ofExcept result

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected record artifact root")
  let op ← IO.ofExcept (lowerRecordMap NestedRecordKeyByteValues "lookup" "profile")
  let stem := "/NestedRecordKeyByteValues.lookup"
  let raw := dir ++ "/raw"
  let checked := dir ++ "/checked"
  for (path, expected) in [(raw, op.strict), (checked, op.optimized)] do
    unless (← IO.FS.readFile (path ++ stem ++ ".zkir")) == expected.pretty ++ "\n" do
      throw (IO.userError "record lookup differs from certified relation")
  unless (← IO.FS.readBinFile (raw ++ stem ++ ".impact.json")) ==
      (← IO.FS.readBinFile (checked ++ stem ++ ".impact.json")) do
    throw (IO.userError "record lookup Impact changed")
  let cert := op.certificate
  let expected := Lean.Json.mkObj [
    ("stateMap", .str cert.stateName), ("destination", .str cert.destination),
    ("popeqGroup", Lean.toJson cert.popeqGroup), ("fieldWidths", Lean.toJson cert.fieldWidths),
    ("chunks", Lean.toJson (cert.chunks.map fun (name, width) =>
      Lean.Json.mkObj [("input", .str name), ("bits", Lean.toJson width)]))]
  unless ((← lookup raw).getObjVal? "ledgerReadBound").toOption.isNone &&
      ((← lookup checked).getObjVal? "ledgerReadBound").toOption == some expected do
    throw (IO.userError "record lookup manifest differs from certificate")
  IO.println s!"Record lookup verified group {cert.popeqGroup} and {cert.chunks.length} chunk bounds"
