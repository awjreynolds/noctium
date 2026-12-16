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
