import proofs.ConfidentialTokenMintProcessorCases
import proofs.ConfidentialTokenMintProcessorStatement

/-! Compare the verified callee of one linked proof pair with the typed
mint processor and a fresh reconstruction of both public header fields.
Read the private case only inside the replay's temporary directory. -/

namespace OpenZeppelinPort.ConfidentialTokenMintLinkedAgreement

open Lean Noctium Noctium.Verification NativeRelation
open ImpactCallPreview
open ConfidentialTokenMintProcessorAgreement
open ConfidentialTokenMintSupply (mintEntry)

private def raw (json : Json) (key : String) : Except String ByteArray := do
  let data ← bytes (← json.getObjVal? key)
  return ByteArray.mk (data.map UInt8.ofNat).toArray

private def partition (json : Json) (remaining : List (List Scalar)) :
    Except String (Option (Transcript (List Scalar)) ×
      Option ImpactPreviewBinding.PartitionMetadata × List (List Scalar)) := do
  if json == Json.null then return (none, none, remaining)
  let count ← json.getObjValAs? Nat "operationCount"
  unless count ≤ remaining.length do throw "partition exceeds the active program"
  let part : Transcript (List Scalar) :=
    ⟨remaining.take count, ← json.getObjValAs? Nat "computeTime"⟩
  let metadata : ImpactPreviewBinding.PartitionMetadata := {
    readTime := ← json.getObjValAs? Nat "readTime"
    bytesWritten := ← json.getObjValAs? Nat "bytesWritten"
    bytesDeleted := ← json.getObjValAs? Nat "bytesDeleted"
    effects := ← raw json "effects" }
  return (some part, some metadata, remaining.drop count)

private def preview (json : Json) : Except String
    (ImpactPreviewGas.CostModel × ImpactPreviewBinding.Metadata × CallTranscripts (List Scalar)) := do
  let cost : ImpactPreviewGas.CostModel :=
    ⟨← json.getObjValAs? Nat "noopConstant", ← json.getObjValAs? Nat "noopCoefficient"⟩
  let active ← groups (← json.getObjVal? "activeGroups")
  let (g, gm, rest) ← partition (← json.getObjVal? "guaranteed") active
  let (f, fm, trailing) ← partition (← json.getObjVal? "fallible") rest
  unless trailing.isEmpty do throw "unassigned active operations"
  let metadata : ImpactPreviewBinding.Metadata :=
    ⟨← raw json "address", ← raw json "entryPoint", gm, fm, ← raw json "parentPedersen"⟩
  unless metadata.entryPoint == mintEntry.name.toUTF8 do throw "wrong linked mint entrypoint"
  return (cost, metadata, ⟨g, f⟩)

private def commitment (sidecar : String) (opening : Scalar) (args : List Scalar) : IO Scalar := do
  let inputs := (opening :: args).map (fun x => nativeHex x.val)
  let response ← request sidecar (Json.mkObj [("op", toJson "mintCommitment"),
    ("inputs", toJson inputs)])
  IO.ofExcept (field (← IO.ofExcept (response.getObjVal? "native")))

private def rebuild (cost : ImpactPreviewGas.CostModel) (metadata : ImpactPreviewBinding.Metadata)
    (call : CallTranscripts (List Scalar)) (activity : List (Option Nat))
    (digest : Scalar) : Option (List Scalar) := do
  let after ← previewCall cost call activity
  let header ← ImpactPreviewBinding.header metadata after digest
  ImpactCallStatement.publicInputs id header after

def checkLinked (sidecar : String) (artifact casePath : System.FilePath) : IO Unit := do
  let zkir := (← IO.FS.readBinFile artifact).data.toList
  unless ConfidentialTokenMintProcessorWhole.checkedArtifact zkir do
    throw (IO.userError "unexpected mint relation")
  let p ← IO.ofExcept (ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir))
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile casePath))
  let (cost, metadata, call) ← IO.ofExcept (preview json)
  let args ← IO.ofExcept (fields (← IO.ofExcept (json.getObjVal? "headerInputs")))
  let opening ← IO.ofExcept (field (← IO.ofExcept (json.getObjVal? "opening")))
  let activity ← IO.ofExcept (skips (← IO.ofExcept (json.getObjVal? "proofSkips")))
  let verified ← IO.ofExcept (fields (← IO.ofExcept (json.getObjVal? "proofPublicFields")))
  unless args.length == 3 && opening != zero && activity.length == 75 && verified.length == 300 do
    throw (IO.userError "wrong linked mint input shape or zero opening")
  let digest ← commitment sidecar opening args
  let result := rebuild cost metadata call activity
  unless result digest == some verified do
    throw (IO.userError "reconstructed preview differs from the verified callee statement")
  let changed := { metadata with
    parentPedersen := metadata.parentPedersen.set! 0 (metadata.parentPedersen[0]! ^^^ 1) }
  let different ← needed (rebuild cost changed call activity digest) "changed parent did not serialize"
  unless different.head? != verified.head? && different.tail == verified.tail do
    throw (IO.userError "parent change did not isolate the binding field")
  let other ← commitment sidecar (scalar (opening.val + 1)) args
  let altered ← needed (result other) "changed commitment did not serialize"
  unless altered.head? == verified.head? && altered[1]? != verified[1]? &&
      altered.drop 2 == verified.drop 2 do
    throw (IO.userError "opening change did not isolate the commitment field")
  runCase sidecar p json
  IO.println "linked mint: rebuilt both headers and 300 verified fields, parent and opening controls passed"

end OpenZeppelinPort.ConfidentialTokenMintLinkedAgreement

def main (args : List String) : IO Unit := do
  let [sidecar, artifact, casePath] := args
    | throw (IO.userError "expected sidecar, mint relation and linked case")
  OpenZeppelinPort.ConfidentialTokenMintLinkedAgreement.checkLinked sidecar artifact casePath
