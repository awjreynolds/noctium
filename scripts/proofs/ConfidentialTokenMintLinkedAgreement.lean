import proofs.ConfidentialTokenMintProcessorCases
import proofs.ConfidentialTokenMintProcessorStatement
import proofs.ConfidentialTokenClaimObservation

/-! Replay each verified call and reconstruct both public header fields.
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

private def preview (json : Json) (entryName : String) : Except String
    (ImpactPreviewGas.CostModel × ImpactPreviewBinding.Metadata × CallTranscripts (List Scalar)) := do
  let cost : ImpactPreviewGas.CostModel :=
    ⟨← json.getObjValAs? Nat "noopConstant", ← json.getObjValAs? Nat "noopCoefficient"⟩
  let active ← groups (← json.getObjVal? "activeGroups")
  let (g, gm, rest) ← partition (← json.getObjVal? "guaranteed") active
  let (f, fm, trailing) ← partition (← json.getObjVal? "fallible") rest
  unless trailing.isEmpty do throw "unassigned active operations"
  let metadata : ImpactPreviewBinding.Metadata :=
    ⟨← raw json "address", ← raw json "entryPoint", gm, fm, ← raw json "parentPedersen"⟩
  unless metadata.entryPoint == entryName.toUTF8 do throw "wrong linked entrypoint"
  return (cost, metadata, ⟨g, f⟩)

private def commitment (sidecar : String) (opening : Scalar) (args : List Scalar) : IO Scalar := do
  let inputs := (opening :: args).map (fun x => nativeHex x.val)
  let response ← request sidecar (if args.isEmpty then
    Json.mkObj [("op", toJson "callerCommitment"), ("opening", toJson (nativeHex opening.val))]
    else Json.mkObj [("op", toJson "mintCommitment"), ("inputs", toJson inputs)])
  IO.ofExcept (field (← IO.ofExcept (response.getObjVal? "native")))

private def rebuild (cost : ImpactPreviewGas.CostModel) (metadata : ImpactPreviewBinding.Metadata)
    (call : CallTranscripts (List Scalar)) (activity : List (Option Nat))
    (digest : Scalar) : Option (List Scalar) := do
  let after ← previewCall cost call activity
  let header ← ImpactPreviewBinding.header metadata after digest
  ImpactCallStatement.publicInputs id header after

private def checkCaller (sidecar : String) (zkir : ArtifactBytes.Bytes) (json : Json)
    (activity : List (Option Nat)) (verified : List Scalar) : IO (List Nat) := do
  let tape := fun key => IO.ofExcept do fields (← json.getObjVal? key)
  let pub ← tape "publicTape"
  let priv ← tape "privateTape"
  let active ← tape "activeTape"
  let expected ← IO.ofExcept (groups (← IO.ofExcept (json.getObjVal? "activeGroups")))
  unless pub.length == 2 && expected.length == 15 &&
      activity.all Option.isNone do throw (IO.userError "unexpected caller tapes")
  let req ← needed (ConfidentialTokenClaimBinding.requestOf priv) "invalid caller request"
  let opening :: args := req.preimage.map scalar | throw (IO.userError "empty preimage")
  let target ← needed pub[0]? "missing target"
  let digest ← commitment sidecar opening args
  let run := fun p w d => ConfidentialTokenClaimProcessor.replay zkir p w active (req.preimage.map scalar) d
  let final ← needed (run pub priv digest) "caller processor rejected linked case"
  let binding ← IO.ofExcept (field (← IO.ofExcept (json.getObjVal? "bindingInput")))
  let comm ← IO.ofExcept (field (← IO.ofExcept (json.getObjVal? "communicationsCommitment")))
  unless final.groups == expected && final.skips == activity &&
      [binding, comm] ++ final.groups.flatten == verified do
    throw (IO.userError "caller processor differs from verified statement")
  let bump := fun x : Scalar => scalar (x.val + 1)
  let destination ← IO.ofExcept (bytes (← IO.ofExcept (json.getObjVal? "mintAddress")))
  let expectedDigest ← IO.ofExcept (field (← IO.ofExcept (json.getObjVal? "mintCommitment")))
  let matchesTarget := ConfidentialTokenClaimObservation.matchesMint pub final.groups
  unless digest == expectedDigest && matchesTarget destination expectedDigest do
    throw (IO.userError "caller route, selector or commitment differs from mint")
  let first :: rest := destination | throw (IO.userError "empty mint address")
  let claim ← needed final.groups[7]? "missing claim"
  let selector ← needed claim[9]? "missing selector"
  let changed := final.groups.set 7 (claim.set 9 (bump selector))
  if matchesTarget ((first ^^^ 1) :: rest) expectedDigest ||
      matchesTarget destination (bump expectedDigest) ||
      ConfidentialTokenClaimObservation.matchesMint pub changed destination expectedDigest then
    throw (IO.userError "changed public claim accepted")
  let acceptsCase := fun p w d => (run p w d).any (fun s => s.groups == expected && s.skips == activity)
  if acceptsCase pub (priv.set 33 (bump (scalar req.value))) digest ||
      acceptsCase pub (priv.set 1 (scalar 256)) digest || acceptsCase pub priv (bump digest) ||
      acceptsCase (pub.set 0 (bump target)) priv digest || acceptsCase pub.tail priv digest then
    throw (IO.userError "caller accepted changed inputs")
  for bad in [priv.tail, priv ++ [zero], priv.set 0 zero, priv.set 1 (scalar 256),
      priv.set 32 (scalar 256), priv.set 33 (scalar (2 ^ 128))] do
    if (ConfidentialTokenClaimBinding.requestOf bad).isSome then
      throw (IO.userError "accepted malformed caller request")
  IO.println "Lean/Rust claimMint case: 208 rows, 43 fields, 15 skips"
  return ConfidentialTokenClaimBinding.operands final

def checkLinked (sidecar : String) (artifact casePath : System.FilePath) : IO (List Nat) := do
  let zkir := (← IO.FS.readBinFile artifact).data.toList
  let caller := casePath.fileName == some "claim-linked.json"
  unless caller || casePath.fileName == some "mint-linked.json" do
    throw (IO.userError "unknown linked case")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile casePath))
  let (cost, metadata, call) ← IO.ofExcept (preview json (if caller then "claimMint" else mintEntry.name))
  let args ← IO.ofExcept (fields (← IO.ofExcept (json.getObjVal? "headerInputs")))
  let opening ← IO.ofExcept (field (← IO.ofExcept (json.getObjVal? "opening")))
  let activity ← IO.ofExcept (skips (← IO.ofExcept (json.getObjVal? "proofSkips")))
  let verified ← IO.ofExcept (fields (← IO.ofExcept (json.getObjVal? "proofPublicFields")))
  unless args.length == (if caller then 0 else 3) && opening != zero &&
      activity.length == (if caller then 15 else 75) && verified.length == (if caller then 43 else 300) do
    throw (IO.userError "wrong linked mint input shape or zero opening")
  let digest ← commitment sidecar opening args
  let result := rebuild cost metadata call activity
  unless result digest == some verified do
    throw (IO.userError "reconstructed preview differs from the verified statement")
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
  if caller then
    let inputs ← checkCaller sidecar zkir json activity verified
    IO.println "linked claimMint: rebuilt both headers and 43 verified fields, parent and opening controls passed"
    return inputs
  unless ConfidentialTokenMintProcessorWhole.checkedArtifact zkir do
    throw (IO.userError "unexpected mint relation")
  match decoded : ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir) with
  | .error reason => throw (IO.userError reason)
  | .ok p => runCase sidecar p decoded json
  IO.println "linked mint: rebuilt both headers and 300 verified fields, parent and opening controls passed"
  return opening.val :: args.map Fin.val

/-- Only the single-owner offline fixture has both private cases. -/
def checkPair (sidecar : String) (mint caller cases : System.FilePath) : IO Unit := do
  let expected ← checkLinked sidecar mint (cases / "mint-linked.json")
  let observed ← checkLinked sidecar caller (cases / "claim-linked.json")
  unless observed.length == 4 && observed == expected do
    throw (IO.userError "caller operands differ from the mint opening and arguments")
  IO.println "linked pair: caller hash operands match the mint opening, recipient and amount"

end OpenZeppelinPort.ConfidentialTokenMintLinkedAgreement

def main (args : List String) : IO Unit := do
  match args with
  | [sidecar, artifact, casePath] =>
    discard <| OpenZeppelinPort.ConfidentialTokenMintLinkedAgreement.checkLinked sidecar artifact casePath
  | ["--pair", sidecar, mint, caller, cases] =>
    OpenZeppelinPort.ConfidentialTokenMintLinkedAgreement.checkPair sidecar mint caller cases
  | _ => throw (IO.userError "expected a single owner case or an offline proof pair")
