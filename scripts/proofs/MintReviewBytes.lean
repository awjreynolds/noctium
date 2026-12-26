import proofs.ConfidentialTokenMintDeploymentBoundary

open Noctium Verification OpenZeppelinPort
open ArtifactCertificate (Authority BuildIdentity selectedProfile)
open ConfidentialTokenMintDeploymentBoundary
open ConfidentialTokenMintCertifiedPair (Expected)
open ConfidentialTokenMintPair (Endpoint Review)

private def readBytes (path : String) : IO ArtifactBytes.Bytes :=
  return (← IO.FS.readBinFile path).data.toList

private def reportAuthority (presented : Presented) : Authority :=
  ⟨presented.build, presented.plan, presented.call, []⟩

private def fileDigest (bytes : ArtifactBytes.Bytes) : String :=
  EntryPointHash.sha256Hex (ByteArray.mk bytes.toArray)

private def checkOperation (operation : Lean.Json) (role : String)
    (profile plan call : ArtifactBytes.Bytes) : Except String Unit := do
  unless (← operation.getObjValAs? String "entrypoint") == role &&
      (← operation.getObjValAs? String "impactSha256") == fileDigest plan &&
      (← operation.getObjValAs? String "circuitSha256") == fileDigest call &&
      (← operation.getObjValAs? String "profileSha256") == fileDigest profile do
    throw s!"recorded {role} artifact identity mismatch"

private def recordedRevision (report : ArtifactBytes.Bytes) (trustedSha256 : String)
    (profile callerPlan callerCall mintPlan mintCall : ArtifactBytes.Bytes) :
    Except String String := do
  unless fileDigest report == trustedSha256 do throw "recorded mint report digest mismatch"
  let data ← ArtifactBytes.parse report
  let #[caller, _, mint] ← (← data.getObjVal? "operations").getArr? |
    throw "expected recorded caller, registration and mint rows"
  checkOperation caller "claimMint" profile callerPlan callerCall
  checkOperation mint "mint" profile mintPlan mintCall
  data.getObjValAs? String "compilerRevision"

def main (args : List String) : IO Unit := do
  let (recorded, paths) := match args with
    | "--recorded" :: report :: trustedSha256 :: paths => (some (report, trustedSha256), paths)
    | paths => (none, paths)
  let [profile, callerPlan, callerCall, mintPlan, mintCall] := paths |
    throw (IO.userError ("expected [--recorded REPORT TRUSTED_SHA256] " ++
      "PROFILE CALLER_PLAN CALLER_CALL MINT_PLAN MINT_CALL"))
  let profile ← readBytes profile
  let callerPlan ← readBytes callerPlan
  let callerCall ← readBytes callerCall
  let mintPlan ← readBytes mintPlan
  let mintCall ← readBytes mintCall
  let (callerRevision, mintRevision) ← match recorded with
    | none => pure ("caller", "mint")
    | some (report, pin) =>
      let bytes ← readBytes report
      let compare := recordedRevision bytes pin
      let changed (file : ArtifactBytes.Bytes) := file ++ [32]
      let revision ← IO.ofExcept (compare profile callerPlan callerCall mintPlan mintCall)
      for (label, result) in [
          ("report digest",
            recordedRevision bytes (pin ++ "0") profile callerPlan callerCall mintPlan mintCall),
          ("target", compare (changed profile) callerPlan callerCall mintPlan mintCall),
          ("caller plan", compare profile (changed callerPlan) callerCall mintPlan mintCall),
          ("caller circuit", compare profile callerPlan (changed callerCall) mintPlan mintCall),
          ("mint plan", compare profile callerPlan callerCall (changed mintPlan) mintCall),
          ("mint circuit", compare profile callerPlan callerCall mintPlan (changed mintCall))] do
        if result.isOk then throw (IO.userError s!"the recorded run accepted a changed {label}")
      pure (revision, revision)
  let build (source : String) : BuildIdentity := ⟨source, "", "", "", "", "", "", "", profile, [], ""⟩
  let caller : Presented := ⟨build callerRevision, callerRevision, callerPlan, callerCall⟩
  let mint : Presented := ⟨build mintRevision, mintRevision, mintPlan, mintCall⟩
  let callerEndpoint : Endpoint := ⟨[1], [1], selectedProfile.name, "claimMint"⟩
  let mintEndpoint : Endpoint := ⟨[2], [2], selectedProfile.name, "mint"⟩
  let review : Review := ⟨callerEndpoint, mintEndpoint, [1]⟩
  let expected : Expected := ⟨review, reportAuthority caller, reportAuthority mint⟩
  let installed (expected : Expected) (endpoint : Endpoint) : Option Authority :=
    if endpoint = callerEndpoint then some expected.caller
    else if endpoint = mintEndpoint then some expected.mint else none
  let callerWhitespace : Presented := {caller with plan := caller.plan ++ [32]}
  let repinnedCaller : Expected := {expected with caller := reportAuthority callerWhitespace}
  let mintRoleSubstitution : Presented := {mint with call := caller.call}
  let repinnedMint : Expected := {expected with mint := reportAuthority mintRoleSubstitution}
  let badProfile : Presented := {mint with build := {mint.build with profileBytes := []}}
  let repinnedProfile : Expected := {expected with mint := reportAuthority badProfile}
  unless check expected (installed expected) caller mint do
    throw (IO.userError "artifact bytes failed positive check")
  for (label, accepted) in [
      ("changed installed caller authority", check expected (installed repinnedCaller) caller mint),
      ("changed caller build", check expected (installed expected)
        {caller with build := {caller.build with sourceCommit := "other"}} mint),
      ("changed source identity", check expected (installed expected) {caller with sourceIdentity := "other"} mint),
      ("changed installed mint authority", check expected (installed repinnedMint) caller mint),
      ("repinned caller whitespace", check repinnedCaller (installed repinnedCaller) callerWhitespace mint),
      ("repinned caller relation in mint slot", check repinnedMint (installed repinnedMint) caller mintRoleSubstitution),
      ("repinned wrong target", check repinnedProfile (installed repinnedProfile) caller badProfile)] do
    if accepted then throw (IO.userError label)
  if recorded.isSome then
    IO.println ("Both operations match the artifact digests of the recorded run. " ++
      "Six association and seven fixture controls refused.")
  else
    IO.println "Fresh artifact bytes passed with matching fixture authorities; seven adverse cases refused."
