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

def main (args : List String) : IO Unit := do
  let [profile, callerPlan, callerCall, mintPlan, mintCall] := args | throw (IO.userError "expected paths")
  let profile ← readBytes profile
  let build (source : String) : BuildIdentity := ⟨source, "", "", "", "", "", "", "", profile, [], ""⟩
  let caller : Presented := ⟨build "caller", "caller", ← readBytes callerPlan, ← readBytes callerCall⟩
  let mint : Presented := ⟨build "mint", "mint", ← readBytes mintPlan, ← readBytes mintCall⟩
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
    throw (IO.userError "fresh artifact bytes failed positive check")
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
  IO.println "Fresh artifact bytes passed with matching fixture authorities; seven adverse cases refused."
