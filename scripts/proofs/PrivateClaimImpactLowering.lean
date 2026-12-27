import proofs.PrivateClaimImpactLowering

open Lean Noctium Noctium.PrivateClaimImpactLowering
open Noctium.Verification Noctium.PrivateClaimNativeState

run_cmd do
  let env ← getEnv
  for root in [``plan_and_boundaries, ``plan_lowered, ``checked,
      ``PrivateClaimImpactLowering.operations, ``decoded, ``emitted] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing PrivateClaim Impact theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

-- Public ledger-only pins from private-claim-ledger-review-2026-12-18.json.
private def pinned (dir : System.FilePath) (name digest : String) : IO ByteArray := do
  let bytes ← IO.FS.readBinFile (dir / name)
  unless EntryPointHash.sha256Hex bytes == digest do
    throw <| IO.userError s!"unexpected PrivateClaim digest for {name}"
  return bytes

private def serialize (plan : Backend.Impact.Plan) : Except String Json :=
  Compiler.nativePlanJsonChecked TargetProfile.current `PrivateClaim PrivateClaim.state
    PrivateClaim.constructor compiledEntry plan Bool.false

private def checkPlan (doc : Json) : Except String Unit := do
  let symbols ← NativeStateJson.decode doc
  unless symbols == symbolicPlan do throw "wrong PrivateClaim operation stream"

private def replay (planBytes relationBytes : ByteArray) : Except String Unit := do
  let .ok (plan, relation) := Backend.Zkir.lowerPrunedEntrypoint PrivateClaim.state compiledEntry
    | throw "production ZKIR lowering failed"
  let doc ← serialize plan
  unless (doc.compress ++ "\n").toUTF8 == planBytes && doc == planJson &&
      (relation.pretty ++ "\n").toUTF8 == relationBytes do
    throw "production lowering differs from the ledger-only emission"
  NativeRelationJson.refuseLayouts (fun raw => (checkPlan raw).isOk) doc
  unless (← NativeRelationJson.decode relation) == callProgram do
    throw "wrong PrivateClaim call relation"

  -- Malformed headers and metadata must fail the strict decoder.
  for changed in [{plan with reads := plan.reads.reverse}, {plan with guards := plan.guards.reverse}] do
    if (NativeStateJson.decode (← serialize changed)).isOk then
      throw "accepted changed PrivateClaim read or guard order"

  let ctor := doc.getObjValD "constructor"
  let initializers ← (ctor.getObjValD "initializers").getArr?
  for changed in [json% {"parameters": [], "initializers": []},
      ctor.setObjVal! "initializers" (.arr initializers.reverse)] do
    let .error "unexpected claim constructor" :=
      NativeStateJson.decode (doc.setObjVal! "constructor" changed) |
      throw "wrong refusal for a changed PrivateClaim constructor"

  -- Syntactically valid changes must decode to a different program.
  for (index, op) in ([(7, .index 1), (17, .index 2 Bool.false),
      (18, .push (.field (.ref "campaign"))), (20, .insert 1)] : List (Nat × Backend.Impact.Op)) do
    let changed ← serialize {plan with operations := plan.operations.set index op}
    discard <| NativeStateJson.decode changed
    if (checkPlan changed).isOk then throw s!"accepted changed PrivateClaim operation {index}"

def main (args : List String) : IO Unit := do
  let [directory] := args | throw <| IO.userError "expected a ledger-only PrivateClaim directory"
  let dir := System.FilePath.mk directory
  unless (← dir.readDir).size == 3 do throw <| IO.userError "expected exactly three ledger artifacts"
  discard <| pinned dir "noctium.json"
    "2714222dcfb61ba9b431ba4e368fb4da98f0f7724ce33130a12cbe54bb0a86c3"
  let plan ← pinned dir "PrivateClaim.claim.impact.json"
    "10687203246deb3a9ecbcdd0260094edd0b717c62d4061da08f5611d606b6a65"
  let relation ← pinned dir "PrivateClaim.claim.zkir"
    "5eff684bae68dafcd4cee2037e1368c39e84e1f7af3d40188d4bb14226b59eb2"
  IO.ofExcept (replay plan relation)
  IO.println "PrivateClaim Impact checked 6 theorems, 3 ledger pins, 21 operations, 55 instructions and 12 refusals."
