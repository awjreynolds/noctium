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

private def serialize (plan : Backend.Impact.Plan) (relation : Json) : Except String Json :=
  Compiler.nativePlanJsonChecked TargetProfile.selected321 `PrivateClaim PrivateClaim.state
    PrivateClaim.constructor compiledEntry plan Bool.false [] (some relation)

private def checkPlan (doc : Json) : Except String Unit := do
  let symbols ← NativeStateJson.decode doc
  unless symbols == symbolicPlan do throw "wrong PrivateClaim operation stream"

private def replay (planBytes relationBytes : ByteArray) : Except String Unit := do
  let .ok (plan, relation) := Backend.Zkir.lowerPrunedEntrypoint PrivateClaim.state compiledEntry
    | throw "production ZKIR lowering failed"
  let doc ← serialize plan relation
  unless (doc.compress ++ "\n").toUTF8 == planBytes && doc == planJson &&
      (relation.pretty ++ "\n").toUTF8 == relationBytes do
    throw "production lowering differs from the ledger-only emission"
  checkPlan doc
  unless (← NativeRelationJson.decode relation) == callProgram do
    throw "wrong PrivateClaim call relation"

  -- Malformed headers and metadata must fail the strict decoder.
  for changed in [{plan with reads := plan.reads.reverse}, {plan with guards := plan.guards.reverse}] do
    if (NativeStateJson.decode (← serialize changed relation)).isOk then
      throw "accepted changed PrivateClaim read or guard order"

  -- Syntactically valid changes must decode to a different program.
  for (index, op) in ([(7, .index 1), (17, .index 2 Bool.false),
      (18, .push (.field (.ref "campaign"))), (20, .insert 1)] : List (Nat × Backend.Impact.Op)) do
    let changed ← serialize {plan with operations := plan.operations.set index op} relation
    discard <| NativeStateJson.decode changed
    if (checkPlan changed).isOk then throw s!"accepted changed PrivateClaim operation {index}"

def main (args : List String) : IO Unit := do
  let [directory] := args | throw <| IO.userError "expected a ledger-only PrivateClaim directory"
  let dir := System.FilePath.mk directory
  unless (← dir.readDir).size == 3 do throw <| IO.userError "expected exactly three ledger artifacts"
  discard <| pinned dir "noctium.json"
    "e33208e7c23d9446cf1db66c69e6329f5296ab8afcac5fac555f054956a66f51"
  let plan ← pinned dir "PrivateClaim.claim.impact.json"
    "24dfcc5374cbe947f5418c5f1afb3dbb9a14c7c4a8cdf43b19114c306e8fee1c"
  let relation ← pinned dir "PrivateClaim.claim.zkir"
    "8053020c4aad988696b0e22938d14747404646b772e08421d61aa71da779717e"
  IO.ofExcept (replay plan relation)
  IO.println "PrivateClaim Impact checked 6 theorems, 3 ledger pins, 21 operations, 55 instructions and 6 refusals."
