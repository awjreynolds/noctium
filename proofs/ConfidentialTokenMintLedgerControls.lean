import proofs.ConfidentialTokenMintImpactMachine
import proofs.ConfidentialTokenMintTranscript

namespace OpenZeppelinPort.ConfidentialTokenMintLedgerControls

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintCandidate ConfidentialTokenMintAssignment
open ConfidentialTokenMintRunExamples ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintTranscript ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactPlan (Plan)

/-- Rebuild the entire witness from the proposed tape and require agreement
with the Impact operand projection before consulting the entering ledger. -/
private def matched (p : MintProgram) (plan : Plan) (tape : List Scalar) : IO (List Concrete) := do
  let streams := { capStreams with publicValues := tape }
  let w := construct testContext p capArguments streams
  let groups := p.rows.filterMap (impactFields w.native)
  unless validAssignment testContext (fun _ => zero) p w capArguments streams groups do
    throw (IO.userError "ledger control failed during assignment checking")
  let some ops := instantiateTranscript testContext plan capArguments streams groups
    | throw (IO.userError "ledger control failed during Impact projection")
  return ops

/-- The equality assertion alone accepts two matching epoch claims. Only
execution checks the read against the counter incremented in this call. -/
private def pairedEpoch (p : MintProgram) (plan : Plan) (present : _root_.Bool) : IO Unit := do
  let some before := encode (historyState Bool.true present)
    | throw (IO.userError "epoch control failed to encode the ledger")
  let tape := historyTape Bool.true present
  let valid ← matched p plan tape
  unless (execute before valid).isSome do throw (IO.userError "correct epoch failed")
  let claim := scalar (if present then 7 else 6)
  let altered ← matched p plan ((tape.set 6 claim).set 17 claim)
  if (execute before altered).isSome then throw (IO.userError "accepted paired false epoch claims")
  -- Repair only the counter read in the machine input. This isolates the
  -- rejecting operation, without claiming the repaired operations still match.
  let repaired := altered.map fun op => match op with
    | .popeqU64 _ => Concrete.popeqU64 (epoch present)
    | other => other
  unless (execute before repaired).isSome do
    throw (IO.userError "paired epoch failed outside the counter read")

/-- Bypass the canonical source encoder and supply malformed raw list nodes
directly. The same valid assignment and projected operations are used throughout. -/
private def memoNodes (p : MintProgram) (plan : Plan) : IO Unit := do
  let ops ← matched p plan capStreams.publicValues
  let some before := encode capState | throw (IO.userError "memo control failed to encode the ledger")
  let account := 9 :: List.replicate 31 0
  let acceptsNode := fun node =>
    (execute (before.set 3 (.map [(account, node)])) ops).isSome
  let empty := Node.array [.null, .null, .cell (.u64 0)]
  let head := Node.cell (.record .memo ([11, 12, 13].map scalar))
  let length := Node.cell (.u64 1)
  unless acceptsNode empty && acceptsNode (.array [head, empty, length]) do
    throw (IO.userError "well-formed memo node rejected")
  let malformed : List Node := [
    .array [.null, .null, length],
    .array [.null, empty, length],
    .array [head, .null, length],
    .array [head, empty, length, .null],
    .array [head, empty, .cell (.u64 0)],
    .array [.cell (.record .memo [zero, one]), empty, length],
    .array [head, empty, .cell (.scalar (NativeState.field one))]]
  for (node, i) in malformed.zipIdx do
    if acceptsNode node then throw (IO.userError s!"accepted malformed memo node {i}")

def run (zkirPath impactPath : System.FilePath) : IO Unit := do
  let zkir := (← IO.FS.readBinFile zkirPath).data.toList
  let impact := (← IO.FS.readBinFile impactPath).data.toList
  unless ConfidentialTokenMintNativeReads.check zkir impact &&
      ConfidentialTokenMintNativeGuards.check zkir do
    throw (IO.userError "ledger controls require the checked mint layout")
  let p ← IO.ofExcept (decode (ArtifactBytes.tree zkir))
  let plan ← IO.ofExcept (ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree impact))
  pairedEpoch p plan Bool.true
  pairedEpoch p plan Bool.false
  memoNodes p plan
  IO.println "Mint ledger rejected two paired epoch claims and seven malformed memo nodes."

end OpenZeppelinPort.ConfidentialTokenMintLedgerControls
