import proofs.ConfidentialTokenBurnChecked
import proofs.ConfidentialTokenBurnFromImpactBytes

namespace OpenZeppelinPort.ConfidentialTokenBurn.ImpactBytes

open Noctium Verification NativeRelation
open Lean (Json toJson)
open NativeRelationJson (arrayField exactFields stringField naturalField ensure)
open ConfidentialTokenMintImpactPlan (Read Term Scheduled nativeFields decodeGuard decodeOperation)
open ConfidentialTokenMintImpactExecution ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open Settlement (Accounts Frame)

def declarations : List Read :=
  [.scalar "accountId" (.bytes 32)] ++ Reads.names.map (fun n => .scalar n .native) ++
  [.scalar "isInitialized" .bool, .scalar "registered" .bool,
   .record "senderKey" .jubjubKey (nativeFields ["senderKey_x","senderKey_y"]),
   .record "oldBalance" .spendable (nativeFields Reads.storedNames),
   .scalar "oldSupply" (.uint (2^128-1))]

structure Plan where
  inputs : List Read
  guards : List Term
  operations : List Scheduled
  deriving DecidableEq

def expected : Plan := ⟨declarations, Reads.checks, Reads.program⟩

/-- Check plan identity, binding declarations, guards, executable operations
and the caller return. Constructor, state and embedded circuit bodies are outside
this decoder. Circuit bytes are checked independently. -/
def decode (raw : Json) : Except String Plan := do
  exactFields raw ["schemaVersion","target","targetProfile","contractName","entrypoint",
    "nativeCircuitFile","reads","guards","operations","stateLayout","state",
    "constructor","circuit","returns"]
  ensure ((← stringField raw "target") == TargetProfile.current.name &&
    (← raw.getObjVal? "targetProfile") == toJson TargetProfile.current &&
    NativeRelationJson.currentLayout raw &&
    (← naturalField raw "schemaVersion") == 2 &&
    (← stringField raw "contractName") == "OpenZeppelinPort.ConfidentialToken" &&
    (← stringField raw "entrypoint") == "burn" &&
    (← stringField raw "nativeCircuitFile") == "OpenZeppelinPort.ConfidentialToken.burn.zkir")
    "incorrect direct burn identity"
  let returns ← arrayField raw "returns"
  ensure (returns == #[Json.mkObj [("expression",Json.mkObj [("tag",.str "reference"),
    ("name",.str "accountId")]),("name",.str "caller"),("type",.str "Bytes<32>"),
    ("visibility",.str "public")]]) "incorrect direct burn caller"
  return ⟨← (← arrayField raw "reads").toList.mapM ConfidentialTokenBurnFrom.ImpactBytes.declaration,
          ← (← arrayField raw "guards").toList.mapM decodeGuard,
          ← (← arrayField raw "operations").toList.mapM decodeOperation⟩

def parse (bytes : ArtifactBytes.Bytes) := (ArtifactBytes.parse bytes).bind decode

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  match parse bytes with
  | .ok p => decide (p = expected)
  | .error _ => Bool.false

theorem sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    parse bytes = .ok expected := by
  unfold check at checked
  split at checked
  · rename_i p eq
    rw [eq, of_decide_eq_true checked]
  · contradiction

def execute (bytes : ArtifactBytes.Bytes) (ctx : EvalContext) (env : EvalEnv)
    (m : Machine) : Option Machine := do
  let p ← (parse bytes).toOption
  guard (p.guards.all fun term => decide (evaluate ctx env term = some (.bool Bool.true)))
  let ops ← evaluateOperations ctx env p.operations
  ops.foldlM applyOp m

theorem run_iff {plan circuit : ArtifactBytes.Bytes} {ctx : EvalContext} {hash : Hash}
    {w : Witness} {steps : List Step} {streams : InputStreams}
    {r : Frame} {keys balances : Accounts}
    (planOk : check plan = Bool.true) (checked : NativeProgram.check circuit = Bool.true)
    (decoded : Circuit.decodeBytes circuit = .ok steps)
    (sat : ConfidentialTokenBurnFrom.FullCircuit.Satisfies ctx hash steps w streams)
    (root : r.keys = .map keys) (reads : List Cell) (final : Machine) :
    let account := w.digest "%v69"
    let v := ReadCircuit.stored w.native
    execute plan ctx (ReadCircuit.prepare w.native account)
      (Settlement.start r balances (w.native "%input_oldSupply") reads) = some final ↔
      Reads.Ready r keys balances account v.keyFields v.balance ∧
      final = Settlement.start r (Settlement.replace balances account (ReadCircuit.successor w.native))
        (w.native "%v252") (Reads.trace reads account v.keyFields v.balance ++
          [.scalar (NativeState.sized 16 (w.native "%input_oldSupply"))]) := by
  unfold execute
  rw [sound planOk]
  exact NativeProgram.checked_execution checked decoded sat root reads final

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let bytes := (← IO.FS.readBinFile (dir ++ "/OpenZeppelinPort.ConfidentialToken.burn.impact.json")).data.toList
  let raw ← IO.ofExcept (ArtifactBytes.parse bytes)
  let p ← IO.ofExcept (decode raw)
  unless p.inputs = declarations do throw <| IO.userError "unexpected direct burn binding table"
  unless check bytes do throw <| IO.userError "unexpected direct burn plan"
  IO.ofExcept (NativeRelationJson.refuseLayouts (fun changed => (decode changed).isOk) raw)
  let inputs ← IO.ofExcept (arrayField raw "reads")
  let ops ← IO.ofExcept (arrayField raw "operations")
  let guards ← IO.ofExcept (arrayField raw "guards")
  let profile ← IO.ofExcept (raw.getObjVal? "targetProfile")
  for changed in [raw.setObjVal! "entrypoint" (.str "burnFrom"),
      raw.setObjVal! "nativeCircuitFile" (.str "other.zkir"),
      raw.setObjVal! "contractName" (.str "Other"),
      raw.setObjVal! "schemaVersion" (toJson 3),
      raw.setObjVal! "targetProfile" (profile.setObjVal! "ledger" (.str "0")),
      raw.setObjVal! "returns" (.arr #[]),
      raw.setObjVal! "operations" (.arr (ops.swapIfInBounds 23 24)),
      raw.setObjVal! "guards" (.arr guards.pop),
      raw.setObjVal! "reads" (.arr (inputs.swapIfInBounds 1 2)),
      raw.setObjVal! "reads" (.arr (inputs.set! 9 (inputs[9]!.setObjVal! "type" (.str "Native"))))] do
    if check changed.compress.toUTF8.data.toList then throw <| IO.userError "accepted changed direct burn plan"
  IO.println "Direct burn checked plan identity, 10 reads, 8 guards and 34 operations, 14 changes rejected"

end OpenZeppelinPort.ConfidentialTokenBurn.ImpactBytes
