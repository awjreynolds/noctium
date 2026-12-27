import proofs.ConfidentialTokenBurnFromSuccessor

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.ImpactBytes

open Noctium Verification
open Lean (Json toJson)
open ConfidentialTokenMintImpactPlan (Term Scheduled Read nativeFields decodeOperation readDecl decodeGuard)
open NativeRelationJson (arrayField exactFields stringField naturalField ensure)

def operations : List Scheduled :=
  Arguments.schedule ++ (Registration.schedule ++ (EscrowRead.schedule ++
    (EpochOwner.schedule ++ (EpochInit.schedule ++ (SpendEpoch.schedule ++ NativeEscrow.schedule)))))

def declarations : List Read :=
  [.scalar "fromAddress" (.bytes 32), .scalar "spenderId" (.bytes 32)] ++
  ["ownerPk","spenderC1","spenderC2","ownerC1","ownerC2"].flatMap (fun n =>
    [Read.scalar ("_noctium_jubjub_point_" ++ n ++ "_0") .native,
     Read.scalar ("_noctium_jubjub_point_" ++ n ++ "_1") .native]) ++
  [.scalar "spendEpoch" (.uint (2^64-1)), .scalar "isInitialized" .bool,
   .scalar "ownerRegistered" .bool, .scalar "spenderRegistered" .bool,
   .record "storedSpenderKey" .jubjubKey (nativeFields ["storedSpenderKey_x","storedSpenderKey_y"]),
   .record "storedOwnerKey" .jubjubKey (nativeFields ["storedOwnerKey_x","storedOwnerKey_y"]),
   .scalar "ownerEscrowPresent" .bool, .scalar "escrowPresent" .bool,
   .record "oldEscrow" .escrow (nativeFields EscrowRead.names),
   .scalar "spendEpochOwnerPresent" .bool, .scalar "spendEpochPresent" .bool,
   .scalar "actualSpendEpoch" (.uint (2^64-1)), .scalar "currentSupply" (.uint (2^128-1))]

def presence (n : String) : Term := .eq (.ref n) (.bool Bool.true)
def pair (x y p : String) : List Term :=
  [.eq (.ref x) (.coordinate 0 (.ref p)), .eq (.ref y) (.coordinate 1 (.ref p))]

def guards : List Term :=
  [presence "isInitialized",presence "ownerRegistered",presence "spenderRegistered",
   .eq (.ref "storedSpenderKey_x") (.ref "result.spenderKeyX"),
   .eq (.ref "storedSpenderKey_y") (.ref "result.spenderKeyY")] ++
  pair "storedOwnerKey_x" "storedOwnerKey_y" "ownerPk" ++
  [presence "ownerEscrowPresent",presence "escrowPresent"] ++
  pair "oldEscrow_spenderCtC1X" "oldEscrow_spenderCtC1Y" "spenderC1" ++
  pair "oldEscrow_spenderCtC2X" "oldEscrow_spenderCtC2Y" "spenderC2" ++
  pair "oldEscrow_ownerCtC1X" "oldEscrow_ownerCtC1Y" "ownerC1" ++
  pair "oldEscrow_ownerCtC2X" "oldEscrow_ownerCtC2Y" "ownerC2" ++
  [.eq (.ref "actualSpendEpoch") (.ref "spendEpoch")]

def declaration (raw : Json) : Except String Read := do
  if (← stringField raw "type") == "Bytes<32>" then
    exactFields raw ["name","type"]
    return .scalar (← stringField raw "name") (.bytes 32)
  readDecl raw

structure Decoded where
  inputs : List Read
  conditions : List Term
  body : List Scheduled
  suffix : Json

/-- The decoder checks plan identity and executable operands. It does not
interpret the constructor or prove correspondence of the embedded circuit. -/
def decode (raw : Json) : Except String Decoded := do
  exactFields raw ["schemaVersion","target","targetProfile","contractName","entrypoint",
    "nativeCircuitFile","reads","guards","operations","stateLayout","state",
    "constructor","circuit","returns"]
  let profile ← (← raw.getObjValAs? TargetProfile "targetProfile").validate
  ensure (profile.name == "midnight-ledger-10-zkir-4.0.0-rc.2" &&
    (← stringField raw "target") == profile.name && (← raw.getObjVal? "targetProfile") == toJson profile &&
    NativeRelationJson.currentLayout raw &&
    (← naturalField raw "schemaVersion") == 2 &&
    (← stringField raw "contractName") == "OpenZeppelinPort.ConfidentialToken" &&
    (← stringField raw "entrypoint") == "burnFrom" &&
    (← stringField raw "nativeCircuitFile") == "OpenZeppelinPort.ConfidentialToken.burnFrom.zkir")
    "incorrect burnFrom identity"
  let returns ← arrayField raw "returns"
  ensure (returns == #[Json.mkObj [("expression",Json.mkObj [("tag",.str "reference"),
    ("name",.str "spenderId")]),("name",.str "caller"),("type",.str "Bytes<32>"),
    ("visibility",.str "public")]]) "incorrect caller return"
  let ops ← arrayField raw "operations"
  ensure (ops.size == 93) "incorrect operation count"
  return ⟨← (← arrayField raw "reads").toList.mapM declaration,
          ← (← arrayField raw "guards").toList.mapM decodeGuard,
          ← (ops.extract 0 87).toList.mapM decodeOperation,
          Json.mkObj [("operations",.arr (ops.extract 87 93))]⟩

def validPlan (d : Decoded) : _root_.Bool :=
  decide (d.inputs = declarations ∧ d.conditions = guards ∧ d.body = operations) &&
    ImpactScheduleComparison.«matches» 5 d.suffix NativeSupply.referencePlan

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  match (ArtifactBytes.parse bytes).bind decode with
  | .ok d => validPlan d
  | .error _ => Bool.false

theorem sound {bytes : ArtifactBytes.Bytes} (ok : check bytes = Bool.true) :
    ∃ raw d, ArtifactBytes.parse bytes = .ok raw ∧ decode raw = .ok d ∧
    d.inputs = declarations ∧ d.conditions = guards ∧ d.body = operations ∧
    ImpactScheduleComparison.«matches» 5 d.suffix NativeSupply.referencePlan = Bool.true := by
  unfold check at ok
  cases parsed : ArtifactBytes.parse bytes with
  | error _ => rw [parsed] at ok; contradiction
  | ok raw =>
    rw [parsed] at ok
    cases decoded : decode raw with
    | error _ => simp [Except.bind,decoded] at ok
    | ok d =>
      simp only [Except.bind,decoded,validPlan,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨raw,d,rfl,decoded,ok.1.1,ok.1.2.1,ok.1.2.2,ok.2⟩

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let bytes := (← IO.FS.readBinFile (dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.impact.json")).data.toList
  let raw ← IO.ofExcept (ArtifactBytes.parse bytes)
  let d ← IO.ofExcept (decode raw)
  unless d.inputs = declarations do throw <| IO.userError "unexpected read schema"
  unless d.conditions = guards do throw <| IO.userError "unexpected guards"
  unless check bytes do throw <| IO.userError "unexpected schedule"
  IO.ofExcept (NativeRelationJson.refuseLayouts (fun changed => (decode changed).isOk) raw)
  let ops ← IO.ofExcept (arrayField raw "operations")
  let conditions ← IO.ofExcept (arrayField raw "guards")
  let inputs ← IO.ofExcept (arrayField raw "reads")
  let bad := [raw.setObjVal! "entrypoint" (.str "burn"),
    raw.setObjVal! "nativeCircuitFile" (.str "other.zkir"),
    raw.setObjVal! "returns" (.arr #[]),
    raw.setObjVal! "operations" (.arr (ops.pop)),
    raw.setObjVal! "operations" (.arr (ops.swapIfInBounds 86 87)),
    raw.setObjVal! "operations" (.arr (ops.swapIfInBounds 89 90)),
    raw.setObjVal! "guards" (.arr conditions.pop),
    raw.setObjVal! "guards" (.arr (conditions.swapIfInBounds 3 4)),
    raw.setObjVal! "reads" (.arr (inputs.swapIfInBounds 0 1)),
    raw.setObjVal! "reads" (.arr (inputs.set! 12 (inputs[12]!.setObjVal! "type" (.str "Native"))))]
  for changed in bad do
    let altered := changed.compress.toUTF8.data.toList
    let _ ← IO.ofExcept (ArtifactBytes.parse altered)
    if check altered then throw <| IO.userError "accepted changed burnFrom Impact artifact"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.ImpactBytes
