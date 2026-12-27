import proofs.ConfidentialTokenMintSuccessor
import proofs.ConfidentialTokenMintProcessorCases

/-! Read only the private cases produced by the linked proof replay. The
preceding comparisons authenticate both statements and the common parent.
The Rust fixture supplies an independent view of the inputs and state of
its single registered account. Dormant slots use the fixture's checked
initial values. This replay covers the modeled ledger, not settlement.
No input, tape, statement or state is written to the output. -/

open Lean Noctium Noctium.Verification Noctium.Verification.NativeRelation
open OpenZeppelinPort
open ConfidentialTokenMintProcessorAgreement (bytes field fields groups nativeHex)
open ConfidentialTokenMintInputCompleteness (Inputs)
open ConfidentialTokenMintImpactExecution (Concrete)
open ConfidentialTokenMintImpactMachine (Cell Node Ledger Result fieldCell uint128Cell
  bitCell encode applyOp execute)
open ConfidentialTokenMintImpactPlan (Plan)
open ConfidentialTokenMintNativeRelease (splitGroupsByWidths mintOutputWidths)
open ConfidentialTokenMintSupply (uint128Max)

private def ledger (i : Inputs) (pending : List Nat) (memo : Option (List Nat))
    (supply : Nat) : LedgerState :=
  let account := fun v => LedgerValue.map [(.bytes 32 i.recipient, v)]
  let record := fun (kind : String) (values : List Nat) => account
    (.composite (.structure ("OpenZeppelinPort.ConfidentialToken." ++ kind)) (values.map Value.native))
  { cells := [("initialized", .bool Bool.true), ("totalSupply", .uint uint128Max supply),
      ("name", .opaqueString "Noctium Token"), ("symbol", .opaqueString "NOC"), ("decimals", .uint 255 6)]
    trees := [("encryptionKeys", record "JubjubKey" [i.pk.1, i.pk.2]),
      ("balances", record "SpendableCiphertext" [0, 1, 0, 1]),
      ("pending", record "PendingCiphertext" pending),
      ("memos", (memo.map fun xs => account (.list [xs.map Value.native])).getD (.map [])),
      ("creditEpochs", if memo.isSome then account (.scalar (.uint (2 ^ 64 - 1) 1)) else .map []),
      ("escrow", .map []), ("escrowSpendEpochs", .map [])] }

/-- The first mint follows registration with no memo or epoch child.
The public epoch is one after increment. These reads come from the
fixture shape and the separately measured public key. -/
private def reads (i : Inputs) : List Cell :=
  [i.pk.1, i.pk.2, 0, 1, 0, 1, 1].map fieldCell ++
    [bitCell Bool.true, bitCell Bool.true, .record .jubjubKey ([i.pk.1, i.pk.2].map scalar),
     .record .pending ([0, 1, 0, 1].map scalar), bitCell Bool.false, bitCell Bool.false,
     .u64 1, uint128Cell 0]

private def matchesState (plan : Plan) (caller mint snapshot : Json) :
    Option (List Concrete × Ledger × Result) := do
  let word := fun key => (snapshot.getObjVal? key >>= bytes).toOption
  let num := fun key => (snapshot.getObjVal? key >>= field).toOption
  let array := fun key => (snapshot.getObjVal? key >>= fields).toOption
  let tape := fun key => (mint.getObjVal? key >>= fields).toOption
  guard ((← snapshot.getObj?.toOption).size == 14)
  let recipient ← word "recipient"
  let seed ← word "seed"
  let route ← word "route"
  let amount ← num "amount"
  let [x, y] ← array "key" | none
  let pending ← array "pendingAfter"
  let memo ← array "memo"
  let supply ← num "supplyAfter"
  guard (recipient.length == 32 && seed.length == 32 && route.length == 32 &&
    pending.length == 4 && memo.length == 3 && supply == amount && amount == scalar 12 &&
    (← num "countBefore") == zero && (← num "countAfter") == one &&
    (← num "supplyBefore") == zero && (← num "epoch") == one && (← num "epochAfter") == one &&
    (← array "pendingBefore") == [zero, one, zero, one])
  let i : Inputs := ⟨recipient, amount.val, (x.val, y.val), (0, 1), (0, 1), 1, seed⟩
  let req ← ConfidentialTokenClaimBinding.requestOf (← (caller.getObjVal? "privateTape" >>= fields).toOption)
  let digest ← (mint.getObjVal? "communicationsCommitment" >>= field).toOption
  guard (req.recipient == i.recipient && req.value == i.value &&
    req.opening == (← (mint.getObjVal? "opening" >>= field).toOption).val &&
    route == (← (mint.getObjVal? "address" >>= bytes).toOption) &&
    ConfidentialTokenClaimObservation.matchesMint
      (← (caller.getObjVal? "publicTape" >>= fields).toOption)
      (← (caller.getObjVal? "activeGroups" >>= groups).toOption) route digest)
  let args ← tape "headerInputs"
  let raw : InputStreams := ⟨← tape "publicTape", ← tape "privateTape"⟩
  guard (raw.publicValues.length == 19 && ConfidentialTokenMintSuccessor.binds i args raw)
  let verified ← tape "proofPublicFields"
  guard (verified.length == 300 && verified.take 2 ==
    [← (mint.getObjVal? "bindingInput" >>= field).toOption, digest])
  let padded ← splitGroupsByWidths mintOutputWidths (verified.drop 2)
  -- The preceding typed processor checked this exact key and the output
  -- computations against the sidecar. No other point is admitted here.
  let ctx : EvalContext := {
    modulus := Field.modulus
    poseidon2 := fun _ _ _ => .error "unused"
    jubjub := {pointValid := fun p => if p = i.pk then .ok () else .error "unverified key"} }
  let ops ← ConfidentialTokenMintTranscript.instantiateTranscript ctx plan args raw padded
  let before ← encode (ledger i [0,1,0,1] none 0)
  let after ← encode (ledger i (pending.map Fin.val) (some (memo.map Fin.val)) supply.val)
  let expected : Result := ⟨after, reads i⟩
  guard (ops.length == 60 && (← execute before ops) == expected)
  return (ops, before, expected)

/-- Keep all checked linked operations, including the old supply operand.
Change only entering supply. The staged ledger has the expected memo,
epoch and pending writes before the late supply comparison refuses. -/
private def staleSupplyRefusal (ops : List Concrete) (before : Ledger) (expected : Result) :
    Option Unit := do
  -- The comparison is the third operation in the checked six-operation suffix.
  let slot := 6
  let comparisonIndex := ops.length - 4
  let comparison ← ops[comparisonIndex]?
  let .scalar (.popeq oldSupply) := comparison | none
  guard (before[slot]? == some (.cell (.scalar oldSupply)))
  let currentSupply : Node := .cell (uint128Cell (oldSupply.value.val + 1))
  let stale := before.set slot currentSupply
  let beforeComparison ← (ops.take comparisonIndex).foldlM applyOp
    {stack := [⟨Bool.true, .array stale⟩]}
  let [⟨Bool.true, readSupply⟩, ⟨Bool.true, .array stagedLedger⟩] := beforeComparison.stack | none
  guard (readSupply == currentSupply && stagedLedger == expected.ledger.set slot currentSupply &&
    beforeComparison.reads == expected.reads.dropLast)
  guard ((applyOp beforeComparison comparison).isNone && (execute stale ops).isNone)

private def controls (plan : Plan) (caller mint : Json) : Except String Unit := do
  let snapshot ← mint.getObjVal? "successor"
  let some (ops, before, expected) := matchesState plan caller mint snapshot
    | throw "state comparison failed"
  unless (staleSupplyRefusal ops before expected).isSome do
    throw "stale supply after staged mint writes"
  let check := fun changed => (matchesState plan caller mint changed).isSome
  for key in ["amount", "epoch", "supplyBefore", "supplyAfter", "epochAfter",
      "countBefore", "countAfter"] do
    let n ← field (← snapshot.getObjVal? key)
    if check (snapshot.setObjVal! key (.str (nativeHex (n.val + 1)))) then throw "scalar"
  for key in ["key", "pendingBefore", "pendingAfter", "memo"] do
    let values ← fields (← snapshot.getObjVal? key)
    for (n, j) in values.zipIdx do
      let modified := values.set j (scalar (n.val + 1))
      if check (snapshot.setObjVal! key (toJson (modified.map fun x => nativeHex x.val))) then
        throw "record"
  for key in ["recipient", "seed", "route"] do
    let chars := (← snapshot.getObjValAs? String key).toList
    for j in List.range 32 do
      let k := 2 * j
      let altered := chars.set k (if chars[k]? == some '0' then '1' else '0')
      if check (snapshot.setObjVal! key (.str (String.ofList altered))) then throw "byte"

def main (args : List String) : IO Unit := do
  let [impact, cases] := args | throw (IO.userError "expected mint Impact plan and linked cases")
  let data := (← IO.FS.readBinFile impact).data.toList
  unless ConfidentialTokenMintImpactPlan.check data do throw (IO.userError "unchecked Impact plan")
  let plan ← IO.ofExcept (ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree data))
  let path := System.FilePath.mk cases
  let caller ← IO.FS.readFile (path / "claim-linked.json")
  let mint ← IO.FS.readFile (path / "mint-linked.json")
  let result := do controls plan (← Json.parse caller) (← Json.parse mint)
  unless result.toOption.isSome do throw (IO.userError "linked mint successor or refusal check failed")
  IO.println "Linked mint successor checked 60 active operations, 15 reads, 12 ledger slots, 116 snapshot refusals and one late supply refusal."
