import proofs.ConfidentialTokenBurnSoundness
import scripts.proofs.BurnOracle

namespace DirectBurnNative

open Noctium Verification NativeRelation OpenZeppelinPort
open ConfidentialTokenBurn.Settlement
open ConfidentialTokenMintImpactGroups (concreteGroups)

private def decimal (raw : String) : Except String Scalar := do
  let some n := raw.toNat? | throw "invalid field"
  unless toString n == raw && n < Field.modulus do throw "noncanonical field"
  return scalar n

/-- Read the ten named inputs from the Rust session before transcript packing. -/
def environment (args : Lean.Json) : Except String EvalEnv := do
  unless (← args.getObj?).size == 10 do throw "wrong burn operand count"
  let bytes := fun (name : String) => do
    let raw ← args.getObjVal? name
    let bs ← raw.getObjValAs? (List Nat) "values"
    unless (← raw.getObj?).size == 2 && (← raw.getObjValAs? String "kind") == "bytes" &&
        ConfidentialTokenMintImpactMachine.byteKey bs do
      throw s!"invalid byte operand {name}"
    return Value.bytes 32 bs
  let field := fun (name : String) => do
    let x ← decimal (← args.getObjValAs? String name)
    return x.val
  return [("accountId", ← bytes "accountId"),
    ("value", .uint ConfidentialTokenMintSupply.uint128Max (← field "value")),
    ("balanceC1X", .native (← field "balanceC1X")),
    ("balanceC1Y", .native (← field "balanceC1Y")),
    ("balanceC2X", .native (← field "balanceC2X")),
    ("balanceC2Y", .native (← field "balanceC2Y")),
    ("$helper6", ← bytes "$helper6"), ("$helper8", ← bytes "$helper8"),
    ("$helper10", ← bytes "$helper10"), ("$helper14", .uint (2^248-1) (← field "$helper14"))]

open ConfidentialTokenBurn
open ConfidentialTokenMintSupply (mintPendingCiphertext mintPendingAt)
open ConfidentialTokenTransferLedger (spendableAt spendableCiphertext)
open BurnOracle (demand)
open ConfidentialTokenMintImpactMachine (Machine uint128Cell)

structure Request where
  cost : Nat
  prior : Nat
  balance : Nat
  seed : UInt8

abbrev ReplayState := LedgerState × Machine

structure Sample where
  args : EvalEnv
  addr : List Nat
  values : Reads.Values
  inputs : PrivateTape.Inputs
  after : List Scalar
  supply : Nat
  caller : List Nat
  pending : LedgerValue
  pendingAfter : LedgerValue

def pendingRecord (j : Lean.Json) (name : String) : Except String LedgerValue := do
  let [a,b,c,d] ← (← j.getObjValAs? (List String) name).mapM decimal
    | throw "wrong pending width"
  return mintPendingCiphertext a.val b.val c.val d.val

def compare (j : Lean.Json) (request : Request) : Except String Sample := do
  let cost := request.cost
  unless (← j.getObjValAs? Nat "amount") == cost do throw "unexpected direct burn amount"
  let key ← j.getObjValAs? (List Nat) "account"
  unless ConfidentialTokenMintImpactMachine.byteKey key do throw "wrong account encoding"
  let pk ← (← j.getObjValAs? (List String) "registeredKey").mapM decimal
  let before ← (← j.getObjValAs? (List String) "balance").mapM decimal
  let [kx,ky] := pk | throw "wrong key width"
  let [x,y,z,t] := before | throw "wrong entering balance width"
  let env ← environment (← j.getObjVal? "operands")
  unless env.lookup "accountId" == some (.bytes 32 key) &&
      env.lookup "balanceC1X" == some (.native x.val) &&
      env.lookup "balanceC1Y" == some (.native y.val) &&
      env.lookup "balanceC2X" == some (.native z.val) &&
      env.lookup "balanceC2Y" == some (.native t.val) do
    throw "burn operands differ from entering account or balance"
  let some i := ConfidentialTokenBurn.SourceInputs.decode env | throw "invalid burn inputs"
  unless i.amount.val == cost && i.balance.val == request.balance &&
      i.identity.toList == List.replicate 32 17 && i.opening.toList == List.replicate 32 7 &&
      i.randomness.toList == List.replicate 32 request.seed do
    throw "burn operands differ from synthetic wallet and request"
  let tape ← (← j.getObjValAs? (List String) "publicTape").mapM decimal
  unless ConfidentialTokenBurn.ReadCircuit.publicTape key ⟨kx,ky,x,y,z,t⟩ (scalar request.prior) == tape do
    throw "native direct burn public inputs differ"
  let privateValues ← (← j.getObjValAs? (List String) "privateTape").mapM decimal
  unless privateValues == ConfidentialTokenBurn.PrivateTape.tape i do
    throw "native direct burn private inputs differ"
  let skips ← j.getObjValAs? (List (Option Nat)) "skips"
  unless skips == List.replicate 34 none do throw "unexpected skipped burn operations"
  let fields ← (← j.getObjValAs? (List String) "ciphertext").mapM decimal
  let [a,b,c,d] := fields | throw "wrong ciphertext width"
  let observed ← (← j.getObjValAs? (List (List String)) "groups").mapM (List.mapM decimal)
  let modeled := ops (scalar request.prior) (scalar (request.prior - cost)) key fields
  let full := ConfidentialTokenBurn.Reads.ops key pk before ++ modeled
  unless full.flatMap concreteGroups == observed do throw "native direct burn operations differ"
  unless fragment.groups (assignment request.prior cost key a b c d) == observed.drop 24 do
    throw "native direct burn circuit groups differ"

  return ⟨env,key,⟨kx,ky,x,y,z,t⟩,i,fields,← j.getObjValAs? Nat "supply",
    ← BurnOracle.octets (← j.getObjVal? "caller"),← pendingRecord j "pending",
    ← pendingRecord j "pendingAfter"⟩

-- Project the entries touched by burn. Unrelated trees and metadata use
-- synthetic defaults, not a claim about the whole charged Rust ledger.
def ledger (c : Sample) (prior : Nat) : LedgerState :=
  let v := c.values
  let k := Value.bytes 32 c.addr
  let pk := LedgerValue.composite (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
    [.native v.kx.val, .native v.ky.val]
  let ct := spendableCiphertext v.a.val v.b.val v.c.val v.d.val
  { SourceComplete.Example.stateFor c.addr prior with
    trees := [("encryptionKeys",.map [(k,pk)]), ("balances",.map [(k,ct)]),
      ("pending",.map [(k,c.pending)]), ("memos",.map []), ("creditEpochs",.map []),
      ("escrow",.map []), ("escrowSpendEpochs",.map [])] }

def replay (ctx : EvalContext) (plan : ArtifactBytes.Bytes) (c : Sample) (prior : Nat)
    (previous : Option ReplayState) : Except String ReplayState := do
  let state := previous.map Prod.fst |>.getD (ledger c prior)
  let some entered := SourceState.prepare state | throw "invalid entering snapshot"
  let some record := LedgerWitness.readRecord entered c.addr | throw "missing entering account"
  demand (decide (record = c.values)) "entering record mismatch"
  demand (entered.roots.supply.val == prior) "entering supply mismatch"
  demand (mintPendingAt state c.addr == some c.pending) "entering pending mismatch"
  let start := previous.map Prod.snd |>.getD (SourceState.machine entered [])
  let (out,next) ← burnEntry.run ctx c.args state
  let some p := LedgerWitness.prepare ctx state c.inputs | throw "ledger preparation failed"
  demand (out == Soundness.outputs c.values p.result) "source outputs differ from preparation"
  demand (out.lookup "caller" == some (.bytes 32 c.caller)) "native caller mismatch"
  let [a,b,x,y] := c.after | throw "wrong ciphertext width"
  demand (spendableAt next c.addr == some (spendableCiphertext a.val b.val x.val y.val))
    "native spendable mismatch"
  demand (mintPendingAt next c.addr == some c.pendingAfter) "native pending mismatch"
  let some t := SourceState.prepare next | throw "invalid source successor"
  demand (t.roots.supply.val == c.supply && c.supply == prior - c.inputs.amount.val)
    "native supply mismatch"
  let base : ConfidentialTokenMintNativeMeaning.Witness :=
    ⟨fun _ => zero, fun _ => (0,1), fun _ => ⟨0, by decide⟩, fun _ => []⟩
  let w := Prepare.build c.inputs p.snapshot.roots.supply p.values p.result base
  let some result := History.applyPlan plan ctx start w
    | throw "checked plan failed"
  let trace := Reads.trace start.reads c.addr c.values.keyFields c.values.balance ++
    [uint128Cell prior]
  let [⟨Bool.true,.array actual⟩] := result.stack | throw "invalid plan stack"
  let [⟨Bool.true,.array expected⟩] := (SourceState.machine t trace).stack
    | throw "invalid source stack"
  demand (actual == expected && actual.length == 12 && result.reads == trace &&
    trace.length == start.reads.length + 10) "source and plan disagree"
  if c.inputs.amount.val > 0 then
    if (burnEntry.run ctx c.args next).isOk then throw "source accepted stale arguments"
    if (History.applyPlan plan ctx result w).isSome then throw "plan accepted stale witness"
  return (next,result)

def verify (plan : ArtifactBytes.Bytes) (j : Lean.Json) (request : Request)
    (previous : Option ReplayState) : Except String ReplayState := do
  let c ← compare j request
  let tables ← j.getObjVal? "oracles"
  let ctx ← BurnOracle.context tables
  let result ← replay ctx plan c request.prior previous
  let reject := fun sample reason => do
    match replay ctx plan sample request.prior previous with
    | .ok _ => throw s!"accepted mutation: {reason}"
    | .error e => demand (e == reason) s!"expected {reason}, got {e}"
  reject { c with supply := c.supply + 1 } "native supply mismatch"
  reject { c with caller := List.replicate 32 0 } "native caller mismatch"
  reject { c with pendingAfter := .null } "native pending mismatch"
  reject { c with after := List.replicate 4 zero } "native spendable mismatch"
  let hashes ← (← tables.getObjVal? "hashes").getArr?
  demand (hashes.size == 3) "expected identity, opening and seed hashes"
  for idx in [:hashes.size] do
    let missing ← BurnOracle.context (tables.setObjVal! "hashes" (.arr (hashes.eraseIdx! idx)))
    if (burnEntry.run missing c.args (ledger c request.prior)).isOk then
      throw "source accepted a missing hash"
  let [input,digest] := (← hashes[0]!.getArr?).toList | throw "bad hash row"
  let bytes ← digest.getArr?
  let alternate := bytes.set! 0 (if bytes[0]! == .num 0 then .num 1 else .num 0)
  let conflict := hashes.push (.arr #[input,.arr alternate])
  let .error "inconsistent hashes result" :=
      BurnOracle.context (tables.setObjVal! "hashes" (.arr conflict))
    | throw "failed to detect conflicting oracle results"
  let noNeg := {ctx with jubjub := {ctx.jubjub with neg := fun _ => .error "missing negation"}}
  if (burnEntry.run noNeg c.args (ledger c request.prior)).isOk then
    throw "source accepted a missing negation"
  return result

-- Check the linked calls a second time under one fixed context. Each
-- individual call must also pass using only its own recorded answers.
def linked (plan : ArtifactBytes.Bytes) (first second : Lean.Json) : Except String Unit := do
  let a ← first.getObjVal? "oracles"
  let b ← second.getObjVal? "oracles"
  let mut both := a
  for name in ["hashes","points","generator","add","neg","mul"] do
    let xs ← (← a.getObjVal? name).getArr?
    let ys ← (← b.getObjVal? name).getArr?
    both := both.setObjVal! name (.arr (xs ++ ys))
  let ctx ← BurnOracle.context both
  let one ← compare first ⟨2,17,12,0x33⟩
  let two ← compare second ⟨2,15,10,0x34⟩
  let middle ← replay ctx plan one 17 none
  let (_,last) ← replay ctx plan two 15 (some middle)
  demand (last.reads.length == 20) "wrong linked read count"

end DirectBurnNative

def main (args : List String) : IO Unit := do
  let [path,dir] := args | throw (IO.userError "expected direct burn trace and artifact directory")
  let stem := dir ++ "/OpenZeppelinPort.ConfidentialToken.burn."
  let plan := (← IO.FS.readBinFile (stem ++ "impact.json")).data.toList
  let circuit := (← IO.FS.readBinFile (stem ++ "zkir")).data.toList
  unless OpenZeppelinPort.ConfidentialTokenBurn.ImpactBytes.check plan &&
      OpenZeppelinPort.ConfidentialTokenBurn.CompleteWitness.check circuit do
    throw (IO.userError "unrecognized direct burn artifacts")
  let raw ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let cases ← IO.ofExcept raw.getArr?
  unless cases.size == 4 do throw (IO.userError "missing direct burn cases")
  let requests : List DirectBurnNative.Request :=
    [⟨0,17,12,0x33⟩, ⟨2,17,12,0x33⟩, ⟨2,15,10,0x34⟩, ⟨12,17,12,0x33⟩]
  IO.ofExcept (DirectBurnNative.linked plan cases[1]! cases[2]!)
  let mut partialResult := none
  for j in cases, request in requests, index in [:4] do
    let previous := if index == 2 then partialResult else none
    let result ← IO.ofExcept (DirectBurnNative.verify plan j request previous)
    if index == 1 then partialResult := some result
    if index == 2 then
      unless result.2.reads.length == 20 do throw (IO.userError "lost prior burn reads")
      let .error "entering record mismatch" :=
        DirectBurnNative.verify plan cases[1]! ⟨2,17,12,0x33⟩ previous
        | throw (IO.userError "prior burn matched its own successor")
    let args ← IO.ofExcept (j.getObjVal? "operands")
    for (name, value) in (← IO.ofExcept args.getObj?).toList do
      let other ← match value with
        | .str s => pure (.str (if s == "0" then "1" else "0"))
        | _ => do
          let bs ← IO.ofExcept (value.getObjVal? "values" >>= Lean.Json.getArr?)
          let byte := if bs[0]! == .num 0 then Lean.Json.num 1 else .num 0
          pure (value.setObjVal! "values" (.arr (bs.set! 0 byte)))
      let changed := args.setObjVal! name other
      let env ← IO.ofExcept (DirectBurnNative.environment changed)
      unless (OpenZeppelinPort.ConfidentialTokenBurn.SourceInputs.decode env).isSome do
        throw (IO.userError s!"invalid mutation of {name}")
      if (DirectBurnNative.compare (j.setObjVal! "operands" changed) request).isOk then
        throw (IO.userError s!"accepted changed burn operand {name}")
    for name in ["publicTape", "privateTape"] do
      let tape ← IO.ofExcept (j.getObjVal? name >>= Lean.Json.getArr?)
      for i in [:tape.size] do
        let other := if tape[i]! == .str "0" then "1" else "0"
        let changed := j.setObjVal! name (.arr (tape.set! i (.str other)))
        if (DirectBurnNative.compare changed request).isOk then
          throw (IO.userError s!"accepted changed {name} input {i}")
  IO.println "Direct burn: 10 operands, 34 groups, 34 skip entries, 15 public and 98 private inputs matched source and plan for zero, partial, repeated and full debits"
