import proofs.ConfidentialTokenBurnFromArtifactRetry

/- Differential check for the synthetic native burnFrom history. The finite
oracle tables are generated in the replay scratch directory by the Rust test.
Missing calls fail. No native results are substituted for source computations. -/
namespace BurnFromNative

open Lean (Json fromJson?)
open Noctium Noctium.Verification OpenZeppelinPort
open ConfidentialTokenBurnFrom
open ConfidentialTokenMintImpactMachine (Machine Node)
open ConfidentialTokenMintSupply (uint128Max)

abbrev Point := Nat × Nat
abbrev Check := Except String

def demand (ok : _root_.Bool) (msg : String) : Check Unit := do
  unless ok do throw msg

def field (j : Json) : Check Nat := do
  let text ← j.getStr?
  let some n := text.toNat? | throw "expected decimal field"
  demand (toString n == text && n < Field.modulus) "noncanonical field"
  return n

def point (j : Json) : Check Point := do
  let [x,y] := (← j.getArr?).toList | throw "expected coordinates"
  return (← field x, ← field y)

def octets (j : Json) : Check (List Nat) := do
  let bs ← fromJson? (α := List Nat) j
  demand (ConfidentialTokenMintImpactMachine.byteKey bs) "expected 32 bytes"
  return bs

def table {α β : Type} [BEq α] [BEq β] (raw : Json) (name : String)
    (parse : List Json → Check (α × β)) : Check (α → Check β) := do
  let mut entries : List (α × β) := []
  for row in (← (← raw.getObjVal? name).getArr?) do
    let (k,v) ← parse (← row.getArr?).toList
    match entries.lookup k with
    | none => entries := (k,v) :: entries
    | some prev => demand (prev == v) s!"inconsistent {name} result"
  demand (!entries.isEmpty) s!"empty {name} table"
  return fun key =>
    match entries.lookup key with
    | some v => .ok v
    | none => .error s!"missing native {name} call"

def context (j : Json) : Check EvalContext := do
  let points ← (← (← j.getObjVal? "points").getArr?).toList.mapM point
  let valid := fun p => demand (points.contains p) "unobserved point"
  let known := fun raw => do
    let p ← point raw
    valid p
    return p
  let hashes ← table j "hashes" fun row => do
    let [input,result] := row | throw "invalid hash row"
    let bs ← fromJson? (α := List Nat) input
    demand (bs.all (· < 256)) "invalid hash input"
    return (bs, ← octets result)
  let gen ← table j "generator" fun row => do
    let [n,p] := row | throw "invalid generator row"
    return (← field n, ← known p)
  let mul ← table j "mul" fun row => do
    let [p,n,q] := row | throw "invalid multiply row"
    return ((← known p, ← field n), ← known q)
  let add ← table j "add" fun row => do
    let [p,q,r] := row | throw "invalid add row"
    return ((← known p, ← known q), ← known r)
  let neg ← table j "neg" fun row => do
    let [p,q] := row | throw "invalid negation row"
    return (← known p, ← known q)
  let oracle : JubjubOracle := {
    pointValid := valid
    fromCoordinates := fun x y => do valid (x,y); return (x,y)
    mulGenerator := gen
    mul := fun p n => mul (p,n)
    add := fun p q => add (p,q)
    neg := neg }
  return {
    modulus := Field.modulus
    poseidon2 := fun _ _ _ => .error "unexpected Poseidon call"
    jubjub := oracle
    persistentHash32 := hashes }

structure Sample where
  amount : Nat
  epoch : Nat
  balance : Nat
  seed : List Nat
  after : List Nat
  supply : Nat
  caller : List Nat
  publicTape : List Nat
  privateTape : List Nat
  activeGroups : List (List Nat)
  skips : List (Option Nat)

def tape (j : Json) (name : String) : Check (List Nat) := do
  (← (← j.getObjVal? name).getArr?).toList.mapM field

def recordFields (j : Json) : Check (List Nat) := do
  let values ← (← j.getArr?).toList.mapM field
  demand (values.length == 11) "expected 11 escrow fields"
  return values

def sample (j : Json) : Check Sample := do
  let groups ← (← (← j.getObjVal? "activeGroups").getArr?).toList.mapM fun g => do
    (← g.getArr?).toList.mapM field
  return ⟨← j.getObjValAs? Nat "amount", ← j.getObjValAs? Nat "epoch",
    ← j.getObjValAs? Nat "balance", ← octets (← j.getObjVal? "seed"),
    ← recordFields (← j.getObjVal? "after"), ← j.getObjValAs? Nat "supply",
    ← octets (← j.getObjVal? "caller"), ← tape j "publicTape", ← tape j "privateTape",
    groups, ← j.getObjValAs? (List (Option Nat)) "skips"⟩

structure Fixture where
  owner : List Nat
  spender : List Nat
  ownerKey : Point
  spenderKey : Point
  initial : List Nat

def ledger (f : Fixture) : LedgerState :=
  let k := Value.bytes 32 f.owner
  let sk := Value.bytes 32 f.spender
  let pk := fun (p : Point) => LedgerValue.composite
    (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey") [.native p.1,.native p.2]
  let account := LedgerValue.composite (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
    (f.initial.map Value.native)
  { trees := [("encryptionKeys",.map [(k,pk f.ownerKey),(sk,pk f.spenderKey)]),
      ("balances",.map []), ("pending",.map []), ("memos",.map []), ("creditEpochs",.map []),
      ("escrow",.map [(k,.map [(sk,account)])]), ("escrowSpendEpochs",.map [])]
    cells := [("initialized",.bool Bool.true), ("totalSupply",.uint uint128Max 12),
      ("name",.opaqueString "test"), ("symbol",.opaqueString "T"), ("decimals",.uint 255 2)] }

def bounded (n limit : Nat) : Check (Fin limit) :=
  if h : n < limit then .ok ⟨n,h⟩ else .error "out-of-range input"

def inputs (c : Sample) : Check PrivateInputs.Inputs := do
  let seed := (c.seed.map UInt8.ofNat).toArray
  if h : seed.size = 32 then
    return ⟨← bounded c.amount (2^128), Vector.replicate 32 18, Vector.replicate 32 8,
      ← bounded c.balance (2^128), ⟨seed,h⟩⟩
  throw "wrong seed width"

open ConfidentialTokenMintImpactExecution (evaluateScheduled)
open ConfidentialTokenMintImpactGroups (concreteGroups widths)

def compareGroups (ctx : EvalContext) (d : ImpactBytes.Decoded) (env : EvalEnv)
    (c : Sample) : Check Unit := do
  let mut active := []
  let mut skips : List (Option Nat) := []
  for item in d.body do
    let some ops := evaluateScheduled ctx env item | throw "unresolved Impact operation"
    let groups := ops.flatMap concreteGroups
    active := active ++ groups
    skips := skips ++ if ops.isEmpty then (widths item.operation).map some else groups.map fun _ => none
  let some suffix := ImpactPlanAgreement.evaluatePlan 3 ctx env d.suffix | throw "bad supply suffix"
  active := active ++ suffix.map (·.fields)
  skips := skips ++ suffix.map fun _ => none
  demand (skips == c.skips) "native skip schedule mismatch"
  demand (active.map (·.map Fin.val) == c.activeGroups) "native Impact groups mismatch"

def runCase (ctx : EvalContext) (d : ImpactBytes.Decoded) (f : Fixture) (c : Sample)
    (state : LedgerState) (m : Machine) : Check (LedgerState × Machine) := do
  let some roots := SourceEncoding.encodeState state | throw "source encoding failed"
  let [⟨Bool.true, .array xs⟩] := m.stack | throw "invalid prior stack"
  demand (roots.ledger == xs) "prior ledger mismatch"
  let i ← inputs c
  let req ← bounded c.epoch (2^64)
  let some s := CompleteWitness.readState ctx xs i f.owner | throw "ledger read failed"
  demand (s.d.caller == f.spender && s.epochData.next == req) "wrong spender or epoch"
  let a := CompleteWitness.params i f.owner req s
  let env := SourceArguments.bindings a
  let some out := CompleteWitness.prepare ctx a | throw "witness preparation failed"
  let (outputs,next) ← burnFromEntry.run ctx env state
  demand (ImpactOperands.matchesResults outputs a out) "source and witness disagree"
  demand (outputs.lookup "caller" == some (.bytes 32 c.caller) && c.caller == f.spender)
    "native caller mismatch"
  let some successor := SourceEncoding.encodeState next | throw "successor encoding failed"
  let call : ArtifactHistory.Call := ⟨env,outputs,i,f.owner,req⟩
  let some result := ArtifactHistory.applyCall ctx d m call | throw "Impact execution failed"
  let [⟨Bool.true, .array ys⟩] := result.stack | throw "invalid successor stack"
  demand (ys == successor.ledger) "source and Impact ledgers disagree"
  let base : ConfidentialTokenMintNativeMeaning.Witness :=
    ⟨fun _ => NativeRelation.zero, fun _ => (0,0), fun _ => ⟨0, by decide⟩, fun _ => []⟩
  let w := CompleteWitness.build a out base
  let streams := CompleteWitness.streams a out base
  demand (streams.publicValues.map Fin.val == c.publicTape) "native public tape mismatch"
  demand (streams.privateValues.map Fin.val == c.privateTape) "native private tape mismatch"
  compareGroups ctx d (ImpactOperands.environment a s outputs) c
  demand (result.reads == SourceImpact.trace s f.owner w.native m.reads) "read trace mismatch"
  let some record := LedgerRecord.resolve ys f.owner f.spender | throw "missing escrow"
  demand (record.data.values.map Fin.val == c.after) "native escrow mismatch"
  demand (successor.supply.val == c.supply) "native supply mismatch"
  let some snap := LedgerCounter.resolve ys f.owner f.spender | throw "missing counter"
  demand (snap.prior == some c.epoch) "native counter mismatch"
  demand ((ArtifactHistory.applyCall ctx d result call).isNone) "Impact accepted stale counter"
  return (next,result)

def check (raw : Json) (d : ImpactBytes.Decoded) : Check Unit := do
  let ctx ← context raw
  let f : Fixture := ⟨← octets (← raw.getObjVal? "owner"), ← octets (← raw.getObjVal? "spender"),
    ← point (← raw.getObjVal? "ownerKey"), ← point (← raw.getObjVal? "spenderKey"),
    ← recordFields (← raw.getObjVal? "initial")⟩
  let cases ← (← (← raw.getObjVal? "cases").getArr?).toList.mapM sample
  let [zeroCase,partialCase,second,full] := cases | throw "expected four native cases"
  demand (cases.map (fun c => (c.amount,c.epoch,c.balance,c.supply)) ==
    [(0,1,5,12),(2,1,5,10),(3,2,3,7),(5,1,5,7)]) "unexpected burn history"
  let state := ledger f
  let some roots := SourceEncoding.encodeState state | throw "invalid initial state"
  let m := NativeEscrow.start roots.ledger []
  let _ ← runCase ctx d f zeroCase state m
  let (next,after) ← runCase ctx d f partialCase state m
  let _ ← runCase ctx d f second next after
  let _ ← runCase ctx d f full state m
  let reject := fun oracle c reason => do
    match runCase oracle d f c state m with
    | .ok _ => throw s!"accepted mutation: {reason}"
    | .error msg => demand (msg == reason) s!"expected {reason}, received {msg}"
  reject ctx { partialCase with after := zeroCase.after } "native escrow mismatch"
  reject ctx { partialCase with privateTape := zeroCase.privateTape } "native private tape mismatch"
  reject ctx { partialCase with publicTape := second.publicTape } "native public tape mismatch"
  reject ctx { partialCase with activeGroups := full.activeGroups } "native Impact groups mismatch"
  reject ctx { partialCase with skips := second.skips } "native skip schedule mismatch"
  reject ctx { partialCase with caller := f.owner } "native caller mismatch"
  let withoutHash := { ctx with persistentHash32 := fun _ => .error "hash removed" }
  reject withoutHash partialCase "ledger read failed"
  let withoutNeg := { ctx with jubjub := { ctx.jubjub with neg := fun _ => .error "neg removed" } }
  reject withoutNeg partialCase "witness preparation failed"

end BurnFromNative

open OpenZeppelinPort.ConfidentialTokenBurnFrom

def main (args : List String) : IO Unit := do
  let [fixture,dir] := args | throw <| IO.userError "expected native fixture and artifact directory"
  let raw ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile fixture))
  let stem := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom"
  let zkir := (← IO.FS.readBinFile (stem ++ ".zkir")).data.toList
  let impact := (← IO.FS.readBinFile (stem ++ ".impact.json")).data.toList
  unless CurveCircuit.check zkir && ImpactBytes.check impact do
    throw <| IO.userError "unrecognized delegated burn artifacts"
  let d ← IO.ofExcept ((Noctium.Verification.ArtifactBytes.parse impact).bind ImpactBytes.decode)
  IO.ofExcept (BurnFromNative.check raw d)
  IO.println "burnFrom: four native/source/Impact comparisons passed, including the two-call history"
