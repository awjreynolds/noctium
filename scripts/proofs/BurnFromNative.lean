import scripts.proofs.BurnOracle
import proofs.ConfidentialTokenBurnFromArtifactRetry
import proofs.ConfidentialTokenBurnFromExact

/- Differential check for the synthetic native burnFrom history. The finite
oracle tables are generated in the replay scratch directory by the Rust test.
Missing calls fail. No native results are substituted for source computations. -/
namespace BurnFromNative

open Lean (Json fromJson?)
open Noctium Noctium.Verification OpenZeppelinPort
open ConfidentialTokenBurnFrom
open ConfidentialTokenMintImpactMachine (Cell Machine Node)
open ConfidentialTokenMintSupply (uint128Max)

open BurnOracle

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

structure Plan where
  bytes : ArtifactBytes.Bytes
  decoded : ImpactBytes.Decoded

/-- Read wires that the plan compares with the entering ledger or the request. -/
def observed : List String :=
  [NativeDerivation.ol, NativeDerivation.sl, "%v1", Registration.initFlag, Registration.ownerFlag,
    Registration.spenderFlag, Registration.sx, Registration.oy, EscrowRead.ownerFlag,
    EscrowRead.spenderFlag, EpochOwner.flag, EpochInit.flag, SpendEpoch.requested,
    SpendEpoch.actual, NativeSupply.current] ++ EscrowRead.wires

/-- The plan run from circuit wires must reach the source successor, and must
reject a change to any wire it compares. These cases satisfy every premise of
`Exact.iff_source` except circuit satisfaction, which that theorem supplies. -/
def checkWires (ctx : EvalContext) (plan : Plan) (r : SourceEncoding.Roots)
    (prior : List Cell) (w : ConfidentialTokenMintNativeMeaning.Witness)
    (ledger : List Node) (reads : List Cell) : Check Unit := do
  let some reached := Soundness.applyPlan plan.bytes ctx r prior w
    | throw "plan rejected its own wires"
  let [⟨Bool.true, .array xs⟩] := reached.stack | throw "invalid wire successor stack"
  demand (xs == ledger && reached.reads == reads) "wire operands reach another successor"
  let tape := Std.HashMap.ofList <|
    (observed ++ Streams.publicNames ++ Streams.privateNames).map fun n => (n, w.native n)
  for name in observed do
    let changed := { w with native := fun n => match tape[n]? with
      | some v => if n == name then NativeRelation.scalar (v.val + 1) else v
      | none => w.native n }
    demand (ImpactArtifact.run ctx (Recover.wires changed) plan.decoded r.ledger prior).isNone
      s!"plan accepted a changed {name}"
  demand (Soundness.applyPlan (plan.bytes.drop 1) ctx r prior w).isNone
    "plan ran on malformed bytes"

def runCase (ctx : EvalContext) (plan : Plan) (f : Fixture) (c : Sample)
    (state : LedgerState) (m : Machine) : Check (LedgerState × Machine) := do
  let d := plan.decoded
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
  demand (outputs == Recover.outputs a out) "unexpected source outputs"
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
  let typed := Exact.tapes a
  demand (typed.publicValues == streams.publicValues &&
    typed.privateValues == streams.privateValues) "typed arguments name another tape"
  demand (result.reads == Exact.trace a s m.reads) "typed arguments name another trace"
  let some record := LedgerRecord.resolve ys f.owner f.spender | throw "missing escrow"
  demand (record.data.values.map Fin.val == c.after) "native escrow mismatch"
  demand (successor.supply.val == c.supply) "native supply mismatch"
  let some snap := LedgerCounter.resolve ys f.owner f.spender | throw "missing counter"
  demand (snap.prior == some c.epoch) "native counter mismatch"
  demand ((ArtifactHistory.applyCall ctx d result call).isNone) "Impact accepted stale counter"
  checkWires ctx plan roots m.reads w ys result.reads
  return (next,result)

def check (raw : Json) (plan : Plan) : Check Unit := do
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
  let _ ← runCase ctx plan f zeroCase state m
  let (next,after) ← runCase ctx plan f partialCase state m
  let _ ← runCase ctx plan f second next after
  let _ ← runCase ctx plan f full state m
  let reject := fun oracle c reason => do
    match runCase oracle plan f c state m with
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

/-- The published statement, with both sides written out. A theorem that gains a
premise or loses a conclusion no longer has this type. -/
example {ctx : EvalContext} {state : LedgerState} {r : SourceEncoding.Roots}
    {circuit impact : ArtifactBytes.Bytes} {streams : NativeRelation.InputStreams}
    {prior : List Cell} {last : Machine} (checked : CurveCircuit.check circuit = Bool.true)
    (plan : ImpactBytes.check impact = Bool.true)
    (encoded : SourceEncoding.encodeState state = some r)
    (modulus : ctx.modulus = Field.modulus) (hash : NativeRelation.Hash) :
    (∃ steps w, Relation.decodeBytes circuit = .ok steps ∧
      FullCircuit.Satisfies ctx hash steps w streams ∧
      Soundness.applyPlan impact ctx r prior w = some last) ↔
    ∃ i owner req s outputs next successor,
      CompleteWitness.readState ctx r.ledger i owner = some s ∧
      streams = Exact.tapes (CompleteWitness.params i owner req s) ∧
      burnFromEntry.run ctx
        (SourceArguments.bindings (CompleteWitness.params i owner req s)) state =
          .ok (outputs, next) ∧
      SourceEncoding.encodeState next = some successor ∧
      last = NativeEscrow.start successor.ledger
        (Exact.trace (CompleteWitness.params i owner req s) s prior) :=
  Exact.iff_source checked plan encoded modulus hash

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
  IO.ofExcept (BurnFromNative.check raw ⟨impact, d⟩)
  IO.println "burnFrom: four native/source/Impact comparisons passed, including the two-call history"
