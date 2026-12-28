import proofs.ConfidentialTokenBurnSoundness
import proofs.ConfidentialTokenBurnFromExact
import scripts.proofs.TokenCallOracle

namespace BurnPlanHistories

open Noctium Noctium.Verification NativeRelation OpenZeppelinPort
open ConfidentialTokenMintImpactMachine (Cell Machine)
open ConfidentialTokenMintCreditCompleteness (maskScalar)
open ConfidentialTokenMintSupply (uint128Max)

abbrev Check := Except String
abbrev Point := Nat × Nat
abbrev Octets := Vector UInt8 32

def demand (ok : _root_.Bool) (message : String) : Check Unit := do
  unless ok do throw message

def generator : Point :=
  (28336281903124990867587793011069573392383982287722241916350956173377953689573,
    39385640392217313770878525135509063452020585410343666726093009378539878503883)

def context : EvalContext := TokenCallOracle.context generator

def octets (byte : UInt8) : Octets := Vector.replicate 32 byte

def accountOf (identity : Octets) : Check (List Nat) :=
  context.persistentHash32 (identity.toList.map UInt8.toNat)

def exponentOf (opening : Octets) : Check Nat := do
  let message := ConfidentialTokenBurn.DigestWitness.secretMessage
    ⟨0, octets 0, opening, 0, octets 0⟩
  return (maskScalar (← context.persistentHash32 message)).val

def keyOf (opening : Octets) : Check Point := do
  context.jubjub.mulGenerator (← exponentOf opening)

def encrypt (key : Point) (amount randomizer : Nat) : Check (Point × Point) := do
  let masked ← context.jubjub.add (← context.jubjub.mulGenerator amount)
    (← context.jubjub.mul key randomizer)
  return (← context.jubjub.mulGenerator randomizer, masked)

def record (name : String) (values : List Nat) : LedgerValue :=
  .composite (.structure s!"OpenZeppelinPort.ConfidentialToken.{name}") (values.map .native)

def pair (p : Point) : List Nat := [p.1, p.2]

def ledger (supply : Nat) (keys balances escrow : List (Value × LedgerValue)) : LedgerState :=
  { trees := [("encryptionKeys", .map keys), ("balances", .map balances), ("pending", .map []),
      ("memos", .map []), ("creditEpochs", .map []), ("escrow", .map escrow),
      ("escrowSpendEpochs", .map [])]
    cells := [("initialized", .bool Bool.true), ("totalSupply", .uint uint128Max supply),
      ("name", .opaqueString "test"), ("symbol", .opaqueString "T"), ("decimals", .uint 255 2)] }

def sameMachine (a b : Machine) : _root_.Bool :=
  a.reads == b.reads && a.stack.map (·.strong) == b.stack.map (·.strong) &&
    a.stack.map (·.node) == b.stack.map (·.node)

def hash : Hash := fun _ => zero

namespace Direct

open ConfidentialTokenBurn
open PrivateTape (Inputs)

structure Artifacts where
  circuit : ArtifactBytes.Bytes
  plan : ArtifactBytes.Bytes
  circuitOk : CompleteWitness.check circuit = Bool.true
  planOk : ImpactBytes.check plan = Bool.true

structure Accepted (a : Artifacts) (state : LedgerState) (reads : List Cell) where
  assigned : ConfidentialTokenMintNativeMeaning.Witness
  last : Machine
  snapshot : SourceState.Snapshot
  streams : InputStreams
  prepared : SourceState.prepare state = some snapshot
  ran : History.applyPlan a.plan context (SourceState.machine snapshot reads) assigned = some last
  source : Soundness.matched context state snapshot streams reads last

def accept (a : Artifacts) (state : LedgerState) (reads : List Cell) (i : Inputs) :
    Check (Accepted a state reads) := do
  match loaded : LedgerWitness.prepare context state i with
  | none => throw "the arguments do not open the entering account"
  | some p =>
    if funds : i.amount.val ≤ i.balance.val then
      if fits : i.amount.val ≤ p.snapshot.roots.supply.val then
        let w := Prepare.build i p.snapshot.roots.supply p.values p.result
          ConfidentialTokenBurnFrom.Exact.blank
        match ran : History.applyPlan a.plan context (SourceState.machine p.snapshot reads) w with
        | none => throw "the emitted plan refused its own witness"
        | some last =>
          have built := LedgerWitness.execute a.planOk a.circuitOk loaded rfl funds fits
            ConfidentialTokenBurnFrom.Exact.blank hash reads
          return ⟨w, last, p.snapshot, _, (LedgerWitness.prepared loaded).1, ran,
            Soundness.native_to_source (CompleteWitness.program a.circuitOk) built.1 a.planOk
              (LedgerWitness.prepared loaded).1 built.2.1 ran⟩
      else throw "the supply does not cover the burn"
    else throw "the balance does not cover the burn"

def step (a : Artifacts) (state : LedgerState) (reads : List Cell) (address : List Nat)
    (i : Inputs) : Check (LedgerState × List Cell) := do
  let some p := LedgerWitness.prepare context state i
    | throw "the arguments do not open the entering account"
  demand (p.result.address == address) "the hash names another account"
  let accepted ← accept a state reads i
  let (_, next) ← burnEntry.run context (Admission.environment address p.values i) state
  let some snapshot := SourceState.prepare next | throw "the source successor does not encode"
  demand (snapshot.roots.supply.val + i.amount.val == p.snapshot.roots.supply.val)
    "the source supply does not match the burn"
  demand (sameMachine accepted.last (SourceState.machine snapshot accepted.last.reads))
    "the plan and the source reach different ledgers"
  demand (accepted.last.reads.length == reads.length + 10) "the plan lost a read"
  if i.amount.val > 0 then
    demand (History.applyPlan a.plan context accepted.last accepted.assigned).isNone
      "the plan accepted a spent witness"
  return (next, accepted.last.reads)

def check (a : Artifacts) : Check Unit := do
  let identity := octets 17
  let opening := octets 7
  let address ← accountOf identity
  let key ← keyOf opening
  let (first, second) ← encrypt key 12 5
  let account := Value.bytes 32 address
  let funded (supply : Nat) := ledger supply [(account, record "JubjubKey" (pair key))]
    [(account, record "SpendableCiphertext" (pair first ++ pair second))] []
  let state := funded 17
  let call (amount : Fin (2 ^ 128)) (balance : Fin (2 ^ 248)) (seed : UInt8) : Inputs :=
    ⟨amount, identity, opening, balance, octets seed⟩
  let _ ← step a state [] address (call 0 12 51)
  let _ ← step a state [] address (call 12 12 51)
  let (next, reads) ← step a state [] address (call 2 12 51)
  let _ ← step a next reads address (call 10 10 52)
  let closed := "the arguments do not open the entering account"
  for (entering, wrong, reason) in [
      (state, call 2 11 51, closed), (state, call 13 12 51, closed),
      (state, {call 2 12 51 with identity := octets 18}, closed),
      (state, {call 2 12 51 with opening := octets 8}, closed),
      (funded 1, call 2 12 51, "the supply does not cover the burn")] do
    match step a entering [] address wrong with
    | .ok _ => throw s!"accepted a wrong argument: {reason}"
    | .error found => demand (found == reason) s!"expected {reason}, got {found}"

end Direct

namespace Delegated

open ConfidentialTokenBurnFrom
open PrivateInputs (Inputs)
open SourceEncoding (Roots encodeState)

structure Artifacts where
  circuit : ArtifactBytes.Bytes
  plan : ArtifactBytes.Bytes
  circuitOk : CurveCircuit.check circuit = Bool.true
  planOk : ImpactBytes.check plan = Bool.true

structure Accepted (a : Artifacts) (state : LedgerState) (reads : List Cell) where
  assigned : ConfidentialTokenMintNativeMeaning.Witness
  last : Machine
  roots : Roots
  streams : InputStreams
  ran : Soundness.applyPlan a.plan context roots reads assigned = some last
  source : Soundness.Matched context state roots assigned streams reads last

def accept (a : Artifacts) (state : LedgerState) (reads : List Cell) (i : Inputs)
    (owner : List Nat) (epoch : EpochWitness.Epoch) : Check (Accepted a state reads) := do
  match encoded : encodeState state with
  | none => throw "the entering ledger does not encode"
  | some roots =>
    match loaded : CompleteWitness.readState context roots.ledger i owner with
    | none => throw "the arguments do not open the entering account"
    | some s =>
      match ready : CompleteWitness.prepare context (CompleteWitness.params i owner epoch s) with
      | none => throw "the arguments do not open the escrow"
      | some out =>
        if bounds : i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.supply.val ∧
            epoch.val = s.epochData.prior.getD 0 + 1 then
          let w := CompleteWitness.build (CompleteWitness.params i owner epoch s) out Exact.blank
          match ran : Soundness.applyPlan a.plan context roots reads w with
          | none => throw "the emitted plan refused its own witness"
          | some last =>
            have sat := (CompleteWitness.ledger_iff a.circuitOk rfl loaded ready Exact.blank
              hash).mpr bounds
            return ⟨w, last, roots, _, ran, Soundness.native_to_source a.circuitOk
              (CurveCircuit.check_sound a.circuitOk).1 a.planOk encoded sat ran⟩
        else throw "the balance, supply or epoch does not allow the burn"

def step (a : Artifacts) (state : LedgerState) (reads : List Cell) (owner : List Nat)
    (i : Inputs) (epoch : EpochWitness.Epoch) : Check (LedgerState × List Cell) := do
  let accepted ← accept a state reads i owner epoch
  let some s := CompleteWitness.readState context accepted.roots.ledger i owner
    | throw "the arguments do not open the entering account"
  let (_, next) ← burnFromEntry.run context
    (SourceArguments.bindings (CompleteWitness.params i owner epoch s)) state
  let some successor := encodeState next | throw "the source successor does not encode"
  demand (successor.supply.val + i.amount.val == accepted.roots.supply.val)
    "the source supply does not match the burn"
  demand (sameMachine accepted.last (NativeEscrow.start successor.ledger accepted.last.reads))
    "the plan and the source reach different ledgers"
  demand (Soundness.applyPlan a.plan context successor accepted.last.reads
    accepted.assigned).isNone "the plan accepted a spent witness"
  return (next, accepted.last.reads)

def check (a : Artifacts) : Check Unit := do
  let identity := octets 18
  let opening := octets 8
  let owner ← accountOf (octets 17)
  let spender ← accountOf identity
  let ownerKey ← keyOf (octets 7)
  let spenderKey ← keyOf opening
  let (s1, s2) ← encrypt spenderKey 5 3
  let (o1, o2) ← encrypt ownerKey 5 4
  let memo ← context.jubjub.mulGenerator 6
  let escrow := record "EscrowEntry" ([s1, s2, o1, o2, memo].flatMap pair ++ [9])
  let account := Value.bytes 32
  let state := ledger 12
    [(account owner, record "JubjubKey" (pair ownerKey)),
      (account spender, record "JubjubKey" (pair spenderKey))]
    [] [(account owner, .map [(account spender, escrow)])]
  let call (amount balance : Fin (2 ^ 128)) (seed : UInt8) : Inputs :=
    ⟨amount, identity, opening, balance, octets seed⟩
  let _ ← step a state [] owner (call 0 5 51) 1
  let _ ← step a state [] owner (call 5 5 51) 1
  let (next, reads) ← step a state [] owner (call 2 5 51) 1
  let _ ← step a next reads owner (call 3 3 52) 2
  for (wrong, account, epoch, reason) in [
      (call 2 4 51, owner, 1, "the arguments do not open the escrow"),
      ({call 2 5 51 with identity := octets 19}, owner, 1,
        "the arguments do not open the entering account"),
      (call 2 5 51, spender, 1, "the arguments do not open the entering account"),
      (call 2 5 51, owner, 2, "the balance, supply or epoch does not allow the burn")] do
    match step a state [] account wrong epoch with
    | .ok _ => throw s!"accepted a wrong argument: {reason}"
    | .error found => demand (found == reason) s!"expected {reason}, got {found}"

end Delegated

def load (directory name suffix : String) : IO ArtifactBytes.Bytes := do
  let file := System.FilePath.mk directory / s!"OpenZeppelinPort.ConfidentialToken.{name}.{suffix}"
  return (← IO.FS.readBinFile file).data.toList

def direct (directory : String) : IO Unit := do
  let circuit ← load directory "burn" "zkir"
  let plan ← load directory "burn" "impact.json"
  if circuitOk : ConfidentialTokenBurn.CompleteWitness.check circuit = Bool.true then
    if planOk : ConfidentialTokenBurn.ImpactBytes.check plan = Bool.true then
      IO.ofExcept (Direct.check ⟨circuit, plan, circuitOk, planOk⟩)
    else throw (IO.userError "burn: the emitted plan is not the plan of the theorem")
  else throw (IO.userError "burn: the emitted circuit is not the circuit of the theorem")

def delegated (directory : String) : IO Unit := do
  let circuit ← load directory "burnFrom" "zkir"
  let plan ← load directory "burnFrom" "impact.json"
  if circuitOk : ConfidentialTokenBurnFrom.CurveCircuit.check circuit = Bool.true then
    if planOk : ConfidentialTokenBurnFrom.ImpactBytes.check plan = Bool.true then
      IO.ofExcept (Delegated.check ⟨circuit, plan, circuitOk, planOk⟩)
    else throw (IO.userError "burnFrom: the emitted plan is not the plan of the theorem")
  else throw (IO.userError "burnFrom: the emitted circuit is not the circuit of the theorem")

end BurnPlanHistories

def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected the token directory")
  BurnPlanHistories.direct directory
  BurnPlanHistories.delegated directory
  IO.println "burn and burnFrom: the emitted plans ran four calls each and matched the source"
