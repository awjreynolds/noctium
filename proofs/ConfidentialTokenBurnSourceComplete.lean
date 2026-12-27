import proofs.ConfidentialTokenBurnSourceInputs
import proofs.ConfidentialTokenBurnSourceExecution

namespace OpenZeppelinPort.ConfidentialTokenBurn.SourceComplete

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenBurnFrom.FullCircuit (Satisfies)
open ConfidentialTokenTransferLedger (spendableAt spendableCiphertext)

variable {plan circuit : ArtifactBytes.Bytes} {ctx : EvalContext} {env outputs : EvalEnv}
  {state next : LedgerState} {snap : SourceState.Snapshot}

/-- From an actual successful source call, recover the private tape, construct
every wire, run the decoded plan and identify the re-encoded source successor.
The only curve law needed is preservation of accepted input coordinates. -/
theorem source_to_witness
    (planOk : ImpactBytes.check plan = Bool.true)
    (checked : CompleteWitness.check circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (coordinates : ∀ {x y p}, ctx.jubjub.fromCoordinates x y = .ok p → p = (x,y))
    (snapshot : SourceState.prepare state = some snap)
    (success : burnEntry.run ctx env state = .ok (outputs, next)) :
    ∃ i p t, SourceInputs.decode env = some i ∧ SourceTrace.Bound env i ∧
      LedgerWitness.prepare ctx state i = some p ∧ p.snapshot = snap ∧
      SourceState.prepare next = some t ∧
      env.lookup "accountId" = some (.bytes 32 p.result.address) ∧
      spendableAt next p.result.address = some (spendableCiphertext
        p.result.curve.first.1 p.result.curve.first.2 p.result.curve.second.1 p.result.curve.second.2) ∧
      i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ snap.roots.supply.val ∧
      Circuit.decodeBytes circuit = .ok NativeProgram.expected ∧
      ∀ (base : Witness) (hash : Hash) (reads : List Cell),
        let w := Prepare.build i snap.roots.supply p.values p.result base
        Satisfies ctx hash NativeProgram.expected w (CompleteWitness.streams i
          snap.roots.supply p.result.address p.values) ∧
        ImpactBytes.execute plan ctx (ReadCircuit.prepare w.native p.result.address)
          (SourceState.machine snap reads) = some (SourceState.machine t
            (Reads.trace reads p.result.address p.values.keyFields p.values.balance ++
              [.scalar (NativeState.sized 16 (scalar snap.roots.supply.val))])) := by
  obtain ⟨values, _, run, _⟩ := run_steps ctx env outputs state next success
  obtain ⟨i, decoded, bound⟩ := SourceInputs.decoded run
  obtain ⟨p, rfl, loaded, account, _, _, _, _, funds, available, written⟩ :=
    SourceExecution.prepared modulus coordinates bound snapshot success
  obtain ⟨t, accepted, _⟩ := LedgerWitness.source_match loaded modulus account bound.value
    available written success []
  have parsed : Circuit.decodeBytes circuit = .ok NativeProgram.expected := by
    obtain ⟨steps, parsed, layout⟩ := NativeProgram.check_sound (CompleteWitness.program checked)
    rw [layout.1] at parsed
    exact parsed
  refine ⟨i,p,t,decoded,bound,loaded,rfl,accepted,account,written,funds,available,parsed,?_⟩
  intro base hash reads
  obtain ⟨_, sat, executed⟩ := LedgerWitness.execute planOk checked loaded modulus funds
    available base hash reads
  obtain ⟨other, encoded, same⟩ := LedgerWitness.source_match loaded modulus account bound.value
    available written success reads
  have eq := Option.some.inj (accepted.symm.trans encoded)
  subst other
  exact ⟨sat, executed.trans (congrArg some same)⟩

open ConfidentialTokenMintSupply (uint128Max)
open PrivateTape (Inputs)

namespace Example

def stateFor (addr : List Nat) (supply : Nat) : LedgerState :=
  let k := Value.bytes 32 addr
  let pk := LedgerValue.composite (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
    [.native 2,.native 0]
  let ct := spendableCiphertext 5 0 22 0
  { trees := [("encryptionKeys", .map [(k,pk)]), ("balances", .map [(k,ct)]),
      ("pending", .map []), ("memos", .map []), ("creditEpochs", .map []),
      ("escrow", .map []), ("escrowSpendEpochs", .map [])]
    cells := [("initialized", .bool Bool.true), ("totalSupply", .uint uint128Max supply),
      ("name", .opaqueString "test"), ("symbol", .opaqueString "T"), ("decimals", .uint 255 2)] }

def arguments (addr : List Nat) (amount : Nat) (balance : Nat := 12) : EvalEnv :=
  [("accountId", .bytes 32 addr), ("value", .uint uint128Max amount),
   ("balanceC1X", .native 5), ("balanceC1Y", .native 0),
   ("balanceC2X", .native 22), ("balanceC2Y", .native 0),
   ("$helper6", .bytes 32 (List.replicate 32 0)), ("$helper8", .bytes 32 (List.replicate 32 7)),
   ("$helper10", .bytes 32 (List.replicate 32 9)), ("$helper14", .uint (2^248-1) balance)]

end Example

open Example

#eval show IO Unit from do
  let addr := List.range 32
  let state := stateFor addr 17
  let some i := SourceInputs.decode (arguments addr 2) | throw <| IO.userError "missing inputs"
  let ctx := Prepare.exampleContext i addr
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let path := dir ++ "/OpenZeppelinPort.ConfidentialToken.burn."
  let plan := (← IO.FS.readBinFile (path ++ "impact.json")).data.toList
  let circuit := (← IO.FS.readBinFile (path ++ "zkir")).data.toList
  unless ImpactBytes.check plan && CompleteWitness.check circuit do
    throw <| IO.userError "unchecked direct burn artifact"
  for n in [0,2,12] do
    let args := arguments addr n
    let (_,next) ← IO.ofExcept (burnEntry.run ctx args state)
    let some input := SourceInputs.decode args | throw <| IO.userError "input decoding failed"
    let some p := LedgerWitness.prepare ctx state input | throw <| IO.userError "preparation failed"
    let some t := SourceState.prepare next | throw <| IO.userError "successor failed"
    let base : Witness := ⟨fun _ => one, fun _ => (1,2), fun _ => ⟨0, by decide⟩, fun _ => []⟩
    let w := Prepare.build input p.snapshot.roots.supply p.values p.result base
    let some result := ImpactBytes.execute plan ctx (ReadCircuit.prepare w.native addr)
        (SourceState.machine p.snapshot []) | throw <| IO.userError "plan failed"
    let trace := Reads.trace [] addr p.values.keyFields p.values.balance ++ [uint128Cell 17]
    let [⟨Bool.true,.array actual⟩] := result.stack | throw <| IO.userError "wrong stack"
    let [⟨Bool.true,.array expected⟩] := (SourceState.machine t trace).stack
      | throw <| IO.userError "wrong source stack"
    unless actual == expected && actual.length == 12 && result.reads == trace &&
        t.roots.supply.val == 17 - n && (w.native "%v138").val == 12 - n do
      throw <| IO.userError "source and plan disagree"
  let args := arguments addr 2
  for bad in [("$helper6", Value.bytes 32 [1]), ("$helper8", .bytes 32 (List.replicate 32 256)),
      ("$helper10", .bytes 32 []), ("$helper14", .uint uint128Max 12),
      ("$helper14", .uint (2^248-1) (2^248)), ("value", .uint uint128Max (2^128))] do
    if (SourceInputs.decode (bad :: args)).isSome then throw <| IO.userError "accepted malformed tape"
  for (env,st) in [(arguments addr 13,state), (args,stateFor addr 1), (arguments addr.reverse 2,state)] do
    if (burnEntry.run ctx env st).isOk then throw <| IO.userError "invalid source call accepted"
  let .error "circuit constraint failed" := burnEntry.run ctx (arguments addr 2 11) state
    | throw <| IO.userError "wrong failure for false opening"
  IO.println "Direct burn source and checked plan matched 3 successors and rejected 10 changes"

end OpenZeppelinPort.ConfidentialTokenBurn.SourceComplete
