import proofs.ConfidentialTokenBurnFromForward
import proofs.ConfidentialTokenBurnFromRecoverLedger
import proofs.ConfidentialTokenBurnFromTotalEffects

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.Soundness

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintSupply (mintEffectContext)
open ConfidentialTokenMintNativeMeaning (Witness)
open CompleteWitness (params readState prepare build)
open ImpactOperands (environment)
open NativeDerivation (oh ol address)
open NativeEscrow (start)
open SourceEncoding (Roots encodeState)

variable {ctx : EvalContext} {state : LedgerState} {r : Roots} {i : PrivateInputs.Inputs}
  {owner : List Nat} {req : EpochWitness.Epoch} {s : CompleteWitness.State}
  {out : CompleteWitness.Result} {circuit impact : ArtifactBytes.Bytes} {steps : List Relation.Step}
  {hash : Hash} {w : Witness} {streams : InputStreams} {prior : List Cell} {last : Machine}

/-- An entrypoint succeeds when each of its stages does. -/
private theorem run_of {call : Entrypoint} {env values final returned : EvalEnv}
    {next : LedgerState} (disclosed : Disclosure.entrypoint call = .ok ())
    (computed : call.circuit.run ctx env = .ok values)
    (effects : runEffectsWithGuardsAndEnv { ctx with
        pagedBindings := call.pagedBindings
        pagedBindingsV2 := call.pagedBindingsV2 } call.effects call.effectGuards
      (values ++ env) (ConfidentialTokenBurn.initial state) = .ok (final, next))
    (returns : Entrypoint.evalReturns { ctx with
        pagedBindings := call.pagedBindings
        pagedBindingsV2 := call.pagedBindingsV2 } call final = .ok returned) :
    call.run ctx env state = .ok (values ++ returned, next) := by
  unfold ConfidentialTokenBurn.initial at effects
  unfold Entrypoint.run
  rw [disclosed]
  simp only [Bind.bind, Except.bind, computed, effects, returns]
  rfl

/-- The source call succeeds on a prepared snapshot with a funded debit. -/
theorem execute (modulus : ctx.modulus = Field.modulus) (encoded : encodeState state = some r)
    (loaded : readState ctx r.ledger i owner = some s)
    (ok : prepare ctx (params i owner req s) = some out) (next_ : s.epochData.next = req)
    (funds : i.amount.val ≤ i.balance.val) (supply : i.amount.val ≤ s.supply.val) :
    ∃ next, burnFromEntry.run ctx (SourceArguments.bindings (params i owner req s)) state =
      .ok (Recover.outputs (params i owner req s) out, next) := by
  have src := CompleteWitness.read_sound loaded
  have ready : Randomizers.Ready ctx (params i owner req s) := ⟨src.identity, src.valid, src.points⟩
  have total : r.supply = s.supply :=
    Option.some.inj ((SourceEncoding.sound encoded).nativeSupply.symm.trans src.supply)
  have found := TotalRecords.recover encoded src.record
  rw [total] at found
  obtain ⟨epochs, advanced⟩ := SourceEncoding.counter_source encoded src.epochData
  rw [next_] at advanced
  have circuit := TotalOutputs.circuit modulus ready ok funds
  obtain ⟨finalEnv, next, effects, caller⟩ := TotalEffects.run (ctx := ctx)
    (state := ConfidentialTokenBurn.initial state) (a := params i owner req s) out modulus ready
    ⟨found.initialized, found.supply, found.keys, found.escrow⟩ epochs advanced supply
  have paged : { ctx with
      pagedBindings := burnFromEntry.pagedBindings
      pagedBindingsV2 := burnFromEntry.pagedBindingsV2 } = mintEffectContext ctx := by
    rw [burnFrom_operations.2.1, burnFrom_operations.2.2.1]
    rfl
  exact ⟨next, run_of TotalInputs.disclosure circuit (paged ▸ effects)
    (paged ▸ TotalEffects.returned ready.digests.validCaller caller)⟩

/-- Run the plan decoded from artifact bytes, with every operand taken from the
circuit wires. Bytes that do not parse and decode have no run. -/
def applyPlan (impact : ArtifactBytes.Bytes) (ctx : EvalContext) (r : Roots) (prior : List Cell)
    (w : Witness) : Option Machine :=
  match ArtifactBytes.parse impact with
  | .error _ => none
  | .ok raw => match ImpactBytes.decode raw with
    | .error _ => none
    | .ok d => ImpactArtifact.run ctx (Recover.wires w) d r.ledger prior

/-- The source transition that an accepted native execution stands for. The witness is
the one that preparation constructs for the recovered arguments. -/
def Matched (ctx : EvalContext) (state : LedgerState) (r : Roots) (w : Witness)
    (streams : InputStreams) (prior : List Cell) (last : Machine) : Prop :=
  ∃ (i : PrivateInputs.Inputs) (req : EpochWitness.Epoch) (s : CompleteWitness.State)
      (next : LedgerState) (successor : Roots),
    let owner := address w oh ol
    let a := params i owner req s
    let out := Recover.result w
    readState ctx r.ledger i owner = some s ∧ prepare ctx a = some out ∧
    streams = CompleteWitness.streams a out w ∧ build a out w = w ∧
    burnFromEntry.run ctx (SourceArguments.bindings a) state =
      .ok (Recover.outputs a out, next) ∧
    encodeState next = some successor ∧
    last = start successor.ledger (SourceImpact.trace s owner w.native prior)

/-- A satisfying assignment and a successful decoded plan imply the source call.
No source run, preparation result or law of the hash and curve oracles is assumed. -/
theorem native_to_source (checked : CurveCircuit.check circuit = Bool.true)
    (decoded : Relation.decodeBytes circuit = .ok steps)
    (plan : ImpactBytes.check impact = Bool.true) (encoded : encodeState state = some r)
    (sat : FullCircuit.Satisfies ctx hash steps w streams)
    (ran : applyPlan impact ctx r prior w = some last) :
    Matched ctx state r w streams prior last := by
  have program := (CurveCircuit.check_sound checked).1
  rw [decoded] at program
  rw [Except.ok.inj program] at sat
  have layout : FullCircuit.Layout NativeProgram.expected :=
    (PrivateTape.check_sound (CurveCircuit.tape_checked checked)).2.1.2.2.1.1.1
  obtain ⟨i, sup, req, rec⟩ := Recover.recover checked sat
  obtain ⟨raw, d, parsed, program, _, _, body, suffix⟩ := ImpactBytes.sound plan
  unfold applyPlan at ran
  rw [parsed] at ran
  dsimp only at ran
  rw [program] at ran
  dsimp only at ran
  obtain ⟨s, load, o⟩ := Recover.loaded sat layout encoded rec body suffix ran
  obtain ⟨ok, same, tapes⟩ := Recover.reconstructed checked sat rec load o
  obtain ⟨next, source⟩ := execute sat.modulus encoded load ok o.next rec.funds
    (o.supply ▸ rec.supply)
  obtain ⟨_, raw', d', successor, final, parsed', program', _, _, action, _⟩ :=
    FullSuccessor.checked_execution checked sat.modulus encoded load ok
      (SourceArguments.self_check _) source plan w hash prior
  cases Except.ok.inj (parsed.symm.trans parsed')
  cases Except.ok.inj (program.symm.trans program')
  rw [← Recover.wires_eq rec o, ran, same] at action
  exact ⟨i, req, s, next, successor, load, ok, tapes.symm, same, source, final,
    Option.some.inj action⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.Soundness
