import proofs.ConfidentialTokenBurnFromSoundness

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.Exact

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintNativeMeaning (Witness ValidDigest)
open ConfidentialTokenMintCreditCompleteness (low high)
open CompleteWitness (params readState prepare build)
open ImpactOperands (environment)
open NativeDerivation (oh ol sh sl address)
open NativeEscrow (start)
open Randomizers (Params)
open Soundness (applyPlan)
open SourceEncoding (Roots encodeState)

variable {ctx : EvalContext} {state : LedgerState} {r : Roots} {i : PrivateInputs.Inputs}
  {owner : List Nat} {req : EpochWitness.Epoch} {s : CompleteWitness.State} {a : Params}
  {out : CompleteWitness.Result} {circuit impact : ArtifactBytes.Bytes}
  {steps : List Relation.Step} {w : Witness} {streams : InputStreams} {prior : List Cell}
  {last : Machine}

/-- A witness with no information, used where every read wire is installed. -/
def blank : Witness := ⟨fun _ => zero, fun _ => (0, 1), fun _ => ⟨0, by decide⟩, fun _ => []⟩

/-- The public and private tapes of the typed arguments. -/
def tapes (a : Params) : InputStreams := PrivateTape.streams a.input (a.build blank)

/-- The cells the plan reads for the typed arguments. -/
def trace (a : Params) (s : CompleteWitness.State) (prior : List Cell) : List Cell :=
  SourceImpact.trace s a.owner (a.build blank).native prior

private theorem tapes_built (base : Witness) :
    CompleteWitness.streams a out base = tapes a := by
  have same : Streams.publicNames.map
      (CurveCircuit.beforePrivate a out.hashes out.curve out.memo base).native =
      Streams.publicNames.map (a.build blank).native := by rfl
  exact congrArg (fun xs => (⟨xs, _⟩ : InputStreams)) same

private theorem trace_built (base : Witness) :
    SourceImpact.trace s a.owner (build a out base).native prior = trace a s prior := by rfl

private theorem address_built {hi lo : String} {bs : List Nat} (valid : ValidDigest bs)
    (top : w.native hi = scalar (high bs)) (rest : w.native lo = scalar (low bs)) :
    address w hi lo = bs := by
  unfold address
  rw [top, rest]
  exact (ConfidentialTokenMintSeedCompleteness.unpack valid).2.2.symm

private theorem octets_built {b : NativeBytes.Block} {x : PrivateInputs.Octets}
    (h : PrivateInputs.HasBlock b x w) : b.bytes w = x.toList.map UInt8.toNat := by
  apply List.ext_getElem
  · simp [NativeBytes.Block.bytes]
  · intro j hj hj'
    have lt : j < 32 := by simpa [NativeBytes.Block.bytes] using hj
    simp only [NativeBytes.Block.bytes, List.getElem_map, List.getElem_range, h.readByte j lt]
    simp only [PrivateInputs.byte, Vector.getElem_toList, Vector.getElem?_eq_getElem lt,
      Option.getD_some]
    exact scalar_no_wrap _ (Nat.lt_trans (UInt8.toNat_lt _) (by decide))

/-- Any witness installed for the typed arguments carries their operands. -/
private theorem wires_assigned (loaded : readState ctx r.ledger i owner = some s)
    (b : Randomizers.Assigned (params i owner req s) w)
    (results : NativeEscrow.resultFields w.native =
      ImpactOperands.result (params i owner req s) out) :
    Recover.wires w = environment (params i owner req s) s
      (Recover.outputs (params i owner req s) out) := by
  have src := CompleteWitness.read_sound loaded
  obtain ⟨tape, debit, caller, epochs, setup, stored⟩ := b
  obtain ⟨outer, inner⟩ := CounterSetup.flags
    (LedgerCounter.resolve_iff.mp src.epochData).stored setup
  have limbs := setup
  simp only [CounterSetup.Bound, CounterSetup.fields, List.forall_mem_cons] at limbs
  have ownerAt := address_built src.valid limbs.1 limbs.2.1
  have spenderAt := address_built src.identity.validCaller
    (caller.wires _ _ (List.mem_cons_self ..))
    (caller.wires _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have old := (RecordCircuit.stored_values stored).1
  have rows := stored.native
  simp only [RecordInputs.fields, List.forall_mem_cons] at rows
  have requested : (w.native SpendEpoch.requested).val = req.val := by
    rw [epochs.requestAt]
    exact scalar_no_wrap _ (Nat.lt_trans req.isLt (by decide))
  have seen : (w.native SpendEpoch.actual).val = s.epochData.next.val := by
    rw [epochs.actualAt]
    exact scalar_no_wrap _ (Nat.lt_trans s.epochData.next.isLt (by decide))
  have bits (x : _root_.Bool) : decide (bit x = one) = x := by cases x <;> decide
  simp only [params] at rows old ownerAt spenderAt debit results
  dsimp only [Recover.wires, Recover.nat, Recover.flag, Recover.pair, environment,
    SourceArguments.bindings, ImpactOperands.reads, Recover.outputs, params]
  simp only [SourceArguments.octets, SourceArguments.pointValue, ownerAt, spenderAt, outer,
    inner, bits, old, results, requested, seen, Registration.initFlag, Registration.ownerFlag,
    Registration.spenderFlag, EscrowRead.ownerFlag, EscrowRead.spenderFlag, Registration.sx,
    Registration.sy, Registration.ox, Registration.oy, decide_true, rows,
    octets_built tape.identity, octets_built tape.opening, octets_built tape.randomness,
    debit.amountAt, debit.balanceAt, debit.supplyAt]
  rfl

/-- The wires of a built witness carry the operands of the snapshot it came from. -/
theorem wires_built (checked : CurveCircuit.check circuit = Bool.true)
    (loaded : readState ctx r.ledger i owner = some s) (base : Witness) :
    let a := params i owner req s
    Recover.wires (build a out base) = environment a s (Recover.outputs a out) := by
  exact wires_assigned loaded (Randomizers.assigned
    (Randomizers.check_sound (CurveCircuit.check_sound checked).2.1).2.1 _ _)
    (ImpactOperands.result_wires checked _ out base)

/-- An accepted native call for this entering ledger, public tape and trace. -/
def Accepted (circuit impact : ArtifactBytes.Bytes) (ctx : EvalContext) (hash : Hash) (r : Roots)
    (streams : InputStreams) (prior : List Cell) (last : Machine) : Prop :=
  ∃ steps w, Relation.decodeBytes circuit = .ok steps ∧
    FullCircuit.Satisfies ctx hash steps w streams ∧ applyPlan impact ctx r prior w = some last

/-- The source side names the entering ledger record, typed arguments, source
interpreter and observations. It mentions neither preparation nor a witness. -/
def Called (ctx : EvalContext) (state : LedgerState) (r : Roots) (streams : InputStreams)
    (prior : List Cell) (last : Machine) : Prop :=
  ∃ (i : PrivateInputs.Inputs) (owner : List Nat) (req : EpochWitness.Epoch)
      (s : CompleteWitness.State) (outputs : EvalEnv) (next : LedgerState) (successor : Roots),
    let a := params i owner req s
    readState ctx r.ledger i owner = some s ∧ streams = tapes a ∧
    burnFromEntry.run ctx (SourceArguments.bindings a) state = .ok (outputs, next) ∧
    encodeState next = some successor ∧ last = start successor.ledger (trace a s prior)

private theorem to_accepted (checked : CurveCircuit.check circuit = Bool.true)
    (plan : ImpactBytes.check impact = Bool.true) (encoded : encodeState state = some r)
    (modulus : ctx.modulus = Field.modulus) (hash : Hash)
    (source : Called ctx state r streams prior last) :
    Accepted circuit impact ctx hash r streams prior last := by
  obtain ⟨i, owner, req, s, outputs, next, successor, load, rfl, run, final, rfl⟩ := source
  obtain ⟨out, ok, sat, raw, d, successor', final', parsed, decoded, _, _, action, _⟩ :=
    Forward.checked_execution checked modulus encoded load (SourceArguments.self_check _) run
      plan blank hash prior
  obtain ⟨funds, supply, epoch⟩ :=
    (CompleteWitness.ledger_iff checked modulus load ok blank hash).mp sat
  have advanced : s.epochData.next = req := Fin.ext
    ((LedgerCounter.resolve_iff.mp (CompleteWitness.read_sound load).epochData).next.trans
      epoch.symm)
  obtain ⟨_, again⟩ := Soundness.execute modulus encoded load ok advanced funds supply
  cases Except.ok.inj (run.symm.trans again)
  cases Option.some.inj (final.symm.trans final')
  rw [← wires_built checked load blank] at action
  rw [← tapes_built (out := out) blank]
  refine ⟨_, _, (CurveCircuit.check_sound checked).1, sat, ?_⟩
  unfold applyPlan
  rw [parsed]
  dsimp only
  rw [decoded]
  exact action

/-- The checked circuit and plan accept exactly the source calls. No law of the
hash or curve oracles is assumed. -/
theorem iff_source (checked : CurveCircuit.check circuit = Bool.true)
    (plan : ImpactBytes.check impact = Bool.true) (encoded : encodeState state = some r)
    (modulus : ctx.modulus = Field.modulus) (hash : Hash) :
    Accepted circuit impact ctx hash r streams prior last ↔
      Called ctx state r streams prior last := by
  refine ⟨?_, to_accepted checked plan encoded modulus hash⟩
  rintro ⟨steps, w, decoded, sat, ran⟩
  obtain ⟨i, req, s, next, successor, load, _, tape, built, source, final, same⟩ :=
    Soundness.native_to_source checked decoded plan encoded sat ran
  refine ⟨i, _, req, s, _, next, successor, load, tape.trans (tapes_built w), source, final, ?_⟩
  rw [same, ← trace_built (out := Recover.result w) w, built]
  rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom.Exact
