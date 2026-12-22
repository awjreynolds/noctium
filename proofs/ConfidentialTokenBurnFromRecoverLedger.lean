import proofs.ConfidentialTokenBurnFromImpactArtifact
import proofs.ConfidentialTokenBurnFromRecoverPlan
import proofs.ConfidentialTokenBurnFromRecoverWitness

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.Recover

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintNativeMeaning (Witness ValidDigest)
open ConfidentialTokenMintSupply (uint128Max)
open CompleteWitness (State params readState prepare build streams)
open CounterSetup (Presence)
open ImpactOperands (environment nativeBindings outputNames matchesResults)
open NativeDerivation (oh ol sh sl address)
open NativeEscrow (Entries start)
open Randomizers (Params)
open SourceEncoding (Roots encodeState)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {streams : InputStreams}
  {bytes : ArtifactBytes.Bytes} {i : PrivateInputs.Inputs} {sup : DebitWitness.Amount}
  {req : EpochWitness.Epoch} {state : LedgerState} {r : Roots} {prior : List Cell}
  {last : Machine}

/-- The values a source call returns, in declaration order. -/
def outputs (a : Params) (out : CompleteWitness.Result) : EvalEnv :=
  [("result.spenderKeyX", .native a.record.spenderKey.1.val),
   ("result.spenderKeyY", .native a.record.spenderKey.2.val)] ++
  nativeBindings outputNames (ImpactOperands.result a out) ++
  [("caller", .bytes 32 a.digests.caller)]

private def nat (w : Witness) (n : String) : Value := .native (w.native n).val
private def flag (w : Witness) (n : String) : Value := .bool (decide (w.native n = one))
private def pair (w : Witness) (x y : String) : Value :=
  .jubjubPoint (w.native x).val (w.native y).val

/-- Operands of the plan read from circuit wires alone. Membership bits, stored
records and the counter come from public inputs, and returned coordinates from the
computed wires. Neither a source run nor the entering ledger is mentioned. -/
def wires (w : Witness) : EvalEnv :=
  [("fromAddress", .bytes 32 (address w oh ol)), ("spenderId", .bytes 32 (address w sh sl)),
   ("ownerPk", pair w "%v1" "%v2"), ("spenderC1", pair w "%v4" "%v5"),
   ("spenderC2", pair w "%v7" "%v8"), ("ownerC1", pair w "%v10" "%v11"),
   ("ownerC2", pair w "%v13" "%v14"),
   ("spendEpoch", .uint (2^64-1) (w.native SpendEpoch.requested).val),
   ("value", .uint uint128Max (w.native NativeSupply.debit).val),
   ("$helper9", .bytes 32 (NativeBytes.identity.bytes w)),
   ("$helper11", .bytes 32 (NativeBytes.secret.bytes w)),
   ("$helper18", .uint (2^248-1) (w.native NativeEscrow.balance).val),
   ("$helper21", .bytes 32 (NativeBytes.seed.bytes w)),
   ("isInitialized", flag w Registration.initFlag),
   ("ownerRegistered", flag w Registration.ownerFlag),
   ("spenderRegistered", flag w Registration.spenderFlag),
   ("ownerEscrowPresent", flag w EscrowRead.ownerFlag),
   ("escrowPresent", flag w EscrowRead.spenderFlag),
   ("spendEpochOwnerPresent", flag w EpochOwner.flag),
   ("spendEpochPresent", flag w EpochInit.flag),
   ("actualSpendEpoch", .uint (2^64-1) (w.native SpendEpoch.actual).val),
   ("currentSupply", .uint uint128Max (w.native NativeSupply.current).val),
   ("storedSpenderKey_x", nat w Registration.sx), ("storedSpenderKey_y", nat w Registration.sy),
   ("storedOwnerKey_x", nat w Registration.ox), ("storedOwnerKey_y", nat w Registration.oy)] ++
  nativeBindings EscrowRead.names (EscrowRead.oldFields w.native) ++
  [("result.spenderKeyX", nat w "%v264"), ("result.spenderKeyY", nat w "%v265")] ++
  nativeBindings outputNames (NativeEscrow.resultFields w.native) ++
  [("caller", .bytes 32 (address w sh sl))]

/-- A snapshot whose observations are the ones claimed on the wires. -/
structure Observes (w : Witness) (sup : DebitWitness.Amount) (req : EpochWitness.Epoch)
    (s : State) : Prop where
  digests : s.d = digests w
  supply : s.supply = sup
  record : s.record.data = record w
  next : s.epochData.next = req
  outer : s.epochData.previous.isSome = decide (w.native EpochOwner.flag = one)
  inner : s.epochData.prior.isSome = decide (w.native EpochInit.flag = one)

private theorem returned (rec : Recovered ctx w streams i sup req) (p : Presence) :
    NativeEscrow.resultFields w.native =
      ImpactOperands.result (args w i sup req p) (Recover.result w) := by
  have h := (rec.curveAt p).fields
  simp only [CurveWitness.values, List.forall_mem_cons] at h
  change [w.native "%v266", w.native "%v267", w.native "%v268", w.native "%v269",
    w.native "%v270", w.native "%v271", w.native "%v272", w.native "%v273", w.native "%v274",
    w.native "%v275", w.native "%v276"] = _
  simp only [h, ImpactOperands.result, Recover.result]

theorem returned_matches (a : Params) (out : CompleteWitness.Result) :
    matchesResults (outputs a out) a out = Bool.true := by
  rw [ImpactOperands.matches_iff]
  simp only [ImpactOperands.result, outputNames, nativeBindings, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩

/-- The wire operands are exactly the operands of the matching snapshot. -/
theorem wires_eq (rec : Recovered ctx w streams i sup req) {s : State} (o : Observes w sup req s) :
    let a := params i (address w oh ol) req s
    wires w = environment a s (outputs a (Recover.result w)) := by
  have rows := rec.prior.record.native
  simp only [RecordInputs.fields, List.forall_mem_cons] at rows
  have old := (RecordCircuit.stored_values rec.prior.record).1
  have small : req.val < Field.modulus := Nat.lt_trans req.isLt (by decide)
  have results := returned rec .existing
  obtain ⟨d, supply, epochs, stored⟩ := s
  obtain ⟨rfl, rfl, data, next, outer, inner⟩ := o
  dsimp only at data next outer inner
  dsimp only [wires, environment, SourceArguments.bindings, ImpactOperands.reads, outputs, params]
  simp only [SourceArguments.octets, SourceArguments.pointValue, rec.spender, data, next, outer,
    inner, old, results, flag, nat, pair, Registration.initFlag, Registration.ownerFlag,
    Registration.spenderFlag, EscrowRead.ownerFlag, EscrowRead.spenderFlag, Registration.sx,
    Registration.sy, Registration.ox, Registration.oy, decide_true, rows, rec.identity,
    rec.opening, rec.randomness, rec.prior.debit.amountAt, rec.prior.debit.balanceAt,
    rec.prior.debit.supplyAt, rec.epoch.requestAt, rec.epoch.actualAt, scalar_no_wrap _ small]
  rfl

private theorem snapshot (w : Witness) (sup : DebitWitness.Amount) (req : EpochWitness.Epoch) :
    ∃ s, Observes w sup req s :=
  ⟨⟨digests w, sup, ⟨[], if w.native EpochOwner.flag = one then some [] else none,
      if w.native EpochInit.flag = one then some 0 else none, req⟩, [], [], [], record w⟩,
    rfl, rfl, rfl, rfl, by dsimp only; split <;> simp [*], by dsimp only; split <;> simp [*]⟩

private theorem assemble {e : EvalEnv} {d : ImpactBytes.Decoded} {m : Machine}
    {xs : Ledger} {o1 o2 o3 o4 o5 o6 o7 : List Concrete} {o8 : List NativeState.Op}
    (body : d.body = ImpactBytes.operations)
    (ran : ImpactArtifact.run ctx e d xs prior = some m)
    (h1 : evaluateOperations ctx e Arguments.schedule = some o1)
    (h2 : evaluateOperations ctx e Registration.schedule = some o2)
    (h3 : evaluateOperations ctx e EscrowRead.schedule = some o3)
    (h4 : evaluateOperations ctx e EpochOwner.schedule = some o4)
    (h5 : evaluateOperations ctx e EpochInit.schedule = some o5)
    (h6 : evaluateOperations ctx e SpendEpoch.schedule = some o6)
    (h7 : evaluateOperations ctx e NativeEscrow.schedule = some o7)
    (h8 : ImpactPlanAgreement.evaluatePlan 3 ctx e d.suffix = some o8) :
    (o1 ++ (o2 ++ (o3 ++ (o4 ++ (o5 ++ (o6 ++ (o7 ++ o8.map Concrete.scalar))))))).foldlM
      applyOp (start xs prior) = some m := by
  unfold ImpactArtifact.run at ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  rw [body, h8] at ran
  simpa only [ImpactBytes.operations, evaluateOperations_append, h1, h2, h3, h4, h5, h6, h7,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.append_assoc] using ran

/-- The decoded plan evaluates to one fixed operation list, chosen by the witness.
No ledger value enters this evaluation. -/
theorem evaluated {d : ImpactBytes.Decoded} (modulus : ctx.modulus = Field.modulus)
    (rec : Recovered ctx w streams i sup req)
    (rows : FullCircuit.Projections ctx hash w streams)
    (body : d.body = ImpactBytes.operations)
    (suffix : ImpactScheduleComparison.«matches» 5 d.suffix NativeSupply.referencePlan =
      Bool.true)
    (ran : ImpactArtifact.run ctx (wires w) d r.ledger prior = some last) :
    (RecoverPlan.operations (address w oh ol) (address w sh sl) w.native
      (decide (w.native EpochOwner.flag = one)) (decide (w.native EpochInit.flag = one))).foldlM
        applyOp (start r.ledger prior) = some last := by
  obtain ⟨s, o⟩ := snapshot w sup req
  have same := wires_eq rec o
  obtain ⟨d', supply, epochs, stored⟩ := s
  have shape := o
  obtain ⟨rfl, rfl, data, next, outer, inner⟩ := o
  dsimp only at data next outer inner
  let s : State := ⟨digests w, supply, epochs, stored⟩
  let a := params i (address w oh ol) req s
  have ready : Randomizers.Ready ctx a := ⟨rec.caller, rec.owner, by
    change RecordInputs.Ready ctx _ stored.data
    rw [data]; exact rec.points⟩
  have recordAt : RecordInputs.Bound stored.data w := by rw [data]; exact rec.prior.record
  have epochAt : EpochWitness.Bound req epochs.next w := by rw [next]; exact rec.epoch
  have call := ImpactOperands.call_check a s (outputs a (Recover.result w))
  rw [← same] at call
  obtain ⟨fromKey, spenderKey, argsAt, _⟩ :=
    SourceArguments.agreement_of modulus ready rec.prior.debit recordAt epochAt call
  have results : NativeEscrow.resultFields w.native =
      ImpactOperands.result a (Recover.result w) := returned rec .existing
  have op := ImpactOperands.construct_of (s := s) modulus recordAt epochAt
    rec.prior.debit.supplyAt rec.prior.debit.amountAt results (returned_matches a _)
  rw [← same] at op
  have parent := op.parent
  have child := op.child
  dsimp only [s] at parent child
  rw [outer] at parent
  rw [inner] at child
  have keys := rec.prior.record.native
  simp only [RecordInputs.fields, List.forall_mem_cons] at keys
  have spenderAt : [w.native Registration.sx, w.native Registration.sy] =
      Registration.spenderValues w.native := by
    simp only [Registration.sx, Registration.sy, Registration.spenderValues, keys]
  have ownerAt : [w.native Registration.ox, w.native Registration.oy] =
      Registration.ownerValues w.native := by
    simp only [Registration.ox, Registration.oy, Registration.ownerValues, keys]
  have storedS := op.spenderKey
  have storedO := op.ownerKey
  rw [spenderAt] at storedS
  rw [ownerAt] at storedO
  obtain ⟨_, _, _, _, supplySat⟩ :=
    Streams.bind_all rows.bound rows.escrowRead rows.owner rows.epochInit rows.epoch rows.supply
  have tail := ImpactRun.supply_eval supplySat suffix modulus op.supply op.amount
  change evaluate ctx (wires w) (.ref "spenderId") =
    some (.bytes 32 (digests w).caller) at spenderKey
  rw [rec.spender] at spenderKey
  exact assemble body ran (Arguments.evaluate_args fromKey spenderKey argsAt)
    (Registration.evaluate_reads fromKey spenderKey op.initialized op.ownerRegistered
      op.spenderRegistered storedS storedO)
    (EscrowRead.evaluate_read fromKey spenderKey op.account op.allowance op.old)
    (EpochOwner.evaluate_prepare modulus fromKey parent)
    (EpochInit.evaluate_prepare modulus fromKey spenderKey child)
    (SpendEpoch.evaluate_ops fromKey spenderKey op.actual)
    (NativeEscrow.evaluate_write fromKey spenderKey op.written) tail

/-- A finished plan loads the snapshot that the witness claims. The claimed supply,
records, membership bits and counter all agree with the entering ledger. -/
theorem loaded (sat : FullCircuit.Satisfies ctx hash NativeProgram.expected w streams)
    (layout : FullCircuit.Layout NativeProgram.expected)
    (encoded : encodeState state = some r) (rec : Recovered ctx w streams i sup req)
    {d : ImpactBytes.Decoded} (body : d.body = ImpactBytes.operations)
    (suffix : ImpactScheduleComparison.«matches» 5 d.suffix NativeSupply.referencePlan =
      Bool.true)
    (ran : ImpactArtifact.run ctx (wires w) d r.ledger prior = some last) :
    ∃ s, readState ctx r.ledger i (address w oh ol) = some s ∧ Observes w sup req s := by
  have fold := evaluated sat.modulus rec (FullCircuit.derive layout sat) body suffix ran
  obtain ⟨allowances, previous, n, e⟩ := RecoverPlan.entered encoded fold
  have wire : (w.native SpendEpoch.actual).val = req.val := by
    rw [rec.epoch.actualAt, scalar_no_wrap _ (Nat.lt_trans req.isLt (by decide))]
  have total : r.supply = sup := by
    apply Fin.ext
    rw [← rec.prior.debit.supplyAt, ← e.supply,
      scalar_no_wrap _ (Nat.lt_trans r.supply.isLt (by decide))]
  have supply : LedgerCounter.readSupply r.ledger = some sup := by
    rw [← total]
    exact (SourceEncoding.sound encoded).nativeSupply
  have epochs : LedgerCounter.resolve r.ledger (address w oh ol) (digests w).caller =
      some ⟨r.epochs, previous, n, req⟩ := by
    rw [rec.spender]
    exact LedgerCounter.resolve_iff.mpr ⟨rfl, e.parent, e.child, (e.epoch.trans wire).symm⟩
  have stored : LedgerRecord.resolve r.ledger (address w oh ol) (digests w).caller =
      some ⟨r.keys, r.accounts, allowances, record w⟩ := by
    rw [rec.spender]
    refine LedgerRecord.resolve_iff.mpr ⟨rfl, rfl, e.spenderKey, e.ownerKey, rfl, e.account, ?_⟩
    rw [e.allowance, (RecordCircuit.stored_values rec.prior.record).1]
    rfl
  refine ⟨⟨digests w, sup, ⟨r.epochs, previous, n, req⟩, ⟨r.keys, r.accounts, allowances,
    record w⟩⟩, ?_, rfl, rfl, rfl, rfl, e.outer, e.inner⟩
  have valid : (CompleteWitness.digest (address w oh ol) &&
      CompleteWitness.keys ctx (digests w) (record w)) = Bool.true :=
    Bool.and_eq_true_iff.mpr
      ⟨CompleteWitness.digest_iff.mpr rec.owner, CompleteWitness.keys_iff.mpr rec.points⟩
  simp only [readState, CallerWitness.resolve_iff.mpr rec.caller, supply, epochs, stored,
    Except.toOption, bind, Option.bind_some, valid, ite_true]

/-- The ledger fixes the presence bits, so an accepted witness is the one that
preparation builds, on the same tapes. -/
theorem reconstructed (checked : CurveCircuit.check bytes = Bool.true)
    (sat : FullCircuit.Satisfies ctx hash NativeProgram.expected w streams)
    (rec : Recovered ctx w streams i sup req) {s : State}
    (load : readState ctx r.ledger i (address w oh ol) = some s) (o : Observes w sup req s) :
    let a := params i (address w oh ol) req s
    prepare ctx a = some (Recover.result w) ∧ build a (Recover.result w) w = w ∧
      CompleteWitness.streams a (Recover.result w) w = streams := by
  have facts := LedgerCounter.resolve_iff.mp (CompleteWitness.read_sound load).epochData
  have outer := o.outer
  have inner := o.inner
  have present : (∃ n, s.epochData.prior = some n) → ∃ es, s.epochData.previous = some es := by
    rintro ⟨n, at_⟩
    cases found : s.epochData.previous with
    | some es => exact ⟨es, rfl⟩
    | none =>
      have stored := facts.stored
      rw [found, at_] at stored
      contradiction
  have nested : w.native EpochInit.flag = one → w.native EpochOwner.flag = one := by
    intro on
    rw [on, decide_eq_true rfl, Option.isSome_iff_exists] at inner
    obtain ⟨es, at_⟩ := present inner
    rw [at_] at outer
    exact of_decide_eq_true outer.symm
  have same : params i (address w oh ol) req s = args w i sup req (presence w) := by
    have p : CounterSetup.presence s.epochData.previous s.d.caller = presence w := by
      unfold CounterSetup.presence presence
      have stored := facts.stored
      cases found : s.epochData.previous with
      | none =>
        rw [found] at outer
        have off : ¬ w.native EpochOwner.flag = one := of_decide_eq_false outer.symm
        simp only [ite_eq_right off]
      | some es =>
        rw [found] at outer stored
        have on : w.native EpochOwner.flag = one := of_decide_eq_true outer.symm
        change es.lookup s.d.caller = _ at stored
        simp only [ite_eq_left on, stored, Option.isSome_map, inner, decide_eq_true_eq]
    rw [← p]
    simp only [params, args, o.digests, o.supply, o.record, o.next]
  rw [same]
  exact unique checked sat rec nested

end OpenZeppelinPort.ConfidentialTokenBurnFrom.Recover
