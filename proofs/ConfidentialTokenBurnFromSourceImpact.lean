import proofs.ConfidentialTokenBurnFromImpactOperands

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceImpact

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactPlan (Term RecordKind)
open ConfidentialTokenMintImpactGroups (concreteGroups)
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenMintSupply (uint128Max)
open CompleteWitness (params readState prepare build streams)
open SourceEncoding (Roots encodeState)
open NativeEscrow (KeyAgreement)
open Randomizers (Params)
open ImpactOperands (environment matchesResults)
open NativeEscrow (start Entries)

variable {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
  {r : Roots} {i : PrivateInputs.Inputs} {owner : List Nat} {req : EpochWitness.Epoch}
  {s : CompleteWitness.State} {out : CompleteWitness.Result} {bytes : ArtifactBytes.Bytes}

def writtenLedger (r : Roots) (s : CompleteWitness.State) (owner : List Nat) (w : Assignment)
    (ys : Ledger) (parents children allowances : Entries) :=
  ((SpendEpoch.advance ys parents children owner s.d.caller s.epochData.next.val).set 7
    (NativeEscrow.updated r.accounts allowances owner s.d.caller (NativeEscrow.resultFields w))).set 6
    (.cell (uint128Cell ((w NativeSupply.current).val - (w NativeSupply.debit).val)))

def trace (s : CompleteWitness.State) (owner : List Nat) (w : Assignment) (prior : List Cell) :=
  (((EscrowRead.trace (Registration.trace (Arguments.trace prior owner s.d.caller w)
    (Registration.spenderValues w) (Registration.ownerValues w)) (EscrowRead.oldFields w) ++
      [bitCell s.epochData.previous.isSome]) ++ [bitCell s.epochData.prior.isSome]) ++
        [.u64 s.epochData.next.val]) ++ [.scalar (NativeState.sized 16 (w NativeSupply.current))]

def Executes (ctx : EvalContext) (e : EvalEnv) (raw : Lean.Json) (r : Roots)
    (s : CompleteWitness.State) (owner : List Nat) (w : Assignment) (prior : List Cell) (final : Ledger) : Prop :=
  ImpactPlanAgreement.evaluatePlan 3 ctx e raw =
    some (NativeSupply.operations (w NativeSupply.current) (w NativeSupply.result)) ∧
  ∃ args registration readOps ownerOps setup steps writes ys parents children allowances,
    evaluateOperations ctx e Arguments.schedule = some args ∧
    evaluateOperations ctx e Registration.schedule = some registration ∧
    evaluateOperations ctx e EscrowRead.schedule = some readOps ∧
    evaluateOperations ctx e EpochOwner.schedule = some ownerOps ∧
    evaluateOperations ctx e EpochInit.schedule = some setup ∧
    evaluateOperations ctx e SpendEpoch.schedule = some steps ∧
    evaluateOperations ctx e NativeEscrow.schedule = some writes ∧
    r.accounts.lookup owner = some (.map allowances) ∧
    PairFrame.Holds r.ledger ys owner s.d.caller ∧
    ys[8]? = some (.map parents) ∧ parents.lookup owner = some (.map children) ∧
    children.lookup s.d.caller = some (EpochInit.epochCell (s.epochData.prior.getD 0)) ∧
    let suffix := steps ++ (writes ++ (NativeSupply.operations (w NativeSupply.current)
      (w NativeSupply.result)).map Concrete.scalar)
    args.flatMap concreteGroups = Arguments.fragment.groups w ∧
    registration.flatMap concreteGroups = Registration.fragment.groups w ∧
    readOps.flatMap concreteGroups = EscrowRead.fragment.groups w ∧
    EpochOwner.fragment.groups w = EpochOwner.initializationGroups owner s.epochData.previous.isSome ∧
    EpochInit.fragment.groups w =
      EpochInit.initializationGroups owner s.d.caller s.epochData.prior.isSome ∧
    suffix.flatMap concreteGroups = SpendEpoch.fragment.groups w ++
      (NativeEscrow.projection.groups w ++ NativeSupply.fragment.groups w) ∧
    final = writtenLedger r s owner w ys parents children allowances ∧
    (args ++ (registration ++ (readOps ++ (ownerOps ++ (setup ++ suffix))))).foldlM applyOp
      (start r.ledger prior) = some (start final
        (trace s owner w prior))

private theorem copied {a : Params} {w : Witness} (b : Randomizers.Assigned a w) :
    ((w.native "%v264").val,(w.native "%v265").val) =
      ((w.native Registration.sx).val,(w.native Registration.sy).val) ∧
    ((w.native "%v1").val,(w.native "%v2").val) = RecordInputs.point a.record.ownerKey := by
  have bound := b.record.native
  simp only [RecordInputs.fields,List.forall_mem_cons] at bound
  simp only [Registration.sx,Registration.sy,bound,RecordInputs.point,and_self]

set_option maxHeartbeats 1800000 in
theorem execute {raw : Lean.Json} (checked : CurveCircuit.check bytes = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (encoded : encodeState state = some r) (loaded : readState ctx r.ledger i owner = some s)
    (ok : prepare ctx (params i owner req s) = some out)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (run : burnFromEntry.run ctx env state = .ok (outputs,next))
    (results : matchesResults outputs (params i owner req s) out = Bool.true)
    (matched : ImpactScheduleComparison.«matches» 5 raw NativeSupply.referencePlan = Bool.true)
    (base : Witness) (hash : Hash) (prior : List Cell) :
    let a := params i owner req s
    ∃ final, Executes ctx (environment a s outputs) raw r s owner (build a out base).native prior final := by
  intro a
  let w := build a out base
  have src := CompleteWitness.read_sound loaded
  have roots := SourceEncoding.sound encoded
  have ready : Randomizers.Ready ctx a := ⟨src.identity,src.valid,src.points⟩
  have b := SourceArguments.assigned checked a out base
  have op := ImpactOperands.construct checked modulus results base
  have sat := (EpochSuccess.source_complete checked modulus encoded loaded ok call run base hash).1
  have layout := (NativeProgram.check_sound (CompleteWitness.program_check checked)).2.2.2.1.1.1
  have p := FullCircuit.derive layout sat
  obtain ⟨ow,sp⟩ := SourceArguments.addresses ready b
  obtain ⟨fromKey,spenderKey,argsAt,_⟩ := SourceArguments.agreement modulus ready b
    (ImpactOperands.call_check a s outputs)
  have counterFacts := LedgerCounter.resolve_iff.mp src.epochData
  obtain ⟨parentFlag,childFlag⟩ := CounterSetup.flags counterFacts.stored b.setup
  have supplyEq := Option.some.inj (roots.nativeSupply.symm.trans src.supply)
  have slot : r.ledger[6]? =
      some (.cell (.scalar (NativeState.sized 16 (w.native NativeSupply.current)))) := by
    have wire : (w.native NativeSupply.current).val = s.supply.val := b.debit.supplyAt
    have same : w.native NativeSupply.current = scalar r.supply.val :=
      Fin.ext (by rw [wire,scalar_no_wrap _ (Nat.lt_trans r.supply.isLt (by decide)),supplyEq])
    rw [same]; rfl
  have inputs := SourceArguments.check_iff.mp call
  simp only [SourceArguments.bindings,List.forall_mem_cons] at inputs
  obtain ⟨fromAt,spenderAt,pk,_⟩ := inputs
  have full := ImpactRun.checked (ownerKey := RecordInputs.point s.record.data.ownerKey)
    p.bound p.arguments p.registration p.escrowRead p.owner p.epochInit p.epoch p.supply
    parentFlag childFlag ow sp modulus fromKey spenderKey op.account op.allowance op.old
    op.parent op.child op.actual op.written counterFacts.root counterFacts.outer counterFacts.stored
    (show r.ledger[7]? = some (.map r.accounts) from rfl) fromAt spenderAt run
    (roots.escrow owner s.d.caller) slot pk roots.registration argsAt op.initialized
    op.ownerRegistered op.spenderRegistered op.spenderKey op.ownerKey matched op.supply op.amount prior
  obtain ⟨supply,args,reg,sk,coords,allowances,reads,ownerOps,setup,steps,writes,ys,parents,children,
    evalA,evalR,groupsA,groupsR,x,y,_,account,inner,evalReads,groupsReads,evalOwner,evalSetup,
    evalSteps,evalWrites,frame,parentAt,childAt,valueAt,groupsOwner,groupsInit,groupsSuffix,applied⟩ := full
  refine ⟨_,supply,args,reg,reads,ownerOps,setup,steps,writes,ys,parents,children,allowances,
    evalA,evalR,evalReads,evalOwner,evalSetup,evalSteps,evalWrites,account,frame,parentAt,childAt,
    valueAt,groupsA,groupsR,groupsReads,groupsOwner,groupsInit,groupsSuffix,rfl,?_⟩
  apply (applied _).mpr
  obtain ⟨_,xAt,yAt⟩ := SourceRun.input_record checked encoded loaded call run out base
  have sx := Value.native.inj (Option.some.inj (xAt.symm.trans x))
  have sy := Value.native.inj (Option.some.inj (yAt.symm.trans y))
  have readsAt := LedgerRecord.wires src.record b.record
  obtain ⟨_,_,_,_,accountsAt,ownerAt,stored⟩ := readsAt
  have sameAccounts : r.accounts = s.record.accounts := Node.map.inj (Option.some.inj accountsAt)
  rw [← sameAccounts] at ownerAt
  have sameChildren := Node.map.inj (Option.some.inj (account.symm.trans ownerAt))
  rw [sameChildren] at inner
  have fieldsEq := (Cell.record.inj (Node.cell.inj (Option.some.inj (inner.symm.trans stored)))).2
  have requested := (EpochSuccess.source_counter encoded loaded call run).1
  have atReq : w.native SpendEpoch.requested = scalar req.val := b.epoch.requestAt
  refine ⟨(copied b).1.trans (Prod.ext sx sy), (copied b).2, fieldsEq, ?_, ?_⟩
  · change _ = (w.native SpendEpoch.requested).val
    rw [atReq,scalar_no_wrap _ (Nat.lt_trans req.isLt (by decide)),requested]
  · unfold writtenLedger trace
    rw [counterFacts.next]
    rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceImpact
