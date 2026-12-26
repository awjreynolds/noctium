import proofs.ConfidentialTokenBurnFromArguments

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.ImpactRun

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactPlan (Term)
open ConfidentialTokenMintImpactGroups (concreteGroups)
open NativeEscrow (start Entries KeyAgreement)
open ConfidentialTokenMintSupply

/-- The last six operations use the scalar plan evaluator. The remaining
operations use the typed record and path evaluator. -/
theorem supply_eval {ctx : EvalContext} {env : EvalEnv} {hash : Hash} {w : Assignment}
    {streams : InputStreams} {groups : List (List Scalar)} {raw : Lean.Json}
    (sat : CircuitSatisfies hash NativeSupply.fragment streams w groups)
    (matched : ImpactScheduleComparison.«matches» 5 raw NativeSupply.referencePlan = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (old : env.lookup "currentSupply" = some (.uint uint128Max (w NativeSupply.current).val))
    (amount : env.lookup "value" = some (.uint uint128Max (w NativeSupply.debit).val)) :
    ImpactPlanAgreement.evaluatePlan 3 ctx env raw =
      some (NativeSupply.operations (w NativeSupply.current) (w NativeSupply.result)) := by
  obtain ⟨enough, bound, result⟩ := NativeSupply.exact_debit sat
  have canon : scalar (w NativeSupply.current).val = w NativeSupply.current :=
    Fin.ext (Nat.mod_eq_of_lt (w NativeSupply.current).isLt)
  rw [NativeSupply.evaluate_suffix raw matched modulus bound enough old amount, canon, result]

/-- Compose all 93 scheduled operations. The projections share a witness
and ordered streams. This assumes a successful source call, local ledger
encodings and agreement of the Impact operands with the selected wires. -/
theorem checked {ctx : EvalContext} {env : EvalEnv} {hash : Hash} {w : Assignment}
    {full : InputStreams} {xs : Ledger} {keys owners accounts : Entries}
    {owner spender : List Nat} {prior : Option Nat} {previous : Option Entries}
    {argGroups regGroups observed ownerGroups initGroups epochGroups supplyGroups :
      List (List Scalar)}
    (bound : Streams.Bound full w)
    (argCheck : Streams.Checks hash Arguments.fragment w argGroups)
    (regCheck : Streams.Checks hash Registration.fragment w regGroups)
    (readCheck : Streams.Checks hash EscrowRead.fragment w observed)
    (ownerCheck : Streams.Checks hash EpochOwner.fragment w ownerGroups)
    (initCheck : Streams.Checks hash EpochInit.fragment w initGroups)
    (epochCheck : Streams.Checks hash SpendEpoch.fragment w epochGroups)
    (supplyCheck : Streams.Checks hash NativeSupply.fragment w supplyGroups)
    (ownerInput : w EpochOwner.flag = bit previous.isSome)
    (input : w EpochInit.flag = bit prior.isSome)
    (ownerWire : KeyAgreement w "fromAddress" owner)
    (spenderWire : KeyAgreement w "spenderId" spender)
    (modulus : ctx.modulus = Field.modulus)
    (fromKey : evaluate ctx env (.ref "fromAddress") = some (.bytes 32 owner))
    (spenderKey : evaluate ctx env (.ref "spenderId") = some (.bytes 32 spender))
    (accountAt : evaluate ctx env (.ref "ownerEscrowPresent") = some (.bool Bool.true))
    (allowanceAt : evaluate ctx env (.ref "escrowPresent") = some (.bool Bool.true))
    (oldAt : fields ctx env .escrow (EscrowRead.names.map Term.ref) = some (EscrowRead.oldFields w))
    (ownerAt : evaluate ctx env (.ref "spendEpochOwnerPresent") = some (.bool previous.isSome))
    (flagAt : evaluate ctx env (.ref "spendEpochPresent") = some (.bool prior.isSome))
    (readAt : evaluate ctx env (.ref "actualSpendEpoch") =
      some (.uint (2 ^ 64 - 1) (w SpendEpoch.actual).val))
    (recordValues : fields ctx env .escrow NativeEscrow.outputs = some (NativeEscrow.resultFields w))
    (root : xs[8]? = some (.map owners))
    (outer : owners.lookup owner = previous.map Node.map)
    (stored : (previous.getD []).lookup spender = prior.map EpochInit.epochCell)
    (escrow : xs[7]? = some (.map accounts))
    {sourceEnv outputs : EvalEnv} {state nextState : LedgerState}
    (ownerInputAt : sourceEnv.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderInputAt : sourceEnv.lookup "spenderId" = some (.bytes 32 spender))
    (source : burnFromEntry.run ctx sourceEnv state = .ok (outputs, nextState))
    (encoded : EscrowRead.EncodesPath state accounts owner spender)
    (slot : xs[6]? = some (.cell (.scalar (NativeState.sized 16 (w NativeSupply.current)))))
    {ownerKey : Nat × Nat}
    (pk : sourceEnv.lookup "ownerPk" = some (.jubjubPoint ownerKey.1 ownerKey.2))
    (registered : Registration.Encoded state xs keys)
    (argsAt : Arguments.Agrees ctx env w)
    (flag : evaluate ctx env (.cast .native (.ref "isInitialized")) = some (.native 1))
    (o : evaluate ctx env (.ref "ownerRegistered") = some (.bool Bool.true))
    (s : evaluate ctx env (.ref "spenderRegistered") = some (.bool Bool.true))
    (storedS : fields ctx env .jubjubKey (Registration.coords "storedSpenderKey") =
      some [w Registration.sx, w Registration.sy])
    (storedO : fields ctx env .jubjubKey (Registration.coords "storedOwnerKey") =
      some [w Registration.ox, w Registration.oy])
    {raw : Lean.Json}
    (matched : ImpactScheduleComparison.«matches» 5 raw NativeSupply.referencePlan = Bool.true)
    (old : env.lookup "currentSupply" = some (.uint uint128Max (w NativeSupply.current).val))
    (amount : env.lookup "value" = some (.uint uint128Max (w NativeSupply.debit).val))
    (reads : List Cell) :
    ImpactPlanAgreement.evaluatePlan 3 ctx env raw =
      some (NativeSupply.operations (w NativeSupply.current) (w NativeSupply.result)) ∧
    ∃ args registration, ∃ sk : Nat × Nat, ∃ coords allowances readOps ownerOps setup steps writes ys parents entries,
      evaluateOperations ctx env Arguments.schedule = some args ∧
      evaluateOperations ctx env Registration.schedule = some registration ∧
      args.flatMap concreteGroups = argGroups ∧ registration.flatMap concreteGroups = regGroups ∧
      outputs.lookup "result.spenderKeyX" = some (.native sk.1) ∧
      outputs.lookup "result.spenderKeyY" = some (.native sk.2) ∧
      StoredRecord state owner spender coords ∧
      accounts.lookup owner = some (.map allowances) ∧
      allowances.lookup spender = some (.cell (.record .escrow (coords.map scalar))) ∧
      evaluateOperations ctx env EscrowRead.schedule = some readOps ∧
      readOps.flatMap concreteGroups = observed ∧
      evaluateOperations ctx env EpochOwner.schedule = some ownerOps ∧
      evaluateOperations ctx env EpochInit.schedule = some setup ∧
      evaluateOperations ctx env SpendEpoch.schedule = some steps ∧
      evaluateOperations ctx env NativeEscrow.schedule = some writes ∧
      PairFrame.Holds xs ys owner spender ∧
      ys[8]? = some (.map parents) ∧ parents.lookup owner = some (.map entries) ∧
      entries.lookup spender = some (EpochInit.epochCell (prior.getD 0)) ∧
      let next := prior.getD 0 + 1
      let suffix := steps ++ (writes ++ (NativeSupply.operations (w NativeSupply.current)
        (w NativeSupply.result)).map Concrete.scalar)
      ownerGroups = EpochOwner.initializationGroups owner previous.isSome ∧
      initGroups = EpochInit.initializationGroups owner spender prior.isSome ∧
      suffix.flatMap concreteGroups =
        epochGroups ++ (NativeEscrow.projection.groups w ++ supplyGroups) ∧
      ∀ final, (args ++ (registration ++ (readOps ++ (ownerOps ++ (setup ++ suffix))))).foldlM applyOp
        (start xs reads) = some final ↔
        ((w "%v264").val, (w "%v265").val) = sk ∧
        ((w "%v1").val, (w "%v2").val) = ownerKey ∧
        coords.map scalar = EscrowRead.oldFields w ∧ next = (w SpendEpoch.requested).val ∧
        final = start (((SpendEpoch.advance ys parents entries owner spender next).set 7
            (NativeEscrow.updated accounts allowances owner spender (NativeEscrow.resultFields w))).set 6
            (.cell (uint128Cell ((w NativeSupply.current).val - (w NativeSupply.debit).val))))
            ((((EscrowRead.trace (Registration.trace (Arguments.trace reads owner spender w) (Registration.spenderValues w) (Registration.ownerValues w)) (EscrowRead.oldFields w) ++ [bitCell previous.isSome]) ++ [bitCell prior.isSome]) ++ [.u64 next]) ++
              [.scalar (NativeState.sized 16 (w NativeSupply.current))]) := by
  obtain ⟨sat, ownerSat, initSat, epoch, supply⟩ :=
    Streams.bind_all bound readCheck ownerCheck initCheck epochCheck supplyCheck
  have argEval := Arguments.evaluate_args fromKey spenderKey argsAt
  obtain ⟨registration, sk, regEval, regTranscript, _, x, y, regRun⟩ :=
    Registration.checked ownerInputAt spenderInputAt pk source registered bound regCheck
      ownerWire spenderWire fromKey spenderKey flag o s storedS storedO
      (Arguments.trace reads owner spender w)
  obtain ⟨coords, allowances, readOps, ownerOps, setup, steps, writes, ys, parents, entries,
      recordAt, account, inner, readEval, readTranscript, ownerEval, initEval,
      epochEval, writeEval, frame, parentAt, childAt, valueAt, ownerTranscript,
      initTranscript, suffixTranscript, applied⟩ :=
    EscrowRead.checked_suffix sat ownerSat initSat epoch supply ownerInput input
      ownerWire spenderWire modulus fromKey spenderKey accountAt allowanceAt oldAt ownerAt flagAt
      readAt recordValues root outer stored escrow ownerInputAt spenderInputAt source encoded slot
      (Registration.trace (Arguments.trace reads owner spender w)
        (Registration.spenderValues w) (Registration.ownerValues w))
  refine ⟨supply_eval supply matched modulus old amount, _, registration, sk, coords,
    allowances, readOps, ownerOps, setup, steps, writes, ys, parents, entries,
    argEval, regEval, Arguments.groups argCheck ownerWire spenderWire, regTranscript,
    x, y, recordAt, account, inner, readEval, readTranscript, ownerEval, initEval,
    epochEval, writeEval, frame, parentAt, childAt, valueAt, ownerTranscript,
    initTranscript, suffixTranscript, ?_⟩
  intro final
  rw [List.foldlM_append, Arguments.run, Option.bind_eq_bind, Option.bind_some,
    regRun, applied]

end OpenZeppelinPort.ConfidentialTokenBurnFrom.ImpactRun
