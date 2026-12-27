import proofs.ConfidentialTokenBurnFromRead
import proofs.ConfidentialTokenBurnFromEscrowRead

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.EscrowRead

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactGroups (concreteGroups)
open ConfidentialTokenMintImpactPlan (Term)
open NativeEscrow (Entries start KeyAgreement)

variable {hash : Hash} {w : Assignment} {streams : InputStreams}
  {observed : List (List Scalar)} {owner spender : List Nat}

theorem required (sat : CircuitSatisfies hash fragment streams w observed) :
    w ownerFlag = one ∧ w spenderFlag = one ∧
    streams.publicValues = [one, one] ++ oldFields w ∧ streams.privateValues = [] := by
  have a := test_eq_assert_sound (w ownerFlag) one (w "%v284")
    (sat.instructions (.testEq (.reference ownerFlag) (.immediate (scalar 1)) "%v284")
      (by simp [fragment] <;> constructor <;> rfl))
    (sat.instructions (.assert (.reference "%v284")) (by simp [fragment]))
  have b := test_eq_assert_sound (w spenderFlag) one (w "%v285")
    (sat.instructions (.testEq (.reference spenderFlag) (.immediate (scalar 1)) "%v285")
      (by simp [fragment] <;> constructor <;> rfl))
    (sat.instructions (.assert (.reference "%v285")) (by simp [fragment]))
  refine ⟨a, b, ?_, ?_⟩
  · rw [← sat.publicInputs]
    change [w ownerFlag, w spenderFlag] ++ oldFields w = _
    rw [a, b]
  · rw [← sat.privateInputs]
    rfl

theorem groups (sat : CircuitSatisfies hash fragment streams w observed)
    (ownerWire : KeyAgreement w "fromAddress" owner)
    (spenderWire : KeyAgreement w "spenderId" spender) :
    (ops owner spender (oldFields w)).flatMap concreteGroups = observed := by
  obtain ⟨ownerAt, spenderAt, _⟩ := required sat
  have ownerSelect := sat.instructions (.select (.reference ownerFlag) (.immediate (scalar 1))
    (.immediate (scalar 0)) "%v297") (by simp [fragment] <;> constructor <;> rfl)
  have spenderSelect := sat.instructions (.select (.reference spenderFlag) (.immediate (scalar 1))
    (.immediate (scalar 0)) "%v298") (by simp [fragment] <;> constructor <;> rfl)
  have o : w "%v297" = one := by
    have h : w "%v297" = (if w ownerFlag = one then one else zero) := ownerSelect.2
    simpa [ownerAt] using h
  have s : w "%v298" = one := by
    have h : w "%v298" = (if w spenderFlag = one then one else zero) := spenderSelect.2
    simpa [spenderAt] using h
  obtain ⟨oh, ol⟩ := ownerWire
  obtain ⟨sh, sl⟩ := spenderWire
  change w "%input__noctium_bytes32_fromAddress_high" = _ at oh
  change w "%input__noctium_bytes32_fromAddress_low31" = _ at ol
  change w "%input__noctium_bytes32_spenderId_high" = _ at sh
  change w "%input__noctium_bytes32_spenderId_low31" = _ at sl
  rw [← sat.groups]
  simp only [ops, probe, loadRecord, List.cons_append, List.nil_append, List.flatMap_cons,
    List.flatMap_nil, concreteGroups, ConfidentialTokenMintImpactGroups.indexFields,
    ConfidentialTokenMintImpactGroups.push, ConfidentialTokenMintImpactGroups.bytesFields,
    ← oh, ← ol, ← sh, ← sl]
  simp only [fragment, Program.groups, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, List.cons_append, List.nil_append, Operand.read,
    List.map_cons, List.map_nil, o, s]
  rfl

open ConfidentialTokenMintSupply

/-- Local encoding agreement at the two keys. This requires canonical field
representatives, so reducing an out-of-range source integer cannot hide a
different record. No agreement with circuit wires is part of this premise. -/
def EncodesPath (state : LedgerState) (accounts : Entries) (owner spender : List Nat) : Prop :=
  ∀ coords, StoredRecord state owner spender coords →
    (∀ n ∈ coords, n < Field.modulus) ∧
    ∃ entries, accounts.lookup owner = some (.map entries) ∧
      entries.lookup spender = some (.cell (.record .escrow (coords.map scalar)))

private theorem canonical_coords (coords : List Nat)
    (bound : ∀ n ∈ coords, n < Field.modulus) :
    (coords.map scalar).map Fin.val = coords := by
  induction coords with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, scalar_no_wrap _ (bound x (by simp)),
      ih (fun n hn => bound n (by simp [hn]))]

/-- A successful source call supplies the actual eleven leaves. With a
matching slot encoding, the read accepts exactly their ordered public
representatives and preserves the entering vector. -/
theorem source_read {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
    {xs : Ledger} {accounts : Entries}
    (ownerInput : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderInput : env.lookup "spenderId" = some (.bytes 32 spender))
    (source : burnFromEntry.run ctx env state = .ok (outputs, next))
    (root : xs[7]? = some (.map accounts))
    (encoded : EncodesPath state accounts owner spender)
    (sat : CircuitSatisfies hash fragment streams w observed)
    (reads : List Cell) :
    ∃ coords, StoredRecord state owner spender coords ∧
      ∀ final, (ops owner spender (oldFields w)).foldlM applyOp (start xs reads) = some final ↔
        streams.publicValues.map Fin.val = [1, 1] ++ coords ∧
        final = start xs (trace reads (oldFields w)) := by
  obtain ⟨coords, stored⟩ := burnFrom_stored_record ownerInput spenderInput source
  obtain ⟨bound, entries, outer, inner⟩ := encoded coords stored
  refine ⟨coords, stored, fun final => ?_⟩
  rw [run_iff root, (required sat).2.2.1]
  have eq : coords.map scalar = oldFields w ↔ (oldFields w).map Fin.val = coords := by
    constructor
    · intro same
      rw [← same, canonical_coords coords bound]
    · intro same
      conv => lhs; rw [← same]
      rw [List.map_map]
      have ident : scalar ∘ (Fin.val : Scalar → Nat) = id := by
        funext n
        exact Fin.ext (Nat.mod_eq_of_lt n.isLt)
      rw [ident, List.map_id]
  simp [outer, inner, eq, one]

theorem prepend_iff {xs : Ledger} {accounts : Entries}
    (root : xs[7]? = some (.map accounts))
    (owner spender : List Nat) (values : List Scalar) (reads : List Cell)
    (tail : List Concrete) (final : Machine) :
    (ops owner spender values ++ tail).foldlM applyOp (start xs reads) = some final ↔
      (∃ entries, accounts.lookup owner = some (.map entries) ∧
        entries.lookup spender = some (.cell (.record .escrow values))) ∧
      tail.foldlM applyOp (start xs (trace reads values)) = some final := by
  rw [List.foldlM_append, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨middle, accepted, rest⟩
    obtain ⟨path, rfl⟩ := (run_iff root owner spender values reads middle).mp accepted
    exact ⟨path, rest⟩
  · rintro ⟨path, rest⟩
    exact ⟨_, (run_iff root owner spender values reads _).mpr ⟨path, rfl⟩, rest⟩

/-- The last 48 scheduled operations accept only the exact source record
and the next counter. All projected relations use the same assignment. -/
theorem checked_suffix {ctx : EvalContext} {env : EvalEnv}
    {xs : Ledger} {owners accounts : Entries}
    {owner spender : List Nat} {prior : Option Nat} {previous : Option Entries}
    {epochInputs supplyInputs : InputStreams} {epochGroups supplyGroups : List (List Scalar)}
    (sat : CircuitSatisfies hash fragment streams w observed)
    {ownerInputs : InputStreams} {ownerGroups : List (List Scalar)}
    (ownerSat : CircuitSatisfies hash EpochOwner.fragment ownerInputs w ownerGroups)
    {initInputs : InputStreams} {initGroups : List (List Scalar)}
    (initSat : CircuitSatisfies hash EpochInit.fragment initInputs w initGroups)
    (epoch : CircuitSatisfies hash SpendEpoch.fragment epochInputs w epochGroups)
    (supply : CircuitSatisfies hash NativeSupply.fragment supplyInputs w supplyGroups)
    (ownerInput : w EpochOwner.flag = bit previous.isSome)
    (input : w EpochInit.flag = bit prior.isSome)
    (ownerWire : KeyAgreement w "fromAddress" owner)
    (spenderWire : KeyAgreement w "spenderId" spender)
    (modulus : ctx.modulus = Field.modulus)
    (fromKey : evaluate ctx env (.ref "fromAddress") = some (.bytes 32 owner))
    (spenderKey : evaluate ctx env (.ref "spenderId") = some (.bytes 32 spender))
    (accountAt : evaluate ctx env (.ref "ownerEscrowPresent") = some (.bool Bool.true))
    (allowanceAt : evaluate ctx env (.ref "escrowPresent") = some (.bool Bool.true))
    (oldAt : fields ctx env .escrow (names.map Term.ref) = some (oldFields w))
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
    (encoded : EncodesPath state accounts owner spender)
    (slot : xs[6]? = some (.cell (.scalar (NativeState.sized 16 (w NativeSupply.current)))))
    (reads : List Cell) :
    ∃ coords allowances readOps ownerOps setup steps writes ys parents entries,
      StoredRecord state owner spender coords ∧
      accounts.lookup owner = some (.map allowances) ∧
      allowances.lookup spender = some (.cell (.record .escrow (coords.map scalar))) ∧
      evaluateOperations ctx env schedule = some readOps ∧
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
      ∀ final, (readOps ++ (ownerOps ++ (setup ++ suffix))).foldlM applyOp
        (start xs reads) = some final ↔
        coords.map scalar = oldFields w ∧ next = (w SpendEpoch.requested).val ∧
        final = start (((SpendEpoch.advance ys parents entries owner spender next).set 7
            (NativeEscrow.updated accounts allowances owner spender (NativeEscrow.resultFields w))).set 6
            (.cell (uint128Cell ((w NativeSupply.current).val - (w NativeSupply.debit).val))))
            ((((trace reads (oldFields w) ++ [bitCell previous.isSome]) ++ [bitCell prior.isSome]) ++ [.u64 next]) ++
              [.scalar (NativeState.sized 16 (w NativeSupply.current))]) := by
  obtain ⟨coords, storedRecord⟩ := burnFrom_stored_record ownerInputAt spenderInputAt source
  obtain ⟨_, allowances, account, inner⟩ := encoded coords storedRecord
  obtain ⟨ownerOps, setup, steps, writes, ys, parents, entries, ownerEval, initEval,
      epochEval, writeEval, frame, parentAt, childAt, valueAt, ownerTranscript,
      initTranscript, suffixTranscript, applied⟩ :=
    EpochOwner.checked_suffix ownerSat initSat epoch supply ownerInput input ownerWire spenderWire
      modulus fromKey spenderKey ownerAt flagAt readAt recordValues root outer stored escrow
      account slot (trace reads (oldFields w))
  refine ⟨coords, allowances, _, ownerOps, setup, steps, writes, ys, parents, entries,
    storedRecord, account, inner, evaluate_read fromKey spenderKey accountAt allowanceAt oldAt,
    groups sat ownerWire spenderWire, ownerEval, initEval, epochEval, writeEval, frame,
    parentAt, childAt, valueAt, ownerTranscript, initTranscript, suffixTranscript, ?_⟩
  intro final
  rw [prepend_iff escrow, applied]
  split <;> rename_i h <;> simp [account, inner, h, eq_comm]

end OpenZeppelinPort.ConfidentialTokenBurnFrom.EscrowRead
