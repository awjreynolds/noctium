import proofs.ConfidentialTokenBurnFromEpochOwner

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.EpochOwner

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactGroups (concreteGroups)
open NativeEscrow (KeyAgreement)

def flag := "%input_spendEpochOwnerPresent"
def active := "%v301"
private def imm (n : Nat) : Operand := .immediate (scalar n)
private def refOp (name : String) : Operand := .reference name
private def keyWords (high low : String) : List Operand :=
  [imm 1, imm 32, refOp high, refOp low]

def fragment : Program :=
  let ownerH := "%input__noctium_bytes32_fromAddress_high"
  let ownerL := "%input__noctium_bytes32_fromAddress_low31"
  let path := [imm 1, imm (Field.modulus - 2), imm 8]
  ⟨[.input .public flag, .boolean (refOp flag),
    .impact (imm 1) [imm 0x30],
    .impact (imm 1) (imm 0x50 :: path),
    .impact (imm 1) ([imm 0x10, imm 1] ++ keyWords ownerH ownerL),
    .impact (imm 1) [imm 0x18],
    .select (refOp flag) (imm 1) (imm 0) "%v299",
    .impact (imm 1) [imm 12, imm 1, imm 1, refOp "%v299"],
    .testEq (refOp flag) (imm 0) "%v300",
    .select (imm 1) (refOp "%v300") (imm 0) active,
    .impact (refOp active) (imm 0x70 :: path),
    .select (refOp active) (refOp ownerL) (imm 0) "%v302",
    .select (refOp active) (refOp ownerH) (imm 0) "%v303",
    .impact (refOp active) ([imm 0x10, imm 1] ++ keyWords "%v303" "%v302"),
    .impact (refOp active) [imm 0x10, imm 1, imm 1, imm (Field.modulus - 2), imm 2],
    .impact (refOp active) [imm 5],
    .impact (refOp active) [imm 0x92]], 0, Bool.false⟩

/-- Compare the exact encoded rows, including nonliteral guards. -/
def checkRows (body : Array Lean.Json) : Except String Unit := do
  unless body.size == 669 do throw "unexpected burnFrom size"
  let rows ← NativeRelationJson.arrayField (NativeRelationJson.encode fragment) "instructions"
  unless body.extract 513 515 ++ body.extract 619 634 == rows do
    throw "burnFrom epoch guard constraints differ"

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR"
    | throw (IO.userError "provide fresh token artifacts via the transfer replay")
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  let relation ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let body ← IO.ofExcept (NativeRelationJson.arrayField relation "instructions")
  IO.ofExcept (checkRows body)
  let reject := fun (i : Nat) (key value : String) => do
    if (checkRows (body.set! i (body[i]!.setObjVal! key (.str value)))).isOk then
      throw (IO.userError s!"accepted modified epoch guard at {i}")
  reject 625 "b" "0x01"
  reject 629 "a" "%input__noctium_bytes32_spenderId_high"
  reject 632 "guard" "0x01"
  reject 633 "guard" flag

variable {hash : Hash} {w : Assignment} {streams : InputStreams}
  {observed : List (List Scalar)} {present : _root_.Bool}

/-- Existing owner maps skip all five creation operations together. -/
theorem activity (sat : CircuitSatisfies hash fragment streams w observed)
    (input : w flag = bit present) :
    w "%v299" = bit present ∧ w active = bit (!present) ∧
    streams.publicValues = [bit present] := by
  have copy := sat.instructions (.select (refOp flag) (imm 1) (imm 0) "%v299")
    (by simp [fragment])
  have test := sat.instructions (.testEq (refOp flag) (imm 0) "%v300") (by simp [fragment])
  have enabled := sat.instructions (.select (imm 1) (refOp "%v300") (imm 0) active)
    (by simp [fragment])
  have copyVal : w "%v299" = (if w flag = one then one else zero) := copy.2
  change w "%v300" = bit (decide (w flag = zero)) at test
  have activation : w active = w "%v300" := enabled.2
  rw [← sat.publicInputs]
  change _ ∧ _ ∧ [w flag] = _
  rw [input] at copyVal test ⊢
  rw [copyVal, activation, test]
  cases present <;> decide

def initializationGroups (owner : List Nat) (present : _root_.Bool) :=
  (probe owner present).flatMap concreteGroups ++
    if present then [4, 6, 5, 1, 1].map (List.replicate · zero)
    else (create owner).flatMap concreteGroups

theorem groups {owner : List Nat}
    (sat : CircuitSatisfies hash fragment streams w observed)
    (input : w flag = bit present)
    (ownerWire : KeyAgreement w "fromAddress" owner) :
    observed = initializationGroups owner present := by
  obtain ⟨copyVal, enabled, _⟩ := activity sat input
  obtain ⟨oh, ol⟩ := ownerWire
  change w "%input__noctium_bytes32_fromAddress_high" = _ at oh
  change w "%input__noctium_bytes32_fromAddress_low31" = _ at ol
  have selected (name dst : String)
      (h : Instruction.select (refOp active) (refOp name) (imm 0) dst ∈ fragment.instructions) :
      w dst = if w active = one then w name else zero := (sat.instructions _ h).2
  have a := selected "%input__noctium_bytes32_fromAddress_low31" "%v302" (by simp [fragment])
  have b := selected "%input__noctium_bytes32_fromAddress_high" "%v303" (by simp [fragment])
  rw [← sat.groups]
  simp only [fragment, Program.groups, List.filterMap_cons, List.filterMap_nil,
    List.cons_append, List.nil_append, keyWords, refOp, imm, Operand.read, List.map_cons,
    List.map_nil, show scalar 1 = one from rfl, ↓reduceIte, copyVal, a, b, enabled,
    oh, ol]
  cases present <;> rfl

/-- Skips count public fields for each inactive operation, including New. -/
theorem skips (sat : CircuitSatisfies hash fragment streams w observed)
    (input : w flag = bit present) :
    fragment.skips w = List.replicate 5 none ++
      (if present then [4, 6, 5, 1, 1].map some else List.replicate 5 none) := by
  have enabled := (activity sat input).2.1
  simp only [fragment, Program.skips, List.filterMap_cons, List.filterMap_nil,
    refOp, imm, Operand.read, show scalar 1 = one from rfl, ↓reduceIte, enabled]
  cases present <;> rfl

open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open NativeEscrow (Entries start resultFields)

/-- The owner counter map and the spender counter may both be missing.
The two optional creations precede the sixteen-operation update. -/
theorem checked_suffix {ctx : EvalContext} {env : EvalEnv}
    {xs : Ledger} {owners accounts allowances : Entries}
    {owner spender : List Nat} {prior : Option Nat} {previous : Option Entries}
    {epochInputs supplyInputs : InputStreams} {epochGroups supplyGroups : List (List Scalar)}
    (sat : CircuitSatisfies hash fragment streams w observed)
    {initInputs : InputStreams} {initGroups : List (List Scalar)}
    (initSat : CircuitSatisfies hash EpochInit.fragment initInputs w initGroups)
    (epoch : CircuitSatisfies hash SpendEpoch.fragment epochInputs w epochGroups)
    (supply : CircuitSatisfies hash NativeSupply.fragment supplyInputs w supplyGroups)
    (ownerInput : w flag = bit previous.isSome)
    (input : w EpochInit.flag = bit prior.isSome)
    (ownerWire : KeyAgreement w "fromAddress" owner)
    (spenderWire : KeyAgreement w "spenderId" spender)
    (modulus : ctx.modulus = Field.modulus)
    (fromKey : evaluate ctx env (.ref "fromAddress") = some (.bytes 32 owner))
    (spenderKey : evaluate ctx env (.ref "spenderId") = some (.bytes 32 spender))
    (ownerAt : evaluate ctx env (.ref "spendEpochOwnerPresent") = some (.bool previous.isSome))
    (flagAt : evaluate ctx env (.ref "spendEpochPresent") = some (.bool prior.isSome))
    (readAt : evaluate ctx env (.ref "actualSpendEpoch") =
      some (.uint (2 ^ 64 - 1) (w SpendEpoch.actual).val))
    (recordValues : fields ctx env .escrow NativeEscrow.outputs = some (resultFields w))
    (root : xs[8]? = some (.map owners))
    (outer : owners.lookup owner = previous.map Node.map)
    (stored : (previous.getD []).lookup spender = prior.map EpochInit.epochCell)
    (escrow : xs[7]? = some (.map accounts))
    (account : accounts.lookup owner = some (.map allowances))
    (slot : xs[6]? = some (.cell (.scalar (NativeState.field (w NativeSupply.current)))))
    (reads : List Cell) :
    ∃ ownerOps setup steps writes ys parents entries,
      evaluateOperations ctx env schedule = some ownerOps ∧
      evaluateOperations ctx env EpochInit.schedule = some setup ∧
      evaluateOperations ctx env SpendEpoch.schedule = some steps ∧
      evaluateOperations ctx env NativeEscrow.schedule = some writes ∧
      (∀ i, i ≠ 8 → ys[i]? = xs[i]?) ∧
      ys[8]? = some (.map parents) ∧ parents.lookup owner = some (.map entries) ∧
      entries.lookup spender = some (EpochInit.epochCell (prior.getD 0)) ∧
      let next := prior.getD 0 + 1
      let suffix := steps ++ (writes ++ (NativeSupply.operations (w NativeSupply.current)
        (w NativeSupply.result)).map Concrete.scalar)
      observed = initializationGroups owner previous.isSome ∧
      initGroups = EpochInit.initializationGroups owner spender prior.isSome ∧
      suffix.flatMap concreteGroups =
        epochGroups ++ (NativeEscrow.projection.groups w ++ supplyGroups) ∧
      (ownerOps ++ (setup ++ suffix)).foldlM applyOp (start xs reads) =
        if next = (w SpendEpoch.requested).val then
          some (start (((SpendEpoch.advance ys parents entries owner spender next).set 7
            (NativeEscrow.updated accounts allowances owner spender (resultFields w))).set 6
            (.cell (fieldCell ((w NativeSupply.current).val - (w NativeSupply.debit).val))))
            ((((reads ++ [bitCell previous.isSome]) ++ [bitCell prior.isSome]) ++ [.u64 next]) ++
              [.scalar (NativeState.field (w NativeSupply.current))]))
        else none := by
  obtain ⟨preparedLedger, parentMap, ready, nextRoot, nextOwner, frame⟩ :=
    prepared root outer reads
  obtain ⟨setup, steps, writes, ys, parents, entries, setupAt, stepsAt, writesAt, frame',
      root', owner', entry', initTranscript, transcript, applied⟩ :=
    EpochInit.checked_suffix initSat epoch supply input ownerWire spenderWire modulus fromKey
      spenderKey flagAt readAt recordValues nextRoot nextOwner stored
      ((frame 7 (by decide)).trans escrow) account ((frame 6 (by decide)).trans slot)
      (reads ++ [bitCell previous.isSome])
  refine ⟨_, setup, steps, writes, ys, parents, entries,
    evaluate_prepare modulus fromKey ownerAt, setupAt, stepsAt, writesAt,
    fun i ne => (frame' i ne).trans (frame i ne), root', owner', entry',
    groups sat ownerInput ownerWire, initTranscript, transcript, ?_⟩
  rw [List.foldlM_append, ready, Option.bind_eq_bind, Option.bind_some]
  exact applied

end OpenZeppelinPort.ConfidentialTokenBurnFrom.EpochOwner
