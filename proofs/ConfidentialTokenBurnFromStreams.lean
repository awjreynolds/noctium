import proofs.ConfidentialTokenBurnFromReadGroups

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.Streams

open Noctium Verification NativeRelation

def publicNames : List String :=
  ["%input__noctium_bytes32_fromAddress_high", "%input__noctium_bytes32_fromAddress_low31",
   "%input__noctium_bytes32_spenderId_high", "%input__noctium_bytes32_spenderId_low31",
   "%input_ownerPk_x", "%input_ownerPk_y", "%input_spenderC1_x", "%input_spenderC1_y",
   "%input_spenderC2_x", "%input_spenderC2_y", "%input_ownerC1_x", "%input_ownerC1_y",
   "%input_ownerC2_x", "%input_ownerC2_y", SpendEpoch.requested, "%input_isInitialized",
   "%input_ownerRegistered", "%input_spenderRegistered", "%input_storedSpenderKey_x",
   "%input_storedSpenderKey_y", "%input_storedOwnerKey_x", "%input_storedOwnerKey_y",
   EscrowRead.ownerFlag, EscrowRead.spenderFlag] ++ EscrowRead.wires ++
   [EpochOwner.flag, EpochInit.flag, SpendEpoch.actual, NativeSupply.current]

private def bytes (helper : Nat) :=
  (List.range 32).map fun i => "%input_$helper" ++ toString helper ++ "_byte_" ++ toString i

def privateNames : List String :=
  [NativeSupply.debit] ++ bytes 9 ++ bytes 11 ++ ["%input_$helper18"] ++ bytes 21

/-- Input declarations only. Keep the original row positions and verify the
complete list so a new declaration between selected rows cannot go unnoticed. -/
def declarations : List (Nat × Instruction) :=
  let publicRows := [0, 2, 4, 6, 10, 11, 16, 17, 22, 23, 28, 29, 34, 35, 40,
    488, 490, 492, 494, 495, 496, 497, 498, 500] ++ List.range' 502 11 ++ [513, 515, 517, 519]
  let privateRows := 8 :: List.range' 42 97 2
  let pubRows := publicRows.zip (publicNames.map (Instruction.input .public))
  let privRows := privateRows.zip (privateNames.map (Instruction.input .private))
  pubRows.take 4 ++ privRows.take 1 ++ (pubRows.drop 4).take 11 ++
    privRows.drop 1 ++ pubRows.drop 15

def checkRows (body : Array Lean.Json) : Except String Unit := do
  unless body.size == 669 do throw "unexpected burnFrom size"
  let mut found := []
  for i in [:body.size] do
    let row := body[i]!
    let op ← NativeRelationJson.stringField row "op"
    if op == "public_input" || op == "private_input" then
      found := (i, ← NativeRelationJson.decodeInstruction row) :: found
  unless found.reverse == declarations do throw "burnFrom input declarations differ"

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR"
    | throw (IO.userError "provide fresh token artifacts via the transfer replay")
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  let relation ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let body ← IO.ofExcept (NativeRelationJson.arrayField relation "instructions")
  IO.ofExcept (checkRows body)
  let reject := fun (label : String) rows => do
    if (checkRows rows).isOk then throw (IO.userError s!"accepted modified input: {label}")
  reject "new declaration" (body.set! 1 body[0]!)
  reject "reordered public keys" (body.swapIfInBounds 0 4)
  reject "reordered private bytes" (body.swapIfInBounds 42 44)
  reject "changed balance visibility" (body.set! 170 (body[170]!.setObjVal! "op" (.str "public_input")))
  reject "renamed epoch" (body.set! 40 (body[40]!.setObjVal! "output" (.str "%input_other")))

/-- Binding the ordered declarations is a premise about the witness and
the two input streams. No other constraint or commitment follows from it. -/
structure Bound (full : InputStreams) (w : Assignment) : Prop where
  publicInputs : full.publicValues = publicNames.map w
  privateInputs : full.privateValues = privateNames.map w

def escrow (full : InputStreams) : InputStreams :=
  ⟨(full.publicValues.drop 22).take 13, []⟩

def owner (full : InputStreams) : InputStreams :=
  ⟨(full.publicValues.drop 35).take 1, []⟩

def spender (full : InputStreams) : InputStreams :=
  ⟨(full.publicValues.drop 36).take 1, []⟩

def epoch (full : InputStreams) : InputStreams :=
  ⟨(full.publicValues.drop 14).take 1 ++ (full.publicValues.drop 37).take 1, []⟩

def supply (full : InputStreams) : InputStreams :=
  ⟨full.publicValues.drop 38, full.privateValues.take 1⟩

variable {full : InputStreams} {w : Assignment}

theorem lengths (bound : Bound full w) :
    full.publicValues.length = 39 ∧ full.privateValues.length = 98 ∧
    full.privateValues[65]? = some (w "%input_$helper18") := by
  rw [bound.publicInputs, bound.privateInputs]
  exact ⟨rfl, rfl, rfl⟩

def Matches (program : Program) (w : Assignment) (inputs : InputStreams) : Prop :=
  program.inputValues .public w = inputs.publicValues ∧
  program.inputValues .private w = inputs.privateValues

theorem slices (bound : Bound full w) :
    Matches EscrowRead.fragment w (escrow full) ∧
    Matches EpochOwner.fragment w (owner full) ∧
    Matches EpochInit.fragment w (spender full) ∧
    Matches SpendEpoch.fragment w (epoch full) ∧
    Matches NativeSupply.fragment w (supply full) := by
  simp only [Matches, escrow, owner, spender, epoch, supply, bound.publicInputs, bound.privateInputs]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- The non-input obligations of a projected circuit. -/
structure Checks (hash : Hash) (program : Program) (w : Assignment)
    (groups : List (List Scalar)) : Prop where
  rows : ∀ row ∈ program.instructions, row.Holds hash w
  transcript : program.groups w = groups

theorem Checks.bind {hash : Hash} {program : Program} {groups : List (List Scalar)}
    (checks : Checks hash program w groups) (matched : Matches program w full) :
    CircuitSatisfies hash program full w groups :=
  ⟨checks.rows, matched.1, matched.2, checks.transcript⟩

def inputs : Program := ⟨declarations.map Prod.snd, 0, Bool.false⟩

theorem declaration_order (w : Assignment) :
    inputs.inputValues .public w = publicNames.map w ∧
    inputs.inputValues .private w = privateNames.map w := by
  constructor <;> with_unfolding_all rfl

theorem bound_iff : Bound full w ↔ Matches inputs w full := by
  rw [Matches, (declaration_order w).1, (declaration_order w).2]
  exact ⟨fun h => ⟨h.publicInputs.symm, h.privateInputs.symm⟩,
    fun h => ⟨h.1.symm, h.2.symm⟩⟩

variable {hash : Hash} {readGroups ownerGroups spenderGroups epochGroups supplyGroups :
  List (List Scalar)}

/-- One ordered pair of streams determines all five projections. In
particular the requested epoch precedes the escrow read, whereas the
observed epoch follows it. The debit is the first private input. -/
theorem bind_all (bound : Bound full w)
    (recordCheck : Checks hash EscrowRead.fragment w readGroups)
    (ownerCheck : Checks hash EpochOwner.fragment w ownerGroups)
    (spenderCheck : Checks hash EpochInit.fragment w spenderGroups)
    (epochCheck : Checks hash SpendEpoch.fragment w epochGroups)
    (supplyCheck : Checks hash NativeSupply.fragment w supplyGroups) :
    CircuitSatisfies hash EscrowRead.fragment (escrow full) w readGroups ∧
    CircuitSatisfies hash EpochOwner.fragment (owner full) w ownerGroups ∧
    CircuitSatisfies hash EpochInit.fragment (spender full) w spenderGroups ∧
    CircuitSatisfies hash SpendEpoch.fragment (epoch full) w epochGroups ∧
    CircuitSatisfies hash NativeSupply.fragment (supply full) w supplyGroups := by
  obtain ⟨a, b, c, d, e⟩ := slices bound
  exact ⟨recordCheck.bind a, ownerCheck.bind b, spenderCheck.bind c,
    epochCheck.bind d, supplyCheck.bind e⟩

open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintSupply
open NativeEscrow (Entries start)

/-- A successful modeled read binds the full public stream at indices
22 through 34 to both flags and all eleven source fields. -/
theorem read_from_stream {ctx : EvalContext} {env outputs : EvalEnv}
    {state next : LedgerState} {xs : Ledger} {accounts : Entries}
    {fromAddress spenderId : List Nat}
    (ownerAt : env.lookup "fromAddress" = some (.bytes 32 fromAddress))
    (spenderAt : env.lookup "spenderId" = some (.bytes 32 spenderId))
    (source : burnFromEntry.run ctx env state = .ok (outputs, next))
    (root : xs[7]? = some (.map accounts))
    (encoded : EscrowRead.EncodesPath state accounts fromAddress spenderId)
    (bound : Bound full w) (checks : Checks hash EscrowRead.fragment w readGroups)
    (reads : List Cell) :
    ∃ coords, StoredRecord state fromAddress spenderId coords ∧
      ∀ final, (EscrowRead.ops fromAddress spenderId (EscrowRead.oldFields w)).foldlM
        applyOp (start xs reads) = some final ↔
        ((full.publicValues.drop 22).take 13).map Fin.val = [1, 1] ++ coords ∧
        final = start xs (EscrowRead.trace reads (EscrowRead.oldFields w)) :=
  EscrowRead.source_read ownerAt spenderAt source root encoded (checks.bind (slices bound).1) reads

theorem epoch_and_debit (bound : Bound full w)
    (epochCheck : Checks hash SpendEpoch.fragment w epochGroups)
    (supplyCheck : Checks hash NativeSupply.fragment w supplyGroups) :
    full.publicValues[14]? = full.publicValues[37]? ∧
    full.privateValues[0]? = some (w NativeSupply.debit) ∧
    full.publicValues[38]? = some (w NativeSupply.current) ∧
    (w NativeSupply.debit).val ≤ (w NativeSupply.current).val ∧
    w NativeSupply.result = scalar ((w NativeSupply.current).val - (w NativeSupply.debit).val) := by
  obtain ⟨_, _, _, d, e⟩ := slices bound
  have eq := (SpendEpoch.epochs (epochCheck.bind d)).1
  obtain ⟨enough, _, result⟩ := NativeSupply.exact_debit (supplyCheck.bind e)
  rw [bound.publicInputs, bound.privateInputs]
  exact ⟨congrArg some eq.symm, rfl, rfl, enough, result⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.Streams
