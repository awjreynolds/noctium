import proofs.ConfidentialTokenBurnFromImpactSupply
import proofs.ConfidentialTokenMintImpactMachine

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeEscrow

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactPlan (Scheduled plain decodeOperation Term)

abbrev Entries := List (List Nat × Node)

def escrowOps (owner spender : List Nat) (fields : List Scalar) : List Concrete :=
  [.indexPath 7 Bool.true [owner], .pushBytes Bool.false spender,
   .pushFields Bool.true .escrow fields, .scalar (.insert 3)]

def updated (owners spenders : Entries) (owner spender : List Nat)
    (fields : List Scalar) : Node :=
  .map (updateAssoc owner (.map (updateAssoc spender (.cell (.record .escrow fields))
    spenders)) owners)

def start (xs : Ledger) (reads : List Cell) : Machine :=
  ⟨[⟨Bool.true, .array xs⟩], reads⟩

variable {xs : Ledger} {owners spenders : Entries} {owner : List Nat}

private theorem getSlot {i : Nat} {v : Node} (key : arrayKey (slotCell i) = some i)
    (found : xs[i]? = some v) : getChild (.array xs) (slotCell i) = some v := by
  simp [getChild, key, found]

private theorem putSlot {i : Nat} (key : arrayKey (slotCell i) = some i)
    (bound : i < xs.length) (v : Node) :
    setChild (.array xs) (slotCell i) v = some (.array (xs.set i v)) := by
  simp [setChild, key, guard, bound]

theorem write_run (root : xs[7]? = some (.map owners))
    (child : owners.lookup owner = some (.map spenders))
    (spender : List Nat) (fields : List Scalar) (reads : List Cell) :
    (escrowOps owner spender fields).foldlM applyOp (start xs reads) =
      some (start (xs.set 7 (updated owners spenders owner spender fields)) reads) := by
  have slot := getSlot (by decide) root
  have inner : getChild (.map owners) (.bytes32 owner) = some (.map spenders) := child
  have put := putSlot (i := 7) (xs := xs) (by decide)
    (List.getElem?_eq_some_iff.mp root).choose
    (updated owners spenders owner spender fields)
  have path : index Bool.true [slotCell 7, .bytes32 owner] (start xs reads).stack =
      some [⟨Bool.true, .map spenders⟩, ⟨Bool.false, .cell (.bytes32 owner)⟩,
        ⟨Bool.true, .map owners⟩, ⟨Bool.false, .cell (slotCell 7)⟩,
        ⟨Bool.true, .array xs⟩] := by
    simp [start, index, slot, inner]
  have visit : applyOp (start xs reads) (.indexPath 7 Bool.true [owner]) =
      some ⟨[⟨Bool.true, .map spenders⟩, ⟨Bool.false, .cell (.bytes32 owner)⟩,
        ⟨Bool.true, .map owners⟩, ⟨Bool.false, .cell (slotCell 7)⟩,
        ⟨Bool.true, .array xs⟩], reads⟩ := by
    unfold start at path ⊢
    simp [applyOp, expand, step, path]
  rw [escrowOps, List.foldlM_cons, visit, Option.bind_eq_bind, Option.bind_some]
  have ins : insertPath 3 [⟨Bool.true, .cell (.record .escrow fields)⟩,
      ⟨Bool.false, .cell (.bytes32 spender)⟩, ⟨Bool.true, .map spenders⟩,
      ⟨Bool.false, .cell (.bytes32 owner)⟩, ⟨Bool.true, .map owners⟩,
      ⟨Bool.false, .cell (slotCell 7)⟩, ⟨Bool.true, .array xs⟩] =
      some (start (xs.set 7 (updated owners spenders owner spender fields)) reads).stack := by
    change (do
      let v ← setChild (.array xs) (slotCell 7) (updated owners spenders owner spender fields)
      insertPath 0 [⟨Bool.true, v⟩]) = _
    rw [put]
    rfl
  unfold start at ins ⊢
  simp [applyOp, expand, step, ins]

private theorem supply_run {before : Scalar}
    (slot : xs[6]? = some (.cell (.scalar (NativeState.sized 16 before))))
    (after : Scalar) (reads : List Cell) :
    ((NativeSupply.operations before after).map Concrete.scalar).foldlM applyOp
      (start xs reads) = some (start (xs.set 6 (.cell (.scalar (NativeState.sized 16 after))))
        (reads ++ [.scalar (NativeState.sized 16 before)])) := by
  have get := getSlot (by decide) slot
  have put := putSlot (i := 6) (xs := xs) (by decide)
    (List.getElem?_eq_some_iff.mp slot).choose (.cell (.scalar (NativeState.sized 16 after)))
  have ins : insertPath 1 [⟨Bool.true, .cell (.scalar (NativeState.sized 16 after))⟩,
      ⟨Bool.false, .cell (slotCell 6)⟩, ⟨Bool.true, .array xs⟩] =
      some [⟨Bool.true, .array (xs.set 6 (.cell (.scalar (NativeState.sized 16 after))))⟩] := by
    simp [insertPath, put]
  change ([.scalar .dup, .scalar (.index 6 Bool.false),
    .scalar (.popeq (NativeState.sized 16 before)),
    .scalar (.push (NativeState.slotKey 6) Bool.false),
    .scalar (.push (NativeState.sized 16 after) Bool.true), .scalar (.insert 1)] :
    List Concrete).foldlM applyOp (start xs reads) = _
  unfold slotCell at ins
  simp [applyOp, expand, step, start, index, get, guard, ins]

/-- The two writes share a strong vector. The supply read observes the original
cell, and the final insertion leaves the updated escrow map in place. -/
theorem execute_suffix {hash : Hash} {w : Assignment} {streams : InputStreams}
    {observed : List (List Scalar)}
    (sat : CircuitSatisfies hash NativeSupply.fragment streams w observed)
    (root : xs[7]? = some (.map owners))
    (child : owners.lookup owner = some (.map spenders))
    (slot : xs[6]? = some (.cell (.scalar (NativeState.sized 16 (w NativeSupply.current)))))
    (spender : List Nat) (fields : List Scalar) (reads : List Cell) :
    (w NativeSupply.debit).val ≤ (w NativeSupply.current).val ∧
    (escrowOps owner spender fields ++
      (NativeSupply.operations (w NativeSupply.current) (w NativeSupply.result)).map
        Concrete.scalar).foldlM applyOp (start xs reads) = some (start
        ((xs.set 7 (updated owners spenders owner spender fields)).set 6
          (.cell (uint128Cell ((w NativeSupply.current).val - (w NativeSupply.debit).val))))
        (reads ++ [.scalar (NativeState.sized 16 (w NativeSupply.current))])) := by
  obtain ⟨enough, _, value⟩ := NativeSupply.exact_debit sat
  refine ⟨enough, ?_⟩
  rw [value, List.foldlM_append, write_run root child, Option.bind_eq_bind, Option.bind_some]
  apply supply_run
  rw [List.getElem?_set_ne (by decide : 7 ≠ 6)]
  exact slot

def outputs : List Term :=
  ["nextSpenderC1X", "nextSpenderC1Y", "nextSpenderC2X", "nextSpenderC2Y",
   "nextOwnerC1X", "nextOwnerC1Y", "nextOwnerC2X", "nextOwnerC2Y",
   "ownerMemoEphemeralX", "ownerMemoEphemeralY", "ownerMemoAmount"].map
    fun name => .ref ("result." ++ name)

def schedule : List Scheduled :=
  [plain (.indexPath 7 Bool.true [.ref "fromAddress"]),
   plain (.push Bool.false .bytes32 (.ref "spenderId")),
   plain (.pushFields Bool.true .escrow outputs), plain (.insert 3)]

theorem evaluate_write {ctx : EvalContext} {env : EvalEnv} {spender : List Nat}
    {values : List Scalar}
    (fromKey : evaluate ctx env (.ref "fromAddress") = some (.bytes 32 owner))
    (spenderKey : evaluate ctx env (.ref "spenderId") = some (.bytes 32 spender))
    (recordValues : fields ctx env .escrow outputs = some values) :
    evaluateOperations ctx env schedule = some (escrowOps owner spender values) := by
  simp [schedule, plain, evaluateOperations, evaluateScheduled, instantiate, key,
    fromKey, spenderKey, aligned, recordValues, escrowOps]

private def imm (n : Nat) : Operand := .immediate (scalar n)

private def keyWords (name : String) : List Operand :=
  [imm 1, imm 32, .reference ("%input__noctium_bytes32_" ++ name ++ "_high"),
    .reference ("%input__noctium_bytes32_" ++ name ++ "_low31")]

def rows : List Instruction :=
  let marker := imm (Field.modulus - 2)
  [.impact (imm 1) ([imm 0x71, imm 1, imm 1, imm 7] ++ keyWords "fromAddress"),
   .impact (imm 1) (imm 0x10 :: imm 1 :: keyWords "spenderId"),
   .impact (imm 1) ([imm 0x11, imm 1, imm 11] ++ List.replicate 11 marker ++
     (List.range' 266 11).map fun i => .reference ("%v" ++ toString i)),
   .impact (imm 1) [imm 0x93]]

def checkProjection (relation impact : Lean.Json) : Except String Unit := do
  let instructions ← (← relation.getObjVal? "instructions").getArr?
  let ops ← (← impact.getObjVal? "operations").getArr?
  unless instructions.size == 669 && ops.size == 93 do throw "unexpected burnFrom size"
  let decoded ← (instructions.extract 656 660).toList.mapM NativeRelationJson.decodeInstruction
  unless decoded == rows do throw "burnFrom escrow wires differ"
  let plan ← (ops.extract 83 87).toList.mapM decodeOperation
  unless plan == schedule do throw "burnFrom escrow operations differ"

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR"
    | throw (IO.userError "provide fresh token artifacts via the transfer replay")
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom."
  let relation ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (file ++ "zkir")))
  let impact ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (file ++ "impact.json")))
  IO.ofExcept (checkProjection relation impact)
  let instructions ← IO.ofExcept (relation.getObjVal? "instructions" >>= Lean.Json.getArr?)
  let ops ← IO.ofExcept (impact.getObjVal? "operations" >>= Lean.Json.getArr?)
  let reject := fun (label : String) (zkir plan : Lean.Json) => do
    if (checkProjection zkir plan).isOk then
      throw (IO.userError s!"accepted modified burnFrom escrow projection: {label}")
  let change := fun i op => Lean.Json.mkObj [("operations", .arr (ops.set! i op))]
  let args ← IO.ofExcept (ops[85]!.getObjVal? "expressions" >>= Lean.Json.getArr?)
  reject "reordered record" relation (change 85 (ops[85]!.setObjVal! "expressions"
    (.arr (args.swapIfInBounds 0 4))))
  reject "owner as spender" relation (change 84 (ops[84]!.setObjVal! "expression"
    (Lean.Json.mkObj [("name", .str "fromAddress"), ("tag", .str "reference")])))
  reject "weak record" relation (change 85 (ops[85]!.setObjVal! "storage" (.bool Bool.false)))
  reject "shallow insert" relation (change 86 (ops[86]!.setObjVal! "n" (Lean.toJson 2)))
  let wires ← IO.ofExcept (instructions[658]!.getObjVal? "inputs" >>= Lean.Json.getArr?)
  let altered := instructions[658]!.setObjVal! "inputs" (.arr (wires.swapIfInBounds 14 18))
  reject "swapped output wires"
    (Lean.Json.mkObj [("instructions", .arr (instructions.set! 658 altered))]) impact

end OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeEscrow
