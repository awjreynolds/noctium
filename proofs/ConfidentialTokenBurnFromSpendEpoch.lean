import proofs.ConfidentialTokenBurnFromEscrowGroups

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.SpendEpoch

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactPlan (Scheduled plain decodeOperation)
open ConfidentialTokenMintImpactGroups (concreteGroups)
open NativeEscrow (Entries start KeyAgreement resultFields)

def ops (owner spender : List Nat) (claimed : Nat) : List Concrete :=
  [.indexPath 8 Bool.true [owner, spender], .addImmediate 1, .scalar (.insert 3),
   .scalar .dup, .indexPath 8 Bool.false [owner, spender], .popeqU64 claimed]

def advance (xs : Ledger) (owners spenders : Entries) (owner spender : List Nat)
    (next : Nat) : Ledger :=
  xs.set 8 (.map (updateAssoc owner (.map (updateAssoc spender (.cell (.u64 next))
    spenders)) owners))

variable {xs : Ledger} {owners spenders : Entries} {owner spender : List Nat} {old : Nat}

/-- Start after the guarded creation of a missing counter. The VM increments
the stored value, reconstructs both maps and checks the post-write read. -/
theorem run (root : xs[8]? = some (.map owners))
    (outer : owners.lookup owner = some (.map spenders))
    (inner : spenders.lookup spender = some (.cell (.u64 old)))
    (claimed : Nat) (reads : List Cell) :
    (ops owner spender claimed).foldlM applyOp (start xs reads) =
      if old + 1 < 2 ^ 64 ∧ old + 1 = claimed then
        some (start (advance xs owners spenders owner spender (old + 1))
          (reads ++ [.u64 (old + 1)])) else none := by
  have key : arrayKey (slotCell 8) = some 8 := by decide
  have bound := (List.getElem?_eq_some_iff.mp root).choose
  have get : getChild (.array xs) (slotCell 8) = some (.map owners) := by
    simp [getChild, key, root]
  have first : getChild (.map owners) (.bytes32 owner) = some (.map spenders) := outer
  have second : getChild (.map spenders) (.bytes32 spender) =
      some (.cell (.u64 old)) := inner
  let nextSpenders := updateAssoc spender (.cell (.u64 (old + 1))) spenders
  let nextOwners := updateAssoc owner (.map nextSpenders) owners
  have put : setChild (.array xs) (slotCell 8) (.map nextOwners) =
      some (.array (xs.set 8 (.map nextOwners))) := by
    simp [setChild, key, guard, bound]
  have again : getChild (.array (xs.set 8 (.map nextOwners))) (slotCell 8) =
      some (.map nextOwners) := by simp [getChild, key, bound]
  have ownerAt : getChild (.map nextOwners) (.bytes32 owner) =
      some (.map nextSpenders) := by simp [getChild, nextOwners, updateAssoc]
  have spenderAt : getChild (.map nextSpenders) (.bytes32 spender) =
      some (.cell (.u64 (old + 1))) := by simp [getChild, nextSpenders, updateAssoc]
  have rebuilt : insertPath 3 [⟨Bool.true, .cell (.u64 (old + 1))⟩,
      ⟨Bool.false, .cell (.bytes32 spender)⟩, ⟨Bool.true, .map spenders⟩,
      ⟨Bool.false, .cell (.bytes32 owner)⟩, ⟨Bool.true, .map owners⟩,
      ⟨Bool.false, .cell (slotCell 8)⟩, ⟨Bool.true, .array xs⟩] =
      some [⟨Bool.true, .array (xs.set 8 (.map nextOwners))⟩] := by
    change (do
      let v ← setChild (.array xs) (slotCell 8) (.map nextOwners)
      insertPath 0 [⟨Bool.true, v⟩]) = _
    rw [put]
    rfl
  by_cases fits : old + 1 < 2 ^ 64
  · by_cases same : claimed = old + 1
    · subst claimed
      simp [ops, start, applyOp, expand, step, index, get, first, second, guard,
        fits, rebuilt, again, ownerAt, spenderAt]
      rfl
    · simp [ops, start, applyOp, expand, step, index, get, first, second, guard,
        fits, rebuilt, again, ownerAt, spenderAt, Ne.symm same]
  · simp [ops, start, applyOp, expand, step, index, get, first, second, guard, fits,
      show (failure : Option Unit) = none from rfl]

def actual := "%input_actualSpendEpoch"
def requested := "%input_spendEpoch"

private def imm (n : Nat) : Operand := .immediate (scalar n)

private def keyWords (name : String) : List Operand :=
  [imm 1, imm 32, .reference ("%input__noctium_bytes32_" ++ name ++ "_high"),
    .reference ("%input__noctium_bytes32_" ++ name ++ "_low31")]

def fragment : Program :=
  let path := [imm 1, imm 1, imm 8] ++
    keyWords "fromAddress" ++ keyWords "spenderId"
  ⟨[.input .public requested, .bits (.reference requested) 64,
    .input .public actual, .bits (.reference actual) 64,
    .testEq (.reference actual) (.reference requested) "%v294", .assert (.reference "%v294"),
    .impact (imm 1) (imm 0x72 :: path), .impact (imm 1) [imm 14, imm 1],
    .impact (imm 1) [imm 0x93], .impact (imm 1) [imm 0x30],
    .impact (imm 1) (imm 0x52 :: path),
    .impact (imm 1) [imm 12, imm 1, imm 8, .reference actual]], 0, Bool.false⟩

def schedule : List Scheduled :=
  [plain (.indexPath 8 Bool.true [.ref "fromAddress", .ref "spenderId"]),
   plain (.addImmediate 1), plain (.insert 3), plain .dup,
   plain (.indexPath 8 Bool.false [.ref "fromAddress", .ref "spenderId"]),
   plain (.popeq .u64 (.ref "actualSpendEpoch"))]

theorem evaluate_ops {ctx : EvalContext} {env : EvalEnv} {n : Nat}
    (fromKey : evaluate ctx env (.ref "fromAddress") = some (.bytes 32 owner))
    (spenderKey : evaluate ctx env (.ref "spenderId") = some (.bytes 32 spender))
    (readAt : evaluate ctx env (.ref "actualSpendEpoch") = some (.uint (2 ^ 64 - 1) n)) :
    evaluateOperations ctx env schedule = some (ops owner spender n) := by
  simp [schedule, plain, evaluateOperations, evaluateScheduled, instantiate, key,
    fromKey, spenderKey, readAt, aligned, ops]

variable {hash : Hash} {w : Assignment} {streams : InputStreams} {observed : List (List Scalar)}

theorem epochs (sat : CircuitSatisfies hash fragment streams w observed) :
    w actual = w requested ∧ (w requested).val < 2 ^ 64 ∧
    streams.publicValues = [w requested, w requested] := by
  have eq := test_eq_assert_sound (w actual) (w requested) (w "%v294")
    (sat.instructions (.testEq (.reference actual) (.reference requested) "%v294")
      (by simp [fragment]))
    (sat.instructions (.assert (.reference "%v294")) (by simp [fragment]))
  refine ⟨eq, sat.instructions (.bits (.reference requested) 64) (by simp [fragment]), ?_⟩
  rw [← sat.publicInputs]
  change [w requested, w actual] = _
  rw [eq]

theorem groups (sat : CircuitSatisfies hash fragment streams w observed)
    (fromKey : KeyAgreement w "fromAddress" owner)
    (spenderKey : KeyAgreement w "spenderId" spender) :
    (ops owner spender (w actual).val).flatMap concreteGroups = observed := by
  obtain ⟨oh, ol⟩ := fromKey
  obtain ⟨sh, sl⟩ := spenderKey
  change w "%input__noctium_bytes32_fromAddress_high" = _ at oh
  change w "%input__noctium_bytes32_fromAddress_low31" = _ at ol
  change w "%input__noctium_bytes32_spenderId_high" = _ at sh
  change w "%input__noctium_bytes32_spenderId_low31" = _ at sl
  rw [← sat.groups]
  have canon : scalar (w actual).val = w actual := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (w actual).isLt
  simp only [ops, List.flatMap_cons, List.flatMap_nil, concreteGroups,
    ConfidentialTokenMintImpactGroups.indexFields, ConfidentialTokenMintImpactGroups.bytesFields,
    ← oh, ← ol, ← sh, ← sl, canon]
  rfl

/-- Once the counter path exists, the complete sixteen-operation suffix
succeeds exactly for the next epoch. Neither an overflow nor a stale claim
produces a successor. The input ledger and wire agreement are premises. -/
theorem checked {ctx : EvalContext} {env : EvalEnv}
    {supplyStreams : InputStreams} {supplyGroups : List (List Scalar)}
    {accounts allowances : Entries}
    (sat : CircuitSatisfies hash fragment streams w observed)
    (supply : CircuitSatisfies hash NativeSupply.fragment supplyStreams w supplyGroups)
    (ownerWire : KeyAgreement w "fromAddress" owner)
    (spenderWire : KeyAgreement w "spenderId" spender)
    (fromKey : evaluate ctx env (.ref "fromAddress") = some (.bytes 32 owner))
    (spenderKey : evaluate ctx env (.ref "spenderId") = some (.bytes 32 spender))
    (readAt : evaluate ctx env (.ref "actualSpendEpoch") =
      some (.uint (2 ^ 64 - 1) (w actual).val))
    (recordValues : fields ctx env .escrow NativeEscrow.outputs = some (resultFields w))
    (root : xs[8]? = some (.map owners))
    (outer : owners.lookup owner = some (.map spenders))
    (inner : spenders.lookup spender = some (.cell (.u64 old)))
    (escrow : xs[7]? = some (.map accounts))
    (account : accounts.lookup owner = some (.map allowances))
    (slot : xs[6]? = some (.cell (.scalar (NativeState.sized 16 (w NativeSupply.current)))))
    (reads : List Cell) :
    ∃ counterOps writeOps, evaluateOperations ctx env schedule = some counterOps ∧
      evaluateOperations ctx env NativeEscrow.schedule = some writeOps ∧
      let suffix := counterOps ++ (writeOps ++ (NativeSupply.operations (w NativeSupply.current)
        (w NativeSupply.result)).map Concrete.scalar)
      suffix.flatMap concreteGroups =
        observed ++ (NativeEscrow.projection.groups w ++ supplyGroups) ∧
      suffix.foldlM applyOp (start xs reads) =
        if old + 1 = (w requested).val then
          some (start (((advance xs owners spenders owner spender (old + 1)).set 7
            (NativeEscrow.updated accounts allowances owner spender (resultFields w))).set 6
            (.cell (uint128Cell ((w NativeSupply.current).val - (w NativeSupply.debit).val))))
            ((reads ++ [.u64 (old + 1)]) ++
              [.scalar (NativeState.sized 16 (w NativeSupply.current))]))
        else none := by
  let advanced := advance xs owners spenders owner spender (old + 1)
  have keptEscrow : advanced[7]? = some (.map accounts) := by
    unfold advanced advance
    rw [List.getElem?_set_ne (by decide : 8 ≠ 7)]
    exact escrow
  have keptSupply : advanced[6]? =
      some (.cell (.scalar (NativeState.sized 16 (w NativeSupply.current)))) := by
    unfold advanced advance
    rw [List.getElem?_set_ne (by decide : 8 ≠ 6)]
    exact slot
  obtain ⟨writes, evaluated, transcript, _, applied⟩ :=
    NativeEscrow.checked_suffix supply ownerWire spenderWire fromKey spenderKey recordValues
      keptEscrow account keptSupply (reads ++ [.u64 (old + 1)])
  refine ⟨_, writes, evaluate_ops fromKey spenderKey readAt, evaluated, ?_, ?_⟩
  · rw [List.flatMap_append, groups sat ownerWire spenderWire, transcript]
  · rw [List.foldlM_append, run root outer inner, (epochs sat).1]
    split
    · rename_i h
      rw [ite_eq_left h.2, Option.bind_eq_bind, Option.bind_some]
      exact applied
    · rename_i h
      have mismatch : old + 1 ≠ (w requested).val := fun eq =>
        h ⟨eq.symm ▸ (epochs sat).2.1, eq⟩
      rw [ite_eq_right mismatch]
      rfl

def checkProjection (instructions operations : Array Lean.Json) : Except String Unit := do
  unless instructions.size == 669 && operations.size == 93 do throw "unexpected burnFrom size"
  let indices := [40, 41, 517, 518, 555, 556] ++ List.range' 650 6
  let decoded ← indices.mapM fun i => do
    let some row := instructions[i]? | throw "missing spend epoch row"
    NativeRelationJson.decodeInstruction row
  unless decoded == fragment.instructions do throw "burnFrom spend epoch constraints differ"
  let plan ← (operations.extract 77 83).toList.mapM decodeOperation
  unless plan == schedule do throw "burnFrom spend epoch operations differ"

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR"
    | throw (IO.userError "provide fresh token artifacts via the transfer replay")
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom."
  let relation ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (file ++ "zkir")))
  let impact ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (file ++ "impact.json")))
  let rows ← IO.ofExcept (NativeRelationJson.arrayField relation "instructions")
  let plan ← IO.ofExcept (NativeRelationJson.arrayField impact "operations")
  IO.ofExcept (checkProjection rows plan)
  let reject := fun (label : String) instructions operations => do
    if (checkProjection instructions operations).isOk then
      throw (IO.userError s!"accepted modified spend epoch projection: {label}")
  let change := fun (i : Nat) key value => plan.set! i (plan[i]!.setObjVal! key value)
  reject "widened counter" (rows.set! 518 (rows[518]!.setObjVal! "bits" (Lean.toJson 65))) plan
  reject "self comparison" (rows.set! 555 (rows[555]!.setObjVal! "b" (.str actual))) plan
  reject "unchecked equality" (rows.set! 556 (rows[556]!.setObjVal! "cond" (.str "0x01"))) plan
  let wires ← IO.ofExcept (NativeRelationJson.arrayField rows[655]! "inputs")
  reject "read from requested wire"
    (rows.set! 655 (rows[655]!.setObjVal! "inputs" (.arr (wires.set! 3 (.str requested))))) plan
  let keys ← IO.ofExcept (NativeRelationJson.arrayField plan[77]! "keys")
  reject "reversed path" rows (change 77 "keys" (.arr (keys.swapIfInBounds 0 1)))
  reject "double increment" rows (change 78 "amount" (Lean.toJson 2))
  reject "shallow insert" rows (change 79 "n" (Lean.toJson 2))
  reject "wrong read slot" rows (change 81 "slot" (Lean.toJson 7))

end OpenZeppelinPort.ConfidentialTokenBurnFrom.SpendEpoch
