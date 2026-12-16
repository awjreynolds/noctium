import proofs.ConfidentialTokenBurnFromOwnerGroups

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.EscrowRead

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactPlan (Scheduled Term plain decodeOperation RecordKind)
open NativeEscrow (Entries start)

def probe (path : List (List Nat)) (key : List Nat) : List Concrete :=
  [.scalar .dup, .indexPath 7 Bool.false path, .pushBytes Bool.false key,
   .scalar .member, .scalar (.popeq (NativeState.boolean Bool.true))]

def loadRecord (owner spender : List Nat) (values : List Scalar) : List Concrete :=
  [.scalar .dup, .indexPath 7 Bool.false [owner, spender], .popeqFields .escrow values]

def ops (owner spender : List Nat) (values : List Scalar) :=
  probe [] owner ++ (probe [owner] spender ++ loadRecord owner spender values)

def trace (reads : List Cell) (values : List Scalar) :=
  ((reads ++ [bitCell Bool.true]) ++ [bitCell Bool.true]) ++ [.record .escrow values]

variable {xs : Ledger} {accounts allowances : Entries} {owner spender : List Nat}

private theorem getRoot (root : xs[7]? = some (.map accounts)) :
    getChild (.array xs) (fieldCell 7) = some (.map accounts) := by
  have key : arrayKey (fieldCell 7) = some 7 := by decide
  simp [getChild, key, root]

private theorem probe_run (path : List (List Nat)) (key : List Nat) (entries : Entries)
    (reads : List Cell)
    (visit : index Bool.false (fieldCell 7 :: path.map Cell.bytes32)
      [⟨Bool.true, .array xs⟩, ⟨Bool.true, .array xs⟩] =
        some [⟨Bool.true, .map entries⟩, ⟨Bool.true, .array xs⟩]) :
    (probe path key).foldlM applyOp (start xs reads) =
      if (entries.lookup key).isSome then some (start xs (reads ++ [bitCell Bool.true]))
      else none := by
  cases present : (entries.lookup key).isSome <;>
    simp [probe, start, applyOp, expand, step, visit, guard, present, bitCell] <;> decide

private theorem load_run (root : xs[7]? = some (.map accounts))
    (outer : accounts.lookup owner = some (.map allowances))
    {stored : Node} (inner : allowances.lookup spender = some stored)
    (values : List Scalar) (reads : List Cell) (final : Machine) :
    (loadRecord owner spender values).foldlM applyOp (start xs reads) =
      some final ↔
      stored = .cell (.record .escrow values) ∧ final = start xs (reads ++ [.record .escrow values]) := by
  have first : getChild (.map accounts) (.bytes32 owner) = some (.map allowances) := outer
  have second : getChild (.map allowances) (.bytes32 spender) = some stored := inner
  cases stored with
  | «cell» c =>
    by_cases h : c = .record .escrow values
    · subst c
      simp [loadRecord, start, applyOp, expand, step, index, getRoot root, first, second, guard, eq_comm]
    · simp [loadRecord, start, applyOp, expand, step, index, getRoot root, first, second, guard, h,
        show (failure : Option Unit) = none from rfl]
  | _ => simp [loadRecord, start, applyOp, expand, step, index, getRoot root, first, second]

/-- Success forces both memberships and equality of the entire record.
The checked reads leave the original strong vector unchanged. -/
theorem run_iff (root : xs[7]? = some (.map accounts))
    (owner spender : List Nat) (values : List Scalar) (reads : List Cell) (final : Machine) :
    (ops owner spender values).foldlM applyOp (start xs reads) = some final ↔
      (∃ entries, accounts.lookup owner = some (.map entries) ∧
        entries.lookup spender = some (.cell (.record .escrow values))) ∧
      final = start xs (trace reads values) := by
  have visit : index Bool.false [fieldCell 7]
      [⟨Bool.true, .array xs⟩, ⟨Bool.true, .array xs⟩] =
      some [⟨Bool.true, .map accounts⟩, ⟨Bool.true, .array xs⟩] := by
    simp [index, getRoot root]
  rw [ops, List.foldlM_append, probe_run [] owner accounts reads visit]
  cases found : accounts.lookup owner with
  | none => simp
  | some node =>
    have first : getChild (.map accounts) (.bytes32 owner) = some node := found
    simp only [Option.isSome_some, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
      List.foldlM_append]
    cases node with
    | «map» entries =>
      have path : index Bool.false [fieldCell 7, .bytes32 owner]
          [⟨Bool.true, .array xs⟩, ⟨Bool.true, .array xs⟩] =
          some [⟨Bool.true, .map entries⟩, ⟨Bool.true, .array xs⟩] := by
        simp [index, getRoot root, first]
      rw [probe_run [owner] spender entries _ path]
      cases stored : entries.lookup spender with
      | none => simp [stored]
      | some v =>
        simp only [Option.isSome_some, ↓reduceIte, Option.bind_some]
        rw [load_run root found stored]
        simp [trace, stored]
    | _ =>
      simp [probe, start, applyOp, expand, step, index, getRoot root, first]

def names := RecordKind.escrow.fields.map ("oldEscrow_" ++ ·)
def wires := names.map ("%input_" ++ ·)
def oldFields (w : Assignment) := wires.map w

def schedule : List Scheduled :=
  [plain .dup, plain (.indexPath 7 Bool.false []),
   plain (.push Bool.false .bytes32 (.ref "fromAddress")), plain .member,
   plain (.popeq .bit (.ref "ownerEscrowPresent")),
   plain .dup, plain (.indexPath 7 Bool.false [.ref "fromAddress"]),
   plain (.push Bool.false .bytes32 (.ref "spenderId")), plain .member,
   plain (.popeq .bit (.ref "escrowPresent")),
   plain .dup, plain (.indexPath 7 Bool.false [.ref "fromAddress", .ref "spenderId"]),
   plain (.popeqFields .escrow (names.map Term.ref))]

theorem evaluate_read {ctx : EvalContext} {env : EvalEnv} {values : List Scalar}
    (fromKey : evaluate ctx env (.ref "fromAddress") = some (.bytes 32 owner))
    (spenderKey : evaluate ctx env (.ref "spenderId") = some (.bytes 32 spender))
    (ownerAt : evaluate ctx env (.ref "ownerEscrowPresent") = some (.bool Bool.true))
    (spenderAt : evaluate ctx env (.ref "escrowPresent") = some (.bool Bool.true))
    (recordAt : fields ctx env .escrow (names.map Term.ref) = some values) :
    evaluateOperations ctx env schedule = some (ops owner spender values) := by
  simp [schedule, plain, evaluateOperations, evaluateScheduled, instantiate, key,
    fromKey, spenderKey, ownerAt, spenderAt, aligned, recordAt, ops, probe, loadRecord]

def ownerFlag := "%input_ownerEscrowPresent"
def spenderFlag := "%input_escrowPresent"

private def imm (n : Nat) : Operand := .immediate (scalar n)
private def keyWords (name : String) : List Operand :=
  [imm 1, imm 32, .reference ("%input__noctium_bytes32_" ++ name ++ "_high"),
    .reference ("%input__noctium_bytes32_" ++ name ++ "_low31")]

def fragment : Program :=
  let marker := imm (Field.modulus - 2)
  let path := [imm 1, marker, imm 7]
  let a := keyWords "fromAddress"
  let b := keyWords "spenderId"
  ⟨[.input .public ownerFlag, .boolean (.reference ownerFlag),
    .input .public spenderFlag, .boolean (.reference spenderFlag)] ++
    wires.map (Instruction.input .public) ++
    [.testEq (.reference ownerFlag) (imm 1) "%v284", .assert (.reference "%v284"),
     .testEq (.reference spenderFlag) (imm 1) "%v285", .assert (.reference "%v285"),
     .impact (imm 1) [imm 0x30], .impact (imm 1) (imm 0x50 :: path),
     .impact (imm 1) ([imm 0x10, imm 1] ++ a), .impact (imm 1) [imm 0x18],
     .select (.reference ownerFlag) (imm 1) (imm 0) "%v297",
     .impact (imm 1) [imm 12, imm 1, imm 1, .reference "%v297"],
     .impact (imm 1) [imm 0x30], .impact (imm 1) (imm 0x51 :: path ++ a),
     .impact (imm 1) ([imm 0x10, imm 1] ++ b), .impact (imm 1) [imm 0x18],
     .select (.reference spenderFlag) (imm 1) (imm 0) "%v298",
     .impact (imm 1) [imm 12, imm 1, imm 1, .reference "%v298"],
     .impact (imm 1) [imm 0x30], .impact (imm 1) (imm 0x52 :: path ++ a ++ b),
     .impact (imm 1) ([imm 12, imm 11] ++ List.replicate 11 marker ++
       wires.map Operand.reference)], 0, Bool.false⟩

def checkProjection (body plan : Array Lean.Json) : Except String Unit := do
  unless body.size == 669 && plan.size == 93 do throw "unexpected burnFrom size"
  let rows := body.extract 498 513 ++ body.extract 535 539 ++ body.extract 604 619
  let expected ← NativeRelationJson.arrayField (NativeRelationJson.encode fragment) "instructions"
  unless rows == expected do throw "burnFrom escrow read constraints differ"
  let decoded ← (plan.extract 45 58).toList.mapM decodeOperation
  unless decoded == schedule do throw "burnFrom escrow read operations differ"

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR"
    | throw (IO.userError "provide fresh token artifacts via the transfer replay")
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom."
  let relation ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (file ++ "zkir")))
  let impact ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (file ++ "impact.json")))
  let body ← IO.ofExcept (NativeRelationJson.arrayField relation "instructions")
  let plan ← IO.ofExcept (NativeRelationJson.arrayField impact "operations")
  IO.ofExcept (checkProjection body plan)
  let reject := fun (label : String) rows ops => do
    if (checkProjection rows ops).isOk then
      throw (IO.userError s!"accepted modified escrow read: {label}")
  let change := fun (i : Nat) key value => body.set! i (body[i]!.setObjVal! key value)
  reject "public field order" (body.swapIfInBounds 502 506) plan
  reject "owner absence" (change 535 "b" (.str "0x00")) plan
  reject "missing spender assertion" (change 538 "cond" (.str "%v284")) plan
  let inputs ← IO.ofExcept (NativeRelationJson.arrayField body[618]! "inputs")
  reject "memo wire order" (change 618 "inputs" (.arr (inputs.swapIfInBounds 22 23))) plan
  reject "wrong root" body (plan.set! 46 (plan[46]!.setObjVal! "slot" (Lean.toJson 8)))
  let keys ← IO.ofExcept (NativeRelationJson.arrayField plan[56]! "keys")
  reject "reversed keys" body (plan.set! 56 (plan[56]!.setObjVal! "keys" (.arr (keys.swapIfInBounds 0 1))))
  let args ← IO.ofExcept (NativeRelationJson.arrayField plan[57]! "expressions")
  reject "swapped records" body (plan.set! 57
    (plan[57]!.setObjVal! "expressions" (.arr (args.swapIfInBounds 0 4))))

end OpenZeppelinPort.ConfidentialTokenBurnFrom.EscrowRead
