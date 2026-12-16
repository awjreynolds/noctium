import proofs.ConfidentialTokenBurnFromPairFrame

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.EpochInit

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactPlan (Scheduled Term plain decodeOperation guardName)
open NativeEscrow (Entries start)

def probe (owner spender : List Nat) (present : _root_.Bool) : List Concrete :=
  [.scalar .dup, .indexPath 8 Bool.false [owner], .pushBytes Bool.false spender,
   .scalar .member, .scalar (.popeq (NativeState.boolean present))]

def create (owner spender : List Nat) : List Concrete :=
  [.indexPath 8 Bool.true [owner], .pushBytes Bool.false spender, .pushU64 Bool.true 0,
   .scalar (.insert 3)]

def prepare (owner spender : List Nat) (present : _root_.Bool) :=
  probe owner spender present ++ if present then [] else create owner spender

variable {xs : Ledger} {owners spenders : Entries} {owner spender : List Nat}

theorem probe_run (root : xs[8]? = some (.map owners))
    (outer : owners.lookup owner = some (.map spenders))
    (spender : List Nat) (present : _root_.Bool) (reads : List Cell) :
    (probe owner spender present).foldlM applyOp (start xs reads) =
      if (spenders.lookup spender).isSome = present then
        some (start xs (reads ++ [bitCell present])) else none := by
  have key : arrayKey (fieldCell 8) = some 8 := by decide
  have get : getChild (.array xs) (fieldCell 8) = some (.map owners) := by
    simp [getChild, key, root]
  have first : getChild (.map owners) (.bytes32 owner) = some (.map spenders) := outer
  cases present <;> cases presentAt : (spenders.lookup spender).isSome <;>
    simp [probe, start, applyOp, expand, step, index, get, first, guard, presentAt,
      bitCell] <;> decide

private theorem create_run (root : xs[8]? = some (.map owners))
    (outer : owners.lookup owner = some (.map spenders))
    (spender : List Nat) (reads : List Cell) :
    (create owner spender).foldlM applyOp (start xs reads) =
      some (start (SpendEpoch.advance xs owners spenders owner spender 0) reads) := by
  have key : arrayKey (fieldCell 8) = some 8 := by decide
  have get : getChild (.array xs) (fieldCell 8) = some (.map owners) := by
    simp [getChild, key, root]
  have first : getChild (.map owners) (.bytes32 owner) = some (.map spenders) := outer
  have bound := (List.getElem?_eq_some_iff.mp root).choose
  simp [create, start, applyOp, expand, step, index, get, first, insertPath,
    setChild, key, guard, bound, SpendEpoch.advance]

def epochCell (n : Nat) : Node := .cell (.u64 n)

/-- A missing counter starts at zero. An existing counter keeps its value,
including the largest UInt64. Both branches preserve escrow and supply. -/
theorem prepared {prior : Option Nat}
    (root : xs[8]? = some (.map owners))
    (outer : owners.lookup owner = some (.map spenders))
    (stored : spenders.lookup spender = prior.map epochCell) (reads : List Cell) :
    ∃ ys parents entries,
      (prepare owner spender prior.isSome).foldlM applyOp (start xs reads) =
        some (start ys (reads ++ [bitCell prior.isSome])) ∧
      ys[8]? = some (.map parents) ∧ parents.lookup owner = some (.map entries) ∧
      entries.lookup spender = some (epochCell (prior.getD 0)) ∧
      PairFrame.Holds xs ys owner spender := by
  cases prior with
  | some n =>
    refine ⟨xs, owners, spenders, ?_, root, outer, stored, PairFrame.refl ..⟩
    simp [prepare, probe_run root outer, stored]
  | none =>
    let entries := updateAssoc spender (epochCell 0) spenders
    let parents := updateAssoc owner (.map entries) owners
    refine ⟨SpendEpoch.advance xs owners spenders owner spender 0, parents, entries,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [prepare, List.foldlM_append, probe_run root outer, stored]
      exact create_run root outer spender _
    · have bound := (List.getElem?_eq_some_iff.mp root).choose
      simp [SpendEpoch.advance, bound, parents, entries, epochCell]
    · simp [parents, updateAssoc]
    · simp [entries, updateAssoc]
    · exact PairFrame.advance root outer spender 0

def missing := ConfidentialTokenMintImpactPlan.absent "spendEpochPresent" 18

def selectedKey (name : String) : Term :=
  .bind (guardName 43) missing (.select (.ref (guardName 43))
    (.ref name) (.bytes32 (List.replicate 32 0)))

def schedule : List Scheduled :=
  [plain .dup, plain (.indexPath 8 Bool.false [.ref "fromAddress"]),
   plain (.push Bool.false .bytes32 (.ref "spenderId")), plain .member,
   plain (.popeq .bit (.ref "spendEpochPresent")),
   ⟨some missing, .indexPath 8 Bool.true [selectedKey "fromAddress"]⟩,
   ⟨some missing, .push Bool.false .bytes32 (selectedKey "spenderId")⟩,
   ⟨some missing, .push Bool.true .u64 (.uint (2 ^ 64 - 1) 0)⟩,
   ⟨some missing, .insert 3⟩]

variable {ctx : EvalContext} {env : EvalEnv} {present : _root_.Bool}

private theorem guard_eval
    (flagAt : evaluate ctx env (.ref "spendEpochPresent") = some (.bool present)) :
    evaluate ctx env missing = some (.bool (!present)) := by
  have distinct : ("spendEpochPresent" == guardName 18) = Bool.false := by decide
  rw [evaluate] at flagAt
  simp [missing, ConfidentialTokenMintImpactPlan.absent, evaluate, List.lookup_cons,
    distinct, flagAt]
  cases present <;> rfl

private theorem selected_eval {name : String} {bs : List Nat}
    (distinct : (name == guardName 43) = Bool.false)
    (active : evaluate ctx env missing = some (.bool Bool.true))
    (keyAt : evaluate ctx env (.ref name) = some (.bytes 32 bs)) :
    evaluate ctx env (selectedKey name) = some (.bytes 32 bs) := by
  rw [evaluate] at keyAt
  simp [selectedKey, evaluate, active, List.lookup_cons, distinct, keyAt]
  rfl

theorem evaluate_prepare
    (modulus : ctx.modulus = Field.modulus)
    (fromKey : evaluate ctx env (.ref "fromAddress") = some (.bytes 32 owner))
    (spenderKey : evaluate ctx env (.ref "spenderId") = some (.bytes 32 spender))
    (flagAt : evaluate ctx env (.ref "spendEpochPresent") = some (.bool present)) :
    evaluateOperations ctx env schedule = some (prepare owner spender present) := by
  have activity := guard_eval flagAt
  have zeroAt : evaluate ctx env (.uint (2 ^ 64 - 1) 0) = some (.uint (2 ^ 64 - 1) 0) := by
    rw [evaluate, modulus]
    rfl
  cases present with
  | «true» =>
    simp [schedule, plain, evaluateOperations, evaluateScheduled, activity, instantiate,
      key, fromKey, spenderKey, flagAt, aligned, prepare, probe]
  | «false» =>
    have a := selected_eval (by decide) activity fromKey
    have b := selected_eval (by decide) activity spenderKey
    simp [schedule, plain, evaluateOperations, evaluateScheduled, activity, instantiate,
      key, fromKey, spenderKey, flagAt, aligned, prepare, probe, create, a, b, zeroAt]

/-- The membership read is checked before creation. A first spend must
claim one. Later spends must claim the prior value plus one. -/
theorem checked {prior : Option Nat} {hash : Hash} {w : Assignment}
    {streams : InputStreams} {observed : List (List Scalar)}
    (sat : CircuitSatisfies hash SpendEpoch.fragment streams w observed)
    (modulus : ctx.modulus = Field.modulus)
    (fromKey : evaluate ctx env (.ref "fromAddress") = some (.bytes 32 owner))
    (spenderKey : evaluate ctx env (.ref "spenderId") = some (.bytes 32 spender))
    (flagAt : evaluate ctx env (.ref "spendEpochPresent") = some (.bool prior.isSome))
    (readAt : evaluate ctx env (.ref "actualSpendEpoch") =
      some (.uint (2 ^ 64 - 1) (w SpendEpoch.actual).val))
    (root : xs[8]? = some (.map owners))
    (outer : owners.lookup owner = some (.map spenders))
    (stored : spenders.lookup spender = prior.map epochCell) (reads : List Cell) :
    ∃ setup steps ys parents entries,
      evaluateOperations ctx env schedule = some setup ∧
      evaluateOperations ctx env SpendEpoch.schedule = some steps ∧
      PairFrame.Holds xs ys owner spender ∧
      ys[8]? = some (.map parents) ∧ parents.lookup owner = some (.map entries) ∧
      entries.lookup spender = some (epochCell (prior.getD 0)) ∧
      (setup ++ steps).foldlM applyOp (start xs reads) =
        if prior.getD 0 + 1 = (w SpendEpoch.requested).val then
          some (start (SpendEpoch.advance ys parents entries owner spender (prior.getD 0 + 1))
            ((reads ++ [bitCell prior.isSome]) ++ [.u64 (prior.getD 0 + 1)]))
        else none := by
  obtain ⟨ys, parents, entries, ready, nextRoot, nextOwner, nextValue, frame⟩ :=
    prepared root outer stored reads
  refine ⟨_, _, ys, parents, entries, evaluate_prepare modulus fromKey spenderKey flagAt,
    SpendEpoch.evaluate_ops fromKey spenderKey readAt, frame, nextRoot, nextOwner, nextValue, ?_⟩
  rw [List.foldlM_append, ready, Option.bind_eq_bind, Option.bind_some,
    SpendEpoch.run nextRoot nextOwner nextValue, (SpendEpoch.epochs sat).1]
  have bound := (SpendEpoch.epochs sat).2.1
  split <;> split <;> first | rfl | omega

def checkPlan (ops : Array Lean.Json) : Except String Unit := do
  unless ops.size == 93 do throw "unexpected burnFrom size"
  let decoded ← (ops.extract 68 77).toList.mapM decodeOperation
  unless decoded == schedule do throw "burnFrom spend epoch initialization differs"

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR"
    | throw (IO.userError "provide fresh token artifacts via the transfer replay")
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.impact.json"
  let impact ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let plan ← IO.ofExcept (NativeRelationJson.arrayField impact "operations")
  IO.ofExcept (checkPlan plan)
  let reject := fun (i : Nat) (op : Lean.Json) => do
    if (checkPlan (plan.set! i op)).isOk then
      throw (IO.userError s!"accepted modified epoch initialization at {i}")
  reject 69 (plan[69]!.setObjVal! "slot" (Lean.toJson 7))
  reject 72 (plan[72]!.setObjVal! "alignment" (.str "field"))
  let push ← IO.ofExcept (plan[75]!.getObjVal? "operation")
  let value ← IO.ofExcept (push.getObjVal? "expression")
  reject 75 (plan[75]!.setObjVal! "operation"
    (push.setObjVal! "expression" (value.setObjVal! "value" (.str "1"))))
  reject 76 (plan[76]!.setObjVal! "guard"
    (Lean.Json.mkObj [("tag", .str "bool"), ("value", .bool Bool.true)]))

end OpenZeppelinPort.ConfidentialTokenBurnFrom.EpochInit
