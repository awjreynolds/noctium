import proofs.ConfidentialTokenBurnFromEpochGroups

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.EpochOwner

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactPlan (Scheduled Term plain decodeOperation guardName)
open NativeEscrow (Entries start)

def probe (owner : List Nat) (present : _root_.Bool) : List Concrete :=
  [.scalar .dup, .indexPath 8 Bool.false [], .pushBytes Bool.false owner,
   .scalar .member, .scalar (.popeq (NativeState.boolean present))]

def create (owner : List Nat) : List Concrete :=
  [.indexPath 8 Bool.true [], .pushBytes Bool.false owner,
   .scalar (.push (NativeState.field (scalar 2)) Bool.false), .newMap, .scalar (.insert 2)]

def prepare (owner : List Nat) (present : _root_.Bool) :=
  probe owner present ++ if present then [] else create owner

variable {xs : Ledger} {owners : Entries} {owner : List Nat}

private theorem slot (root : xs[8]? = some (.map owners)) :
    getChild (.array xs) (fieldCell 8) = some (.map owners) := by
  have key : arrayKey (fieldCell 8) = some 8 := by decide
  simp [getChild, key, root]

theorem probe_run (root : xs[8]? = some (.map owners))
    (owner : List Nat) (present : _root_.Bool) (reads : List Cell) :
    (probe owner present).foldlM applyOp (start xs reads) =
      if (owners.lookup owner).isSome = present then
        some (start xs (reads ++ [bitCell present])) else none := by
  cases present <;> cases presentAt : (owners.lookup owner).isSome <;>
    simp [probe, start, applyOp, expand, step, index, slot root, guard, presentAt,
      bitCell] <;> decide

private theorem create_run (root : xs[8]? = some (.map owners))
    (owner : List Nat) (reads : List Cell) :
    (create owner).foldlM applyOp (start xs reads) =
      some (start (xs.set 8 (.map (updateAssoc owner (.map []) owners))) reads) := by
  have bound := (List.getElem?_eq_some_iff.mp root).choose
  have put : setChild (.array xs) (fieldCell 8) (.map (updateAssoc owner (.map []) owners)) =
      some (.array (xs.set 8 (.map (updateAssoc owner (.map []) owners)))) := by
    have key : arrayKey (fieldCell 8) = some 8 := by decide
    simp [setChild, key, guard, bound]
  have tag : Cell.scalar (NativeState.field (scalar 2)) = fieldCell 2 := rfl
  simp [create, start, applyOp, expand, step, index, slot root, insertPath, guard, tag,
    show ∀ es k v, setChild (.map es) (.bytes32 k) v = some (.map (updateAssoc k v es))
      from fun _ _ _ => rfl, put]

/-- An existing map survives intact. Only a missing owner receives an empty
map. Other ledger slots retain their values in both branches. -/
theorem prepared {prior : Option Entries} (spender : List Nat)
    (root : xs[8]? = some (.map owners))
    (stored : owners.lookup owner = prior.map Node.map) (reads : List Cell) :
    ∃ ys parents,
      (prepare owner prior.isSome).foldlM applyOp (start xs reads) =
        some (start ys (reads ++ [bitCell prior.isSome])) ∧
      ys[8]? = some (.map parents) ∧ parents.lookup owner = some (.map (prior.getD [])) ∧
      PairFrame.Holds xs ys owner spender := by
  cases prior with
  | some es =>
    refine ⟨xs, owners, ?_, root, stored, PairFrame.refl ..⟩
    simp [prepare, probe_run root, stored]
  | none =>
    let parents := updateAssoc owner (.map []) owners
    refine ⟨xs.set 8 (.map parents), parents, ?_, ?_, ?_, ?_⟩
    · rw [prepare, List.foldlM_append, probe_run root, stored]
      exact create_run root owner _
    · have bound := (List.getElem?_eq_some_iff.mp root).choose
      simp [bound]
    · simp [parents, updateAssoc]
    · exact PairFrame.create root stored spender

def missing := ConfidentialTokenMintImpactPlan.absent "spendEpochOwnerPresent" 23

def selected : Term :=
  .bind (guardName 48) missing (.select (.ref (guardName 48))
    (.ref "fromAddress") (.bytes32 (List.replicate 32 0)))

def schedule : List Scheduled :=
  [plain .dup, plain (.indexPath 8 Bool.false []),
   plain (.push Bool.false .bytes32 (.ref "fromAddress")), plain .member,
   plain (.popeq .bit (.ref "spendEpochOwnerPresent")),
   ⟨some missing, .indexPath 8 Bool.true []⟩,
   ⟨some missing, .push Bool.false .bytes32 selected⟩,
   ⟨some missing, .push Bool.false .field (.field 2)⟩,
   ⟨some missing, .newMap⟩, ⟨some missing, .insert 2⟩]

theorem evaluate_prepare {ctx : EvalContext} {env : EvalEnv} {present : _root_.Bool}
    (modulus : ctx.modulus = Field.modulus)
    (fromKey : evaluate ctx env (.ref "fromAddress") = some (.bytes 32 owner))
    (flagAt : evaluate ctx env (.ref "spendEpochOwnerPresent") = some (.bool present)) :
    evaluateOperations ctx env schedule = some (prepare owner present) := by
  have activity : evaluate ctx env missing = some (.bool (!present)) := by
    have distinct : ("spendEpochOwnerPresent" == guardName 23) = Bool.false := by decide
    rw [evaluate] at flagAt
    simp [missing, ConfidentialTokenMintImpactPlan.absent, evaluate, List.lookup_cons,
      distinct, flagAt]
    cases present <;> rfl
  cases present with
  | «true» =>
    simp [schedule, plain, evaluateOperations, evaluateScheduled, activity, instantiate,
      fromKey, flagAt, aligned, prepare, probe]
  | «false» =>
    have tag : evaluate ctx env (.field 2) = some (.native 2) := by
      rw [evaluate, modulus]
      rfl
    have selectedAt : evaluate ctx env selected = some (.bytes 32 owner) := by
      have distinct : ("fromAddress" == guardName 48) = Bool.false := by decide
      rw [evaluate] at fromKey
      simp [selected, evaluate, activity, List.lookup_cons, distinct, fromKey]
      rfl
    simp [schedule, plain, evaluateOperations, evaluateScheduled, activity, instantiate,
      fromKey, flagAt, aligned, prepare, probe, create, selectedAt, tag]

def checkPlan (ops : Array Lean.Json) : Except String Unit := do
  unless ops.size == 93 do throw "unexpected burnFrom size"
  let decoded ← (ops.extract 58 68).toList.mapM decodeOperation
  unless decoded == schedule do throw "burnFrom owner counter initialization differs"

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR"
    | throw (IO.userError "provide fresh token artifacts via the transfer replay")
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.impact.json"
  let impact ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let plan ← IO.ofExcept (NativeRelationJson.arrayField impact "operations")
  IO.ofExcept (checkPlan plan)
  let reject := fun (i : Nat) (op : Lean.Json) => do
    if (checkPlan (plan.set! i op)).isOk then
      throw (IO.userError s!"accepted modified owner setup at {i}")
  reject 59 (plan[59]!.setObjVal! "slot" (Lean.toJson 7))
  let push ← IO.ofExcept (plan[65]!.getObjVal? "operation")
  let tag ← IO.ofExcept (push.getObjVal? "expression")
  reject 65 (plan[65]!.setObjVal! "operation"
    (push.setObjVal! "expression" (tag.setObjVal! "value" (.str "3"))))
  let newOp ← IO.ofExcept (plan[66]!.getObjVal? "operation")
  reject 66 (plan[66]!.setObjVal! "operation" (newOp.setObjVal! "op" (.str "dup")))
  reject 66 (plan[66]!.setObjVal! "operation" (newOp.setObjVal! "n" (Lean.toJson 2)))
  reject 67 (plan[67]!.setObjVal! "guard"
    (Lean.Json.mkObj [("tag", .str "bool"), ("value", .bool Bool.true)]))

end OpenZeppelinPort.ConfidentialTokenBurnFrom.EpochOwner
