import Noctium.Backend.Impact.Plan

namespace Noctium.Backend.Impact

/-- Most entries that Compact puts in one Array of the root. -/
def rootSegmentLength : Nat := 15

/-- Most fields of a contract, in three levels of segments. The hosts have the same limit. -/
def maxRootFields : Nat := rootSegmentLength ^ 3

/-- The path of declaration `slot` in a root of `total` declarations. Up to fifteen
fields share one Array. A larger root groups them in segments of fifteen, with the
remainder in the first segment, and groups the segments in the same way. -/
def rootPath (total slot : Nat) : List Nat :=
  if _small : total ≤ rootSegmentLength then [slot]
  else
    let remainder := total % rootSegmentLength
    let first := if remainder = 0 then rootSegmentLength else remainder
    let (segment, index) := if slot < first then (0, slot)
      else ((slot - first) / rootSegmentLength + 1, (slot - first) % rootSegmentLength)
    rootPath ((total + rootSegmentLength - 1) / rootSegmentLength) segment ++ [index]
termination_by total
decreasing_by simp only [rootSegmentLength] at *; omega

theorem rootPath_flat {total : Nat} (small : total ≤ rootSegmentLength) (slot : Nat) :
    rootPath total slot = [slot] := by
  rw [rootPath]
  simp only [small, dite_true]

/-- Most keys below the first index of one path. The longest group, a historic Merkle
tree insertion, adds three levels, and one opcode takes fifteen. -/
private def maxNestedKeys : Nat := 12

/-- Place an operation of a plan, which names a field by its declaration, in the nested
root. A root key pushed for a later insertion is handled in `nestOperations`. -/
private def Op.nestRoot (total : Nat) (operation : Op) : Except String Op := do
  let place (slot : Nat) (keys : List Aligned) : Except String (Nat × List Aligned) := do
    let first :: rest := rootPath total slot | throw "a root path has no key"
    let keys := rest.map slotKey ++ keys
    if keys.length > maxNestedKeys then
      throw s!"a state path in a root with {total} fields has {keys.length + 1} keys; \
        the limit is {maxNestedKeys + 1}"
    pure (first, keys)
  let depth := (rootPath total 0).length - 1
  match operation with
  | .index slot pushPath => do
    let (slot, keys) ← place slot []
    pure (.indexPath slot pushPath keys)
  | .mapIndex slot key => do
    let (slot, keys) ← place slot [key]
    pure (.indexPath slot false keys)
  | .indexRecordPath slot schema values keys => do
    let (slot, keys) ← place slot keys
    pure (.indexRecordPath slot schema values keys)
  | .indexPath slot pushPath keys => do
    let (slot, keys) ← place slot keys
    pure (.indexPath slot pushPath keys)
  | .insert levels => do
    if levels + depth > 15 then
      throw s!"an insertion in a root with {total} fields spans {levels + depth} levels; \
        the limit is 15"
    pure (.insert (levels + depth))
  | .listLength slot keys value => do
    let (slot, keys) ← place slot keys
    pure (.listLength slot keys value)
  | .mapSize slot keys value => do
    let (slot, keys) ← place slot keys
    pure (.mapSize slot keys value)
  | .mapIsEmpty slot keys destination => do
    let (slot, keys) ← place slot keys
    pure (.mapIsEmpty slot keys destination)
  | .numberedInsert slot keys key advance => do
    let (slot, keys) ← place slot keys
    pure (.numberedInsert slot keys key advance)
  | .counterBound slot keys bound threshold => do
    let (slot, keys) ← place slot keys
    pure (.counterBound slot keys bound threshold)
  | .counterLessThan slot keys threshold destination => do
    let (slot, keys) ← place slot keys
    pure (.counterLessThan slot keys threshold destination)
  | .merkleTreeIsFull slot size destination => do
    let (slot, keys) ← place slot []
    pure (.merkleTreeIsFullAt slot size keys destination)
  | .merkleTreeCheckRoot slot size expected destination => do
    let (slot, keys) ← place slot []
    pure (.merkleTreeCheckRootAt slot size false keys expected destination)
  | .merkleTreeInsertHash slot size hash => do
    let (slot, keys) ← place slot []
    pure (.merkleTreeInsertHashAt slot size false keys hash)
  | .merkleTreeInsertHashIndex slot size hash position => do
    let (slot, keys) ← place slot []
    pure (.merkleTreeInsertHashIndexAt slot size false keys hash position)
  | .merkleTreeReset slot size => do
    let (slot, keys) ← place slot []
    pure (.merkleTreeResetAt slot size false keys)
  | .historicMerkleTreeCheckRoot slot size expected destination => do
    let (slot, keys) ← place slot []
    pure (.merkleTreeCheckRootAt slot size true keys expected destination)
  | .historicMerkleTreeInsertHash slot size hash => do
    let (slot, keys) ← place slot []
    pure (.merkleTreeInsertHashAt slot size true keys hash)
  | .historicMerkleTreeInsertHashIndex slot size hash position => do
    let (slot, keys) ← place slot []
    pure (.merkleTreeInsertHashIndexAt slot size true keys hash position)
  | .historicMerkleTreeReset slot size => do
    let (slot, keys) ← place slot []
    pure (.merkleTreeResetAt slot size true keys)
  | .merkleTreeResetHistory slot size => do
    let (slot, keys) ← place slot []
    pure (.merkleTreeResetHistoryAt slot size keys)
  | .merkleTreeIsFullAt slot size keys destination => do
    let (slot, keys) ← place slot keys
    pure (.merkleTreeIsFullAt slot size keys destination)
  | .merkleTreeCheckRootAt slot size historic keys expected destination => do
    let (slot, keys) ← place slot keys
    pure (.merkleTreeCheckRootAt slot size historic keys expected destination)
  | .merkleTreeInsertHashAt slot size historic keys hash => do
    let (slot, keys) ← place slot keys
    pure (.merkleTreeInsertHashAt slot size historic keys hash)
  | .merkleTreeInsertHashIndexAt slot size historic keys hash position => do
    let (slot, keys) ← place slot keys
    pure (.merkleTreeInsertHashIndexAt slot size historic keys hash position)
  | .merkleTreeResetAt slot size historic keys emptyHistory => do
    let (slot, keys) ← place slot keys
    pure (.merkleTreeResetAt slot size historic keys emptyHistory)
  | .merkleTreeResetHistoryAt slot size keys => do
    let (slot, keys) ← place slot keys
    pure (.merkleTreeResetHistoryAt slot size keys)
  | .listHead slot keys schema values => do
    let (slot, keys) ← place slot keys
    pure (.listHead slot keys schema values)
  | .listPushFront slot keys schema values => do
    let (slot, keys) ← place slot keys
    pure (.listPushFront slot keys schema values)
  | .listPopFront slot keys => do
    let (slot, keys) ← place slot keys
    pure (.listPopFront slot keys)
  | .listReset slot keys => do
    let (slot, keys) ← place slot keys
    pure (.listReset slot keys)
  | .mapRemove slot keys => do
    let (slot, keys) ← place slot keys
    pure (.mapRemove slot keys)
  | .mapRemoveRecord slot schema keys values => do
    let (slot, keys) ← place slot keys
    pure (.mapRemoveRecord slot schema keys values)
  | .dup | .push .. | .newMap | .popeq .. | .pushFields .. | .popeqFields .. | .member
  | .addImmediate .. | .subImmediate .. | .claimContractCall .. | .claimShielded ..
  | .mintShielded .. | .mintUnshielded .. | .incUnshieldedInputs ..
  | .incUnshieldedOutputs .. | .claimUnshieldedCoinSpend .. | .requireContractCaller ..
  | .checkpoint | .readCaller .. | .readContractAddress .. | .readTokenBalance ..
  | .blockTimeCompare .. | .emitEvent .. | .shielded .. => pure operation

/-- Open the parents of a root entry and push its last key. -/
private def nestedRootKey (total slot : Nat) : Except String (List Op) := do
  let first :: rest := rootPath total slot | throw "a root path has no key"
  let some final := rest.getLast? | throw "a nested root path has one key"
  pure [.indexPath first true (rest.dropLast.map slotKey), .push (slotKey final)]

/-- The nested operations of each plan operation. A root write pushes its slot, then a
value or an empty collection, and inserts one level. A change of a root Counter opens its
path and also inserts one level. No other effect does. -/
private def nestOperations (total : Nat) : List Op → Except String (List (List Op))
  | [] => pure []
  | .push (.sized 1 (.native slot)) false :: value :: .insert 1 :: rest => do
    let position ← nestedRootKey total slot
    let write ← [value, .insert 1].mapM (Op.nestRoot total)
    pure (position :: write.map ([·]) ++ (← nestOperations total rest))
  | .push (.sized 1 (.native slot)) false :: tag :: .newMap :: .insert 1 :: rest => do
    let position ← nestedRootKey total slot
    let write ← [tag, .newMap, .insert 1].mapM (Op.nestRoot total)
    pure (position :: write.map ([·]) ++ (← nestOperations total rest))
  | .indexPath slot true [] :: change :: .insert 1 :: rest => do
    let counter ← [.indexPath slot true [], change, .insert 1].mapM (Op.nestRoot total)
    pure (counter.map ([·]) ++ (← nestOperations total rest))
  | .insert 1 :: _ => throw "a root write does not start with its slot"
  | operation :: rest => do
    pure ([← operation.nestRoot total] :: (← nestOperations total rest))

private def expandGuards (operations : List (List Op)) (guards : List (Option (Expr .bool))) :=
  (operations.zip guards).flatMap fun (nested, guard) => nested.map fun _ => guard

private theorem expandGuards_length (operations : List (List Op)) (guards : List (Option (Expr .bool)))
    (same : operations.length = guards.length) :
    (expandGuards operations guards).length = operations.flatten.length := by
  induction operations generalizing guards with
  | nil => simp [expandGuards]
  | cons head tail ih =>
    cases guards with
    | nil => simp at same
    | cons guard rest =>
      have step := ih rest (Nat.succ.inj same)
      simp [expandGuards] at step ⊢
      exact step

private def Plan.placeRoot (total : Nat) (plan : Plan) : Except String Plan :=
  if ¬plan.Aligned then .error "native activity guard schedule length mismatch"
  else if total ≤ rootSegmentLength then pure plan
  else if total > maxRootFields then
    throw s!"a contract has {total} ledger fields; the limit is {maxRootFields}"
  else do
    let operations ← nestOperations total plan.operations
    if operations.length = plan.operations.length then
      let activityGuards := if plan.activityGuards.isEmpty then []
        else expandGuards operations plan.activityGuards
      pure {plan with operations := operations.flatten, activityGuards}
    else throw "nested operation schedule length mismatch"

def Plan.nestRoot (total : Nat) (plan : Plan) : Except String Plan := do
  let nested ← plan.placeRoot total
  nested.checkOperands
  pure nested

theorem Plan.nestRoot_checked {total : Nat} {plan nested : Plan}
    (ok : plan.nestRoot total = .ok nested) :
    plan.placeRoot total = .ok nested ∧ nested.checkOperands = .ok () := by
  unfold Plan.nestRoot at ok
  cases h : plan.placeRoot total with
  | error => simp [h, bind, Except.bind] at ok
  | ok placed =>
    cases v : placed.checkOperands with
    | error => simp [h, v, bind, Except.bind] at ok
    | ok result =>
      cases result
      simp [h, v, bind, Except.bind, pure, Except.pure] at ok
      subst nested
      exact ⟨rfl, v⟩

theorem Plan.nestRoot_aligned {total : Nat} {plan nested : Plan}
    (ok : plan.nestRoot total = .ok nested) : nested.Aligned := by
  have ok := (Plan.nestRoot_checked ok).1
  unfold Plan.placeRoot at ok
  split at ok
  · cases ok
  rename_i valid
  have aligned := Classical.byContradiction valid
  split at ok
  · cases ok
    exact aligned
  split at ok
  · cases ok
  cases h : nestOperations total plan.operations with
  | error message => simp [h, bind, Except.bind] at ok
  | ok operations =>
    simp only [h, bind, Except.bind] at ok
    split at ok
    case isFalse => cases ok
    rename_i count
    cases ok
    by_cases empty : plan.activityGuards.isEmpty = Bool.true
    · exact Or.inl (by simp only [ite_eq_left empty, List.isEmpty_nil])
    · right
      simp only [ite_eq_right empty]
      exact expandGuards_length operations plan.activityGuards
        (count.trans (aligned.resolve_left empty).symm)

theorem Plan.nestRoot_flat {total : Nat} (small : total ≤ rootSegmentLength) (plan : Plan)
    (aligned : plan.Aligned) (checked : plan.checkOperands = .ok ()) :
    plan.nestRoot total = .ok plan := by
  simp [Plan.nestRoot, Plan.placeRoot, aligned, small, bind, Except.bind, pure, Except.pure, checked]

end Noctium.Backend.Impact
