import proofs.ConfidentialTokenNativeLedger

/-! Each group of plan instructions performs one access to the encoded ledger. The
machine starts and ends with the ledger alone on its stack. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactExecution (Concrete)
open ConfidentialTokenMintImpactPlan (RecordKind)
open ConfidentialTokenBurnFrom.NativeEscrow (start)

abbrev Action := Machine → Option Machine

def performs (actions : List Action) (m : Machine) : Option Machine :=
  actions.foldlM (fun m act => act m) m

def op (c : Concrete) : Action := fun m => applyOp m c

variable {xs : Ledger} {reads : List Cell} {rest : Stack} {node : Node} {i : Nat}

private theorem arrayKey_slot (small : i < 256) : arrayKey (slotCell i) = some i := by
  have : (scalar i).val = i := scalar_no_wrap i (Nat.lt_trans small (by decide))
  simp [arrayKey, slotCell, NativeState.slotKey, NativeState.sized, this, small]

private theorem get_slot (small : i < 256) : getChild (.array xs) (slotCell i) = xs[i]? := by
  rw [getChild, arrayKey_slot small]
  rfl

private theorem set_slot {value : Node} (small : i < 256) (inside : i < xs.length) :
    setChild (.array xs) (slotCell i) value = some (.array (xs.set i value)) := by
  rw [setChild, arrayKey_slot small]
  simp [guard, inside]

private theorem index_get (ks : List (List Nat)) (s : _root_.Bool) :
    index Bool.false (ks.map Cell.bytes32) (⟨s, node⟩ :: rest) =
      (getPath node ks).map fun child => ⟨s, child⟩ :: rest := by
  induction ks generalizing node with
  | nil => rfl
  | cons k ks ih =>
    cases node <;> try rfl
    rename_i entries
    change (entries.lookup k).bind (fun child =>
      index Bool.false (ks.map Cell.bytes32) (⟨s, child⟩ :: rest)) =
      ((entries.lookup k).bind (getPath · ks)).map _
    cases entries.lookup k <;> first | rfl | exact ih

/-- A saved path rebuilds the root around any new value at its end. -/
private theorem index_set (ks : List (List Nat)) :
    match index Bool.true (ks.map Cell.bytes32) (⟨Bool.true, node⟩ :: rest) with
    | some stack => ∃ child tail, stack = ⟨Bool.true, child⟩ :: tail ∧
        getPath node ks = some child ∧ ∀ (value : Node) (more : Nat), ∃ next,
          setPath node ks value = some next ∧
          insertPath (ks.length + more) (⟨Bool.true, value⟩ :: tail) =
            insertPath more (⟨Bool.true, next⟩ :: rest)
    | none => getPath node ks = none := by
  induction ks generalizing node rest with
  | nil =>
    exact ⟨node, rest, rfl, rfl, fun value more => ⟨value, by cases node <;> rfl, by
      rw [List.length_nil, Nat.zero_add]⟩⟩
  | cons k ks ih =>
    cases node <;> try exact rfl
    rename_i entries
    have shape : index Bool.true ((k :: ks).map Cell.bytes32) (⟨Bool.true, .map entries⟩ :: rest) =
        (entries.lookup k).bind fun child => index Bool.true (ks.map Cell.bytes32)
          (⟨Bool.true, child⟩ :: ⟨Bool.false, .cell (.bytes32 k)⟩ ::
            ⟨Bool.true, .map entries⟩ :: rest) := rfl
    have get : getPath (.map entries) (k :: ks) = (entries.lookup k).bind (getPath · ks) := rfl
    rw [shape, get]
    cases found : entries.lookup k with
    | none => exact rfl
    | some child =>
      simp only [Option.bind_some]
      have below := ih (node := child)
        (rest := ⟨Bool.false, .cell (.bytes32 k)⟩ :: ⟨Bool.true, .map entries⟩ :: rest)
      split at below
      · rename_i stack eq
        obtain ⟨inner, tail, rfl, at_, build⟩ := below
        refine ⟨inner, tail, rfl, at_, fun value more => ?_⟩
        obtain ⟨next, set_, ran⟩ := build value (more + 1)
        refine ⟨.map (updateAssoc k next entries), ?_, ?_⟩
        · rw [setPath, found]
          simp only [Option.bind_some, set_, Option.map_some]
          cases ks with
          | nil => cases child <;> cases set_ <;> rfl
          | cons => rfl
        · rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1 more, ran]
          rfl
      · rename_i eq
        exact below

private theorem set_snoc (ks : List (List Nat)) (k : List Nat) (value : Node) :
    setPath node (ks ++ [k]) value = (getPath node ks).bind fun parent => match parent with
      | .map entries => setPath node ks (.map (updateAssoc k value entries))
      | _ => none := by
  induction ks generalizing node with
  | nil => cases node <;> rfl
  | cons k' ks ih =>
    cases node <;> try rfl
    rename_i entries
    rw [List.cons_append, setPath]
    simp only [List.isEmpty_iff, List.append_eq_nil_iff, and_false, ite_false,
      reduceCtorEq]
    change _ = ((entries.lookup k').bind (getPath · ks)).bind _
    cases found : entries.lookup k' with
    | none => rfl
    | some child =>
      simp only [Option.bind_some, ih]
      cases at_ : getPath child ks with
      | none => rfl
      | some parent =>
        simp only [Option.bind_some]
        cases parent <;> try rfl
        simp only [setPath, found, Option.bind_some]
        cases ks with
        | nil => cases child <;> rfl
        | cons => rfl

private theorem drop_snoc (ks : List (List Nat)) (k : List Nat) :
    dropPath node (ks ++ [k]) = (getPath node ks).bind fun parent => match parent with
      | .map entries => setPath node ks (.map (entries.filter fun pair => pair.1 != k))
      | _ => none := by
  induction ks generalizing node with
  | nil => cases node <;> rfl
  | cons k' ks ih =>
    cases node <;> try (cases ks <;> rfl)
    rename_i entries
    have shape : dropPath (.map entries) (k' :: ks ++ [k]) = (entries.lookup k').bind fun child =>
        (dropPath child (ks ++ [k])).map fun next => .map (updateAssoc k' next entries) := by
      cases ks <;> rfl
    rw [shape]
    change _ = ((entries.lookup k').bind (getPath · ks)).bind _
    cases found : entries.lookup k' with
    | none => rfl
    | some child =>
      simp only [Option.bind_some, ih]
      cases at_ : getPath child ks with
      | none => rfl
      | some parent =>
        simp only [Option.bind_some]
        cases parent <;> try rfl
        simp only [setPath, found, Option.bind_some]
        cases ks with
        | nil => cases child <;> rfl
        | cons => rfl

/-- Replace one slot by the result of a path operation on its node. -/
def update (xs : Ledger) (i : Nat) (f : Node → Option Node) : Option Ledger :=
  (xs[i]?).bind fun node => (f node).map (xs.set i ·)

private theorem in_range {node : Node} (found : xs[i]? = some node) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp found).1

private theorem path_step (save : _root_.Bool) (ks : List (List Nat)) (m : Machine) :
    op (.indexPath i save ks) m =
      (index save (slotCell i :: ks.map Cell.bytes32) m.stack).map fun s =>
        { m with stack := s } := by
  change ([Opcode.idx save _].foldlM step m) = _
  simp only [List.foldlM_cons, List.foldlM_nil, step]
  cases index save (slotCell i :: ks.map Cell.bytes32) m.stack <;> rfl

theorem single (m : Machine) (c : Opcode) : [c].foldlM step m = step m c := by
  simp only [List.foldlM_cons, List.foldlM_nil]
  cases step m c <;> rfl

theorem op_popeq (m : Machine) (c : NativeState.Cell) :
    op (.scalar (.popeq c)) m = step m (.popeq (.scalar c)) := single m _

private theorem op_member (m : Machine) : op (.scalar .member) m = step m .hasKey := single m _

private theorem op_insert (m : Machine) (n : Nat) :
    op (.scalar (.insert n)) m = step m (.ins n) := single m _

private theorem op_add (m : Machine) (n : Nat) :
    op (.addImmediate n) m = step m (.addi n) := single m _

/-- Duplicate the ledger, follow a path and compare the value there. -/
theorem read_run (small : i < 256) (ks : List (List Nat)) (want : Cell) (pop : Concrete)
    (popped : ∀ m, op pop m = step m (.popeq want)) :
    performs [op (.scalar .dup), op (.indexPath i Bool.false ks), op pop] (start xs reads) =
      match (xs[i]?).bind (getPath · ks) with
      | some (.cell got) => if got = want then some (start xs (reads ++ [want])) else none
      | _ => none := by
  have first : op (.scalar .dup) (start xs reads) = some
      { start xs reads with stack := ⟨Bool.true, .array xs⟩ :: (start xs reads).stack } := rfl
  have second : op (.indexPath i Bool.false ks)
      { start xs reads with stack := ⟨Bool.true, .array xs⟩ :: (start xs reads).stack } =
      ((xs[i]?).bind (getPath · ks)).map fun child =>
        { start xs reads with stack := ⟨Bool.true, child⟩ :: (start xs reads).stack } := by
    rw [path_step, index, get_slot small]
    cases xs[i]? <;> try rfl
    simp only [Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false, index_get]
    cases getPath _ ks <;> rfl
  simp only [performs, List.foldlM_cons, List.foldlM_nil, first, second, Option.bind_eq_bind,
    Option.bind_some]
  cases (xs[i]?).bind (getPath · ks) with
  | none => rfl
  | some child =>
    simp only [Option.map_some, Option.bind_some, popped]
    cases child <;> try rfl
    rename_i got
    by_cases same : got = want <;> simp [step, same, guard, start]

/-- Test for a key in the map at the end of a path. -/
theorem member_run (small : i < 256) (parents : List (List Nat)) (key : List Nat)
    (present : _root_.Bool) :
    performs [op (.scalar .dup), op (.indexPath i Bool.false parents),
      op (.pushBytes Bool.false key), op (.scalar .member),
      op (.scalar (.popeq (NativeState.boolean present)))] (start xs reads) =
      match (xs[i]?).bind (getPath · parents) with
      | some (.map entries) => if (entries.lookup key).isSome = present then
          some (start xs (reads ++ [bitCell present])) else none
      | _ => none := by
  have first : op (.scalar .dup) (start xs reads) = some
      { start xs reads with stack := ⟨Bool.true, .array xs⟩ :: (start xs reads).stack } := rfl
  have second : op (.indexPath i Bool.false parents)
      { start xs reads with stack := ⟨Bool.true, .array xs⟩ :: (start xs reads).stack } =
      ((xs[i]?).bind (getPath · parents)).map fun child =>
        { start xs reads with stack := ⟨Bool.true, child⟩ :: (start xs reads).stack } := by
    rw [path_step, index, get_slot small]
    cases xs[i]? <;> try rfl
    simp only [Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false, index_get]
    cases getPath _ parents <;> rfl
  simp only [performs, List.foldlM_cons, List.foldlM_nil, first, second, Option.bind_eq_bind,
    Option.bind_some]
  cases (xs[i]?).bind (getPath · parents) with
  | none => rfl
  | some child =>
    simp only [Option.map_some, Option.bind_some]
    cases child <;> try rfl
    rename_i entries
    have pushed (stack : Stack) (reads : List Cell) :
        op (.pushBytes Bool.false key) ⟨stack, reads⟩ = some
          ⟨⟨Bool.false, .cell (.bytes32 key)⟩ :: stack, reads⟩ := rfl
    have tested (stack : Stack) (reads : List Cell) : op (.scalar .member)
        ⟨⟨Bool.false, .cell (.bytes32 key)⟩ :: ⟨Bool.true, .map entries⟩ :: stack, reads⟩ =
        some ⟨⟨Bool.true, .cell (bitCell (entries.lookup key).isSome)⟩ :: stack, reads⟩ := rfl
    simp only [pushed, tested, Option.bind_some, op_popeq]
    by_cases same : (entries.lookup key).isSome = present
    · subst same
      simp [step, guard, start, bitCell]
    · simp only [same, ite_false]
      have ne : bitCell (entries.lookup key).isSome ≠ .scalar (NativeState.boolean present) := by
        cases h : (entries.lookup key).isSome <;> cases present <;>
          simp_all [bitCell, NativeState.boolean] <;> decide
      simp [step, guard, ne]

/-- Open a slot, change the value at the end of a path and close the slot again. -/
private theorem open_run (small : i < 256) (ks : List (List Nat)) :
    match op (.indexPath i Bool.true ks) (start xs reads) with
    | some m => ∃ node child tail, xs[i]? = some node ∧ getPath node ks = some child ∧
        m = ⟨⟨Bool.true, child⟩ :: tail, reads⟩ ∧ ∀ value, ∃ next,
          setPath node ks value = some next ∧
          insertPath (ks.length + 1) (⟨Bool.true, value⟩ :: tail) =
            some (start (xs.set i next) reads).stack
    | none => (xs[i]?).bind (getPath · ks) = none := by
  have shape : op (.indexPath i Bool.true ks) (start xs reads) = (xs[i]?).bind fun node =>
      (index Bool.true (ks.map Cell.bytes32) (⟨Bool.true, node⟩ ::
        ⟨Bool.false, .cell (slotCell i)⟩ :: ⟨Bool.true, .array xs⟩ :: [])).map fun s =>
          ⟨s, reads⟩ := by
    rw [path_step]
    change (index Bool.true _ (⟨Bool.true, .array xs⟩ :: [])).map _ = _
    rw [index, get_slot small]
    cases xs[i]? <;> rfl
  rw [shape]
  cases found : xs[i]? with
  | none => exact rfl
  | some node =>
    simp only [Option.bind_some]
    have below := index_set (node := node)
      (rest := [⟨Bool.false, .cell (slotCell i)⟩, ⟨Bool.true, .array xs⟩]) ks
    split at below
    · rename_i stack eq
      obtain ⟨child, tail, rfl, at_, build⟩ := below
      rw [eq]
      refine ⟨node, child, tail, rfl, at_, rfl, fun value => ?_⟩
      obtain ⟨next, set_, ran⟩ := build value 1
      refine ⟨next, set_, ?_⟩
      rw [ran, insertPath, set_slot small (in_range found)]
      rfl
    · rename_i eq
      rw [eq]
      exact below

/-- Replace a scalar slot. -/
theorem cell_run (small : i < 256) (inside : i < xs.length) (c : NativeState.Cell) :
    performs [op (.scalar (.push (NativeState.slotKey i) Bool.false)),
      op (.scalar (.push c Bool.true)), op (.scalar (.insert 1))] (start xs reads) =
        some (start (xs.set i (.cell (.scalar c))) reads) := by
  have first : op (.scalar (.push (NativeState.slotKey i) Bool.false)) (start xs reads) =
      some ⟨⟨Bool.false, .cell (slotCell i)⟩ :: (start xs reads).stack, reads⟩ := rfl
  have second : op (.scalar (.push c Bool.true))
      ⟨⟨Bool.false, .cell (slotCell i)⟩ :: (start xs reads).stack, reads⟩ = some
        ⟨⟨Bool.true, .cell (.scalar c)⟩ :: ⟨Bool.false, .cell (slotCell i)⟩ ::
          (start xs reads).stack, reads⟩ := rfl
  have third : op (.scalar (.insert 1))
      ⟨⟨Bool.true, .cell (.scalar c)⟩ :: ⟨Bool.false, .cell (slotCell i)⟩ ::
        (start xs reads).stack, reads⟩ = some (start (xs.set i (.cell (.scalar c))) reads) := by
    simp only [op_insert, step, start, insertPath, set_slot small inside]
    rfl
  simp only [performs, List.foldlM_cons, List.foldlM_nil, first, second, third,
    Option.bind_eq_bind, Option.bind_some]
  rfl

/-- Write a value under the last key of a path. `make` is any instruction sequence that
pushes the value as a strong item. -/
theorem write_run (small : i < 256) (parents : List (List Nat)) (key : List Nat) (value : Node)
    (make : List Action) (made : ∀ stack, performs make ⟨stack, reads⟩ =
      some ⟨⟨Bool.true, value⟩ :: stack, reads⟩) :
    performs (op (.indexPath i Bool.true parents) :: op (.pushBytes Bool.false key) ::
      make ++ [op (.scalar (.insert (parents.length + 2)))]) (start xs reads) =
      (update xs i (setPath · (parents ++ [key]) value)).map (start · reads) := by
  have opened := open_run (xs := xs) (reads := reads) small parents
  unfold performs at made ⊢
  rw [List.cons_append, List.foldlM_cons]
  split at opened
  · rename_i m eq
    obtain ⟨node, child, tail, found, at_, rfl, build⟩ := opened
    rw [eq]
    simp only [Option.bind_eq_bind, Option.bind_some, List.cons_append, List.foldlM_cons]
    have pushed : op (.pushBytes Bool.false key) ⟨⟨Bool.true, child⟩ :: tail, reads⟩ = some
        ⟨⟨Bool.false, .cell (.bytes32 key)⟩ :: ⟨Bool.true, child⟩ :: tail, reads⟩ := rfl
    rw [pushed, Option.bind_some, List.foldlM_append, made]
    simp only [Option.bind_eq_bind, Option.bind_some, update, found, set_snoc, at_,
      List.foldlM_cons, List.foldlM_nil, op_insert, step, insertPath]
    cases child <;> try rfl
    rename_i entries
    obtain ⟨next, set_, ran⟩ := build (.map (updateAssoc key value entries))
    simp only [setChild, Option.bind_some, Bool.and_self, ran, set_]
    rfl
  · rename_i eq
    rw [eq]
    simp only [update, set_snoc]
    cases found : xs[i]? with
    | none => rfl
    | some node =>
      rw [found] at opened
      simp only [Option.bind_some] at opened ⊢
      rw [opened]
      rfl

theorem remove_run (small : i < 256) (parents : List (List Nat)) (key : List Nat) :
    removeOp (start xs reads) i (parents ++ [key]) =
      (update xs i (dropPath · (parents ++ [key]))).map (start · reads) := by
  have opened := open_run (xs := xs) (reads := reads) small parents
  rw [path_step] at opened
  unfold removeOp
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat,
    Option.bind_eq_bind, Option.bind_some, List.length_append, List.length_singleton]
  cases eq : index Bool.true (slotCell i :: parents.map Cell.bytes32)
      (start xs reads).stack with
  | none =>
    rw [eq] at opened
    simp only [Option.map_none] at opened
    simp only [update, drop_snoc]
    cases found : xs[i]? with
    | none => rfl
    | some node =>
      rw [found] at opened
      simp only [Option.bind_some] at opened ⊢
      rw [opened]
      rfl
  | some stack =>
    rw [eq] at opened
    simp only [Option.map_some] at opened
    obtain ⟨node, child, tail, found, at_, same, build⟩ := opened
    cases same
    simp only [Option.bind_some, update, found, drop_snoc, at_]
    cases child <;> try rfl
    rename_i entries
    obtain ⟨next, set_, ran⟩ := build (.map (entries.filter fun pair => pair.1 != key))
    simp only [removeKey, Option.bind_some, ran, set_]
    rfl

/-- Increase the counter at the end of a path. -/
theorem add_run (small : i < 256) (ks : List (List Nat)) (amount : Nat) :
    performs [op (.indexPath i Bool.true ks), op (.addImmediate amount),
      op (.scalar (.insert (ks.length + 1)))] (start xs reads) =
      match (xs[i]?).bind (getPath · ks) with
      | some (.cell (.u64 n)) => if amount < 2 ^ 32 ∧ n + amount < 2 ^ 64 then
          (update xs i (setPath · ks (.cell (.u64 (n + amount))))).map (start · reads) else none
      | _ => none := by
  have opened := open_run (xs := xs) (reads := reads) small ks
  unfold performs
  rw [List.foldlM_cons]
  split at opened
  · rename_i m eq
    obtain ⟨node, child, tail, found, at_, rfl, build⟩ := opened
    rw [eq]
    simp only [Option.bind_eq_bind, Option.bind_some, found, at_, List.foldlM_cons,
      List.foldlM_nil]
    cases child <;> try rfl
    rename_i value
    cases value <;> try rfl
    rename_i n
    by_cases fits : amount < 2 ^ 32 ∧ n + amount < 2 ^ 64
    · have added : op (.addImmediate amount) ⟨⟨Bool.true, .cell (.u64 n)⟩ :: tail, reads⟩ =
          some ⟨⟨Bool.true, .cell (.u64 (n + amount))⟩ :: tail, reads⟩ := by
        simp only [op_add, step, guard, fits, and_self, ite_true]
        rfl
      obtain ⟨next, set_, ran⟩ := build (.cell (.u64 (n + amount)))
      simp only [added, Option.bind_some, update, found, set_, fits]
      simp only [op_insert, step, ran]
      rfl
    · have added : op (.addImmediate amount) ⟨⟨Bool.true, .cell (.u64 n)⟩ :: tail, reads⟩ =
          none := by
        simp only [op_add, step, guard, fits, ite_false]
        rfl
      simp only [added, fits, ite_false]
      rfl
  · rename_i eq
    rw [eq]
    simp only [opened]
    rfl

/-- Replace the list under one key by an empty list. -/
theorem list_reset_run (small : i < 256) (key : List Nat) :
    op (.listReset i [key]) (start xs reads) =
      (update xs i (setPath · [key] emptyList)).map (start · reads) := by
  rw [← List.nil_append [key], ← write_run small [] key emptyList
    [fun m => step m (.push Bool.true emptyList)] fun _ => rfl]
  simp only [performs, op, applyOp, expand, List.nil_append, List.cons_append, List.foldlM_cons,
    List.foldlM_nil, List.map_nil, Option.bind_eq_bind, Option.bind_some, bind_pure]
  rfl

private theorem child_path (node : Node) (key : List Nat) :
    getChild node (.bytes32 key) = getPath node [key] := by
  cases node <;> try rfl
  rename_i entries
  change entries.lookup key = (entries.lookup key).bind some
  cases entries.lookup key <;> rfl

private theorem list_shape (node : Node) (fields : List Scalar) :
    (∃ head tail n, node = .array [head, tail, .cell (.u64 n)]) ∨
      validMemoNode node = Bool.false ∧ consNode fields node = none := by
  by_cases shape : ∃ head tail n, node = .array [head, tail, .cell (.u64 n)]
  · exact .inl shape
  · refine .inr ⟨?_, ?_⟩
    · unfold validMemoNode
      split <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ shape
    · unfold consNode
      split <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ shape

/-- The instructions between opening the path and storing the new list head. -/
private def consOps (fields : List Scalar) : List Opcode :=
  [.dup, .idx Bool.false [.u8 2], .addi 1,
    .push Bool.true (.array [.cell (.record .memo fields), .null, .null]), .swap,
    .push Bool.false (.cell (.u8 2)), .swap, .ins 1, .swap, .push Bool.false (.cell (.u8 1)), .swap]

private theorem push_expand (key : List Nat) (fields : List Scalar) :
    expand (.listPushFront i [key] .memo fields) =
      some (.idx Bool.true [slotCell i, .bytes32 key] :: (consOps fields ++ [.ins 3])) := rfl

private theorem cons_run (fields : List Scalar) (head tail : Node) (n : Nat) (rest : Stack) :
    (consOps fields).foldlM step ⟨⟨Bool.true, .array [head, tail, .cell (.u64 n)]⟩ :: rest, reads⟩ =
      if n + 1 < 2 ^ 64 then some ⟨⟨Bool.true, .array [head, tail, .cell (.u64 n)]⟩ ::
        ⟨Bool.false, .cell (.u8 1)⟩ ::
        ⟨Bool.true, .array [.cell (.record .memo fields), .null, .cell (.u64 (n + 1))]⟩ :: rest,
        reads⟩ else none := by
  have added (stack : Stack) : step ⟨⟨Bool.true, .cell (.u64 n)⟩ :: stack, reads⟩ (.addi 1) =
      if n + 1 < 2 ^ 64 then some ⟨⟨Bool.true, .cell (.u64 (n + 1))⟩ :: stack, reads⟩
      else none := by
    by_cases room : n + 1 < 2 ^ 64 <;> simp [step, guard, room]
  change (step ⟨⟨Bool.true, .cell (.u64 n)⟩ ::
    ⟨Bool.true, .array [head, tail, .cell (.u64 n)]⟩ :: rest, reads⟩ (.addi 1)).bind
      (fun m => ((consOps fields).drop 3).foldlM step m) = _
  rw [added]
  split <;> rfl

/-- Extend the list under one key. The host checks the current list first. -/
theorem list_push_run (small : i < 256) (key : List Nat) (fields : List Scalar) :
    op (.listPushFront i [key] .memo fields) (start xs reads) =
      (update xs i fun node => ((getPath node [key]).bind (consNode fields)).bind
        (setPath node [key])).map (start · reads) := by
  have shape : op (.listPushFront i [key] .memo fields) (start xs reads) =
      ((xs[i]?).bind (getPath · [key])).bind fun current =>
        if validMemoNode current && fields.length == RecordKind.memo.fields.length then
          (op (.indexPath i Bool.true [key]) (start xs reads)).bind fun m =>
            ((consOps fields).foldlM step m).bind (step · (.ins 3))
        else none := by
    unfold op applyOp
    simp only [start, get_slot small, child_path]
    cases xs[i]? with
    | none => rfl
    | some node =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases getPath node [key] with
      | none => rfl
      | some current =>
        simp only [Option.bind_some, guard]
        split <;> try rfl
        rw [push_expand, show expand (.indexPath i Bool.true [key]) =
          some [.idx Bool.true [slotCell i, .bytes32 key]] from rfl]
        simp only [pure, Option.bind_some, List.foldlM_cons, List.foldlM_nil, List.foldlM_append,
          Option.bind_eq_bind, Option.bind_assoc]
        congr 1
        funext m
        congr 1
        funext m
        cases step m (.ins 3) <;> rfl
  rw [shape]
  have opened := open_run (xs := xs) (reads := reads) small [key]
  split at opened
  · rename_i m eq
    obtain ⟨node, child, tail, found, at_, rfl, build⟩ := opened
    simp only [eq, found, update, Option.bind_some, at_]
    rcases list_shape child fields with ⟨head, more, n, rfl⟩ | ⟨bad, none_⟩
    · rw [cons_run]
      obtain ⟨next, set_, ran⟩ := build
        (.array [.cell (.record .memo fields), .array [head, more, .cell (.u64 n)],
          .cell (.u64 (n + 1))])
      have closed : step ⟨⟨Bool.true, .array [head, more, .cell (.u64 n)]⟩ ::
          ⟨Bool.false, .cell (.u8 1)⟩ ::
          ⟨Bool.true, .array [.cell (.record .memo fields), .null, .cell (.u64 (n + 1))]⟩ :: tail,
          reads⟩ (.ins 3) = some (start (xs.set i next) reads) := by
        change (insertPath 2 (⟨Bool.true, .array [.cell (.record .memo fields),
          .array [head, more, .cell (.u64 n)], .cell (.u64 (n + 1))]⟩ :: tail)).bind _ = _
        rw [show 2 = [key].length + 1 from rfl, ran]
        rfl
      by_cases room : n + 1 < 2 ^ 64 <;>
        by_cases valid : validMemoNode (.array [head, more, .cell (.u64 n)]) = Bool.true <;>
        by_cases size : fields.length = RecordKind.memo.fields.length <;>
        simp [room, valid, size, consNode, guard, closed, set_] <;> rfl
    · simp [bad, none_]
  · rename_i eq
    simp only [update]
    cases found : xs[i]? with
    | none => rfl
    | some node =>
      rw [found] at opened
      simp only [Option.bind_some] at opened ⊢
      rw [opened]
      rfl

end OpenZeppelinPort.ConfidentialTokenNative
