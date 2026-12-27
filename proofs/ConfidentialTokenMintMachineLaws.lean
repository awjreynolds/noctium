import proofs.ConfidentialTokenMintMachineTrace

namespace OpenZeppelinPort.ConfidentialTokenMintMachineLaws

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintNativeSupply (supplyOps)

private def start (r : Root) (supply : Scalar) (reads : List Cell) : Machine :=
  {stack := [⟨Bool.true, .array (r.ledger supply)⟩], reads}

private def Runs (ops : List Concrete) (before after : Machine) : Prop :=
  ops.foldlM applyOp before = some after

private theorem Runs.append {a b c : Machine} {xs ys : List Concrete} (x : Runs xs a b)
    (y : Runs ys b c) : Runs (xs ++ ys) a c := by
  unfold Runs at *
  rw [List.foldlM_append, x]
  exact y

private theorem check_cell (reads : List Cell) (stack : Stack) (c : Cell) (s : _root_.Bool) :
    step ⟨⟨s, .cell c⟩ :: stack, reads⟩ (.popeq c) = some ⟨stack, reads ++ [c]⟩ := by
  simp [step, guard]

private theorem pop {op : Concrete} {c : Cell} (ok : expand op = some [.popeq c])
    (reads : List Cell) (stack : Stack) (s : _root_.Bool) :
    Runs [op] ⟨⟨s,.cell c⟩ :: stack, reads⟩ ⟨stack, reads ++ [c]⟩ := by
  simp only [Runs, List.foldlM_cons, List.foldlM_nil, bind_pure, applyOp, ok,
    Option.bind_eq_bind, Option.bind_some, check_cell]
  cases op <;> try rfl
  simp only [expand] at ok
  split at ok <;> first | contradiction | cases ok

private theorem echoed (xs : List Scalar) (r : Root) (supply : Scalar) (reads : List Cell) :
    Runs (xs.flatMap echo) (start r supply reads) (start r supply (reads ++ xs.map field)) := by
  induction xs generalizing reads with
  | nil => rw [List.map_nil, List.append_nil]; rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_cons, ← List.singleton_append, ← List.append_assoc]
    refine Runs.append ?_ (ih _)
    exact pop (op := .scalar (.popeq (NativeState.field x))) (c := field x) rfl reads
      (start r supply reads).stack Bool.false

variable {r : Root} {t : Trace} {oldMemo : Node} {len oldEpoch : Nat}

private theorem member_run {slot : Nat} {xs : Entries} {addr : List Nat}
    {present : _root_.Bool} {supply : Scalar} (reads : List Cell)
    (root : getChild (.array (r.ledger supply)) (slotCell slot) = some (.map xs))
    (found : (xs.lookup addr).isSome = present) :
    Runs (membership slot addr present) (start r supply reads)
      (start r supply (reads ++ [bitCell present])) := by
  have via : Runs [.scalar .dup, .indexPath slot Bool.false []] (start r supply reads)
      ⟨⟨Bool.true,.map xs⟩ :: (start r supply reads).stack, reads⟩ := by
    simp only [Runs, List.foldlM_cons, List.foldlM_nil, applyOp, expand,
      step, start, Option.pure_def, List.map_nil, index, root, Option.bind_eq_bind, Option.bind_some]
    rfl
  refine Runs.append (ys := [.pushBytes Bool.false addr, .scalar .member,
    .scalar (.popeq (NativeState.boolean present))]) via ?_
  subst present
  exact pop (op := .scalar (.popeq (NativeState.boolean (xs.lookup addr).isSome)))
    (c := bitCell (xs.lookup addr).isSome) rfl reads (start r supply reads).stack Bool.true

private theorem read_run {slot : Nat} {xs : Entries} {addr : List Nat}
    {value : Cell} {op : Concrete} (isRead : expand op = some [.popeq value])
    {supply : Scalar} (reads : List Cell)
    (root : getChild (.array (r.ledger supply)) (slotCell slot) = some (.map xs))
    (found : xs.lookup addr = some (.cell value)) :
    Runs [.scalar .dup, .indexPath slot Bool.false [addr], op]
      (start r supply reads) (start r supply (reads ++ [value])) := by
  have via : Runs [.scalar .dup, .indexPath slot Bool.false [addr]] (start r supply reads)
      ⟨⟨Bool.true,.cell value⟩ :: (start r supply reads).stack, reads⟩ := by
    have child : getChild (.map xs) (.bytes32 addr) = some (.cell value) := found
    simp only [Runs, List.foldlM_cons, List.foldlM_nil, applyOp, expand,
      step, start, Option.pure_def, List.map_cons, List.map_nil, index, root, child,
      Option.bind_eq_bind, Option.bind_some]
    rfl
  exact via.append (pop isRead reads _ Bool.true)

private theorem account_run (h : Ready r t oldMemo len oldEpoch) (reads : List Cell) :
    Runs t.account (start r t.supply reads)
      (start r t.supply (reads ++ [bitCell Bool.true, bitCell Bool.true,
        .record .jubjubKey t.key, .record .pending t.previous])) := by
  have init : Runs [.scalar .dup, .scalar (.index 5 Bool.false),
      .scalar (.popeq (NativeState.boolean Bool.true))] (start r t.supply reads)
      (start r t.supply (reads ++ [bitCell Bool.true])) := by
    exact pop (op := .scalar (.popeq (NativeState.boolean Bool.true))) (c := bitCell Bool.true)
      rfl reads (start r t.supply reads).stack Bool.true
  have mem := member_run (r := r) (supply := t.supply) (slot := 0) (xs := r.keys)
    (addr := t.recipient) (present := Bool.true) (reads ++ [bitCell Bool.true]) rfl
    (by rw [h.key]; rfl)
  have k := read_run (r := r) (supply := t.supply) (slot := 0)
    (op := .popeqFields .jubjubKey t.key) rfl
    (reads ++ [bitCell Bool.true, bitCell Bool.true]) rfl h.key
  have p := read_run (r := r) (supply := t.supply) (slot := 2)
    (op := .popeqFields .pending t.previous) rfl
    (reads ++ [bitCell Bool.true, bitCell Bool.true, .record .jubjubKey t.key]) rfl h.pending
  simp only [List.append_assoc, List.cons_append, List.nil_append] at mem k p
  exact (init.append mem).append (k.append p)

private def prepared (xs : Entries) (addr : List Nat) (present : _root_.Bool) (v : Node) :=
  if present then xs else updateAssoc addr v xs

private theorem lookup_prepared {xs : Entries} {addr : List Nat} {present : _root_.Bool} {v : Node}
    (found : xs.lookup addr = if present then some v else none)
    (initial : Node) (empty : present = Bool.false → v = initial) :
    (prepared xs addr present initial).lookup addr = some v := by
  cases present with
  | «true» => exact found
  | «false» => simp [prepared, updateAssoc, empty rfl]

private theorem put_prepared (xs : Entries) (addr : List Nat) (present : _root_.Bool)
    (init next : Node) :
    updateAssoc addr next (prepared xs addr present init) = updateAssoc addr next xs := by
  cases present <;> simp [prepared, updateAssoc, List.filter_filter]

private def withMemos (r : Root) (t : Trace) : Root :=
  {r with memos := prepared r.memos t.recipient t.memos emptyList}

private def withEpochs (r : Root) (t : Trace) : Root :=
  {r with epochs := prepared r.epochs t.recipient t.epochs (.cell (.u64 0))}

private theorem prep_memos (h : Ready r t oldMemo len oldEpoch) (reads : List Cell) :
    Runs t.prepareMemos (start r t.supply reads)
      (start (withMemos r t) t.supply (reads ++ [bitCell t.memos])) := by
  refine Runs.append (member_run (xs := r.memos) _ rfl ?_) ?_
  · rw [h.memos]
    cases t.memos <;> rfl
  · unfold withMemos prepared
    cases t.memos <;> rfl

private theorem prep_epochs (h : Ready r t oldMemo len oldEpoch) (reads : List Cell) :
    Runs t.prepareEpochs (start (withMemos r t) t.supply reads)
      (start (withEpochs (withMemos r t) t) t.supply (reads ++ [bitCell t.epochs])) := by
  refine Runs.append (member_run (xs := r.epochs) _ rfl ?_) ?_
  · rw [h.epochs]
    cases t.epochs <;> rfl
  · unfold withEpochs prepared
    cases t.epochs <;> rfl

private theorem add_one (n : Nat) (stack : Stack) (reads : List Cell)
    (width : n + 1 < 2 ^ 64) :
    step ⟨⟨Bool.true, .cell (.u64 n)⟩ :: stack, reads⟩ (.addi 1) =
      some ⟨⟨Bool.true, .cell (.u64 (n + 1))⟩ :: stack, reads⟩ := by
  simp [step, guard, width]

private def saved (r : Root) (slot : Nat) (xs : Entries) (t : Trace) : Stack :=
  [⟨Bool.false, .cell (.bytes32 t.recipient)⟩, ⟨Bool.true, .map xs⟩,
   ⟨Bool.false, .cell (slotCell slot)⟩, ⟨Bool.true, .array (r.ledger t.supply)⟩]

private theorem saved_index (slot : Nat) (xs : Entries) (r : Root) (t : Trace) (v : Node)
    (root : getChild (.array (r.ledger t.supply)) (slotCell slot) = some (.map xs))
    (found : xs.lookup t.recipient = some v) :
    index Bool.true [slotCell slot, .bytes32 t.recipient]
      [⟨Bool.true, .array (r.ledger t.supply)⟩] = some (⟨Bool.true,v⟩ :: saved r slot xs t) := by
  have child : getChild (.map xs) (.bytes32 t.recipient) = some v := found
  simp only [index, root, child, Option.bind_eq_bind, Option.bind_some]
  rfl

private def charged (r : Root) (t : Trace) : Root :=
  {r with epochs := updateAssoc t.recipient (.cell (.u64 t.epoch)) r.epochs}

private theorem charge (r : Root) (t : Trace) (reads : List Cell)
    (stored : r.epochs.lookup t.recipient = some (.cell (.u64 oldEpoch)))
    (advanced : t.epoch = oldEpoch + 1) (bound : t.epoch < 2 ^ 64) :
    Runs t.advance (start r t.supply reads)
      (start (charged r t) t.supply (reads ++ [.u64 t.epoch])) := by
  have path : Runs [.indexPath 4 Bool.true [t.recipient]] (start r t.supply reads)
      ⟨⟨Bool.true, .cell (.u64 oldEpoch)⟩ :: saved r 4 r.epochs t, reads⟩ := by
    have visit := saved_index 4 r.epochs r t _ rfl stored
    simp only [Runs, List.foldlM_cons, List.foldlM_nil, applyOp, expand, step, start,
      List.map_cons, List.map_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, visit]
  have incremented : Runs [.addImmediate 1]
      ⟨⟨Bool.true, .cell (.u64 oldEpoch)⟩ :: saved r 4 r.epochs t, reads⟩
      ⟨⟨Bool.true, .cell (.u64 t.epoch)⟩ :: saved r 4 r.epochs t, reads⟩ := by
    rw [advanced] at bound ⊢
    simp only [Runs, List.foldlM_cons, List.foldlM_nil, applyOp, expand,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some, add_one _ _ _ bound]
  have put : Runs [.scalar (.insert 2)]
      ⟨⟨Bool.true, .cell (.u64 t.epoch)⟩ :: saved r 4 r.epochs t, reads⟩
      (start (charged r t) t.supply reads) := by rfl
  have again : (charged r t).epochs.lookup t.recipient = some (.cell (.u64 t.epoch)) := by
    simp [charged, updateAssoc]
  exact ((path.append incremented).append put).append
    (read_run (r := charged r t) (supply := t.supply) (slot := 4)
      (op := .popeqU64 t.epoch) rfl reads rfl again)

private def appended (r : Root) (t : Trace) (oldMemo : Node) (len : Nat) : Root :=
  {r with memos := updateAssoc t.recipient (t.consMemo oldMemo len) r.memos}

private def published (r : Root) (t : Trace) : Root :=
  {r with pending := updateAssoc t.recipient (.cell (.record .pending t.next)) r.pending}

private theorem push_front (r : Root) (t : Trace) (reads : List Cell)
    (stored : r.memos.lookup t.recipient = some oldMemo)
    (valid : validMemoNode oldMemo = Bool.true)
    (shape : ∃ hd tl, oldMemo = .array [hd, tl, .cell (.u64 len)])
    (room : len + 1 < 2 ^ 64) :
    Runs [.listPushFront 3 [t.recipient] .memo t.memo] (start r t.supply reads)
      (start (appended r t oldMemo len) t.supply reads) := by
  let rest := saved r 3 r.memos t
  let old : Item := ⟨Bool.true, oldMemo⟩
  have root : getChild (.array (r.ledger t.supply)) (slotCell 3) = some (.map r.memos) := rfl
  have child : getChild (.map r.memos) (.bytes32 t.recipient) = some oldMemo := stored
  have first : step (start r t.supply reads)
      (.idx Bool.true [slotCell 3, .bytes32 t.recipient]) =
      some ⟨old :: rest, reads⟩ := by
    simp only [step, start, saved_index 3 r.memos r t _ root stored,
      Option.bind_eq_bind, Option.bind_some]
    rfl
  have copy : step ⟨old :: rest, reads⟩ .dup = some ⟨old :: old :: rest, reads⟩ := rfl
  have length : step ⟨old :: old :: rest, reads⟩ (.idx Bool.false [.u8 2]) =
      some ⟨⟨Bool.true, .cell (.u64 len)⟩ :: old :: rest, reads⟩ := by
    obtain ⟨hd, tl, rfl⟩ := shape
    rfl
  have pre : getChild (⟨Bool.true, .array (r.ledger t.supply)⟩ : Item).node (slotCell 3) =
      some (.map r.memos) := root
  simp only [Runs, List.foldlM_cons, List.foldlM_nil, bind_pure, applyOp, start, pre,
    child, valid, Option.bind_eq_bind, Option.bind_some, expand]
  unfold start at first
  simp only [first, copy, length, Option.bind_some, add_one _ _ _ room]
  rfl

private theorem publish_run (r : Root) (t : Trace) (reads : List Cell)
    (stored : r.memos.lookup t.recipient = some oldMemo)
    (valid : validMemoNode oldMemo = Bool.true)
    (shape : ∃ hd tl, oldMemo = .array [hd, tl, .cell (.u64 len)])
    (room : len + 1 < 2 ^ 64) :
    Runs t.publish (start r t.supply reads)
      (start (published (appended r t oldMemo len) t) t.supply reads) := by
  refine Runs.append (ys := [.indexPath 2 Bool.true [], .pushBytes Bool.false t.recipient,
    .pushFields Bool.true .pending t.next, .scalar (.insert 2)])
    (push_front r t reads stored valid shape room) ?_
  rfl

private theorem supply_run (r : Root) (old total : Scalar) (reads : List Cell) :
    Runs ((supplyOps old total).map Concrete.scalar) (start r old reads)
      (start r total (reads ++ [amount old])) := by
  have observed : Runs [.scalar .dup, .scalar (.index 6 Bool.false),
      .scalar (.popeq (NativeState.sized 16 old))] (start r old reads)
      (start r old (reads ++ [amount old])) :=
    pop (op := .scalar (.popeq (NativeState.sized 16 old))) (c := amount old)
      rfl reads (start r old reads).stack Bool.true
  refine Runs.append (ys := [.scalar (.push (NativeState.slotKey 6) Bool.false),
    .scalar (.push (NativeState.sized 16 total) Bool.true), .scalar (.insert 1)]) observed ?_
  rfl

private theorem final_root (r : Root) (t : Trace) (oldMemo : Node) (len : Nat) :
    published (appended (charged (withEpochs (withMemos r t) t) t) t oldMemo len) t =
      r.after t oldMemo len := by
  simp only [published, appended, charged, withEpochs, withMemos, Root.after, put_prepared]

/-- For arbitrary untouched state and each pair of optional entries,
the mint program finishes with one strong root. It checks the entering
records, the incremented epoch and the supply. The cons node retains its
old tail. The two reset operations leave no duplicate account entries. -/
theorem execute_trace (h : Ready r t oldMemo len oldEpoch) :
    execute (r.ledger t.supply) t.ops =
      some ⟨(r.after t oldMemo len).ledger t.total, t.reads⟩ := by
  let ready := withEpochs (withMemos r t) t
  have memos : (charged ready t).memos.lookup t.recipient = some oldMemo :=
    lookup_prepared h.memos emptyList h.emptyMemo
  have epochs : ready.epochs.lookup t.recipient = some (.cell (.u64 oldEpoch)) :=
    lookup_prepared h.epochs (.cell (.u64 0)) (by intro absentFlag; rw [h.emptyEpoch absentFlag])
  have account := (echoed t.echoes r t.supply []).append (account_run h _)
  have prepared := (account.append (prep_memos h _)).append (prep_epochs h _)
  have advanced := prepared.append (charge ready t _ epochs h.advanced h.width)
  have written := advanced.append (publish_run _ t _ memos h.valid h.shape h.room)
  have final := written.append (supply_run _ t.supply t.total _)
  have success : Runs t.ops (start r t.supply [])
      (start (r.after t oldMemo len) t.total t.reads) := by
    simpa only [ready, final_root, List.nil_append, List.append_assoc, List.cons_append,
      Trace.ops, Trace.reads] using final
  unfold execute
  unfold Runs start at success
  rw [success]
  rfl

theorem Trace.reads_length (t : Trace) : t.reads.length = 15 := rfl

theorem Trace.ops_length (t : Trace) :
    t.ops.length = 55 + (if t.memos then 0 else 1) + (if t.epochs then 0 else 4) := by
  unfold Trace.ops Trace.prepareMemos Trace.prepareEpochs
  cases t.memos <;> cases t.epochs <;> rfl

private theorem untouched {a b : List Nat} (different : a ≠ b)
    (v : Node) (xs : Entries) :
    (updateAssoc b v xs).lookup a = xs.lookup a := by
  rw [updateAssoc, List.lookup_cons, beq_false_of_ne different]
  dsimp only
  induction xs with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨k, x⟩ := pair
    by_cases same : k = b
    · subst k
      simp only [List.filter_cons, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
        ite_false, List.lookup_cons, beq_false_of_ne different]
      exact ih
    · simp only [List.filter_cons, beq_false_of_ne same, Bool.not_false, ite_true, List.lookup_cons]
      rw [ih]

/-- Existing account lookups away from the selected recipient, plus the
unmodified slots, agree before and after execution. -/
theorem Root.after_frame (r : Root) (t : Trace) (oldMemo : Node) (len : Nat)
    (addr : List Nat) (different : addr ≠ t.recipient) :
    let after := r.after t oldMemo len
    after.keys = r.keys ∧ after.balances = r.balances ∧ after.tail = r.tail ∧
    after.pending.lookup addr = r.pending.lookup addr ∧
    after.memos.lookup addr = r.memos.lookup addr ∧
    after.epochs.lookup addr = r.epochs.lookup addr :=
  ⟨rfl, rfl, rfl, untouched different _ _, untouched different _ _, untouched different _ _⟩

end OpenZeppelinPort.ConfidentialTokenMintMachineLaws
