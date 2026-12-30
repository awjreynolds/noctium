import Noctium.Verification.NativeRelation

/-! A model of the ledger VM for the instructions that state effects publish.

`decode` reads one instruction from the fields of one Impact row, and `step` runs it. The
comparison with onchain-vm/src/ops.rs and vm.rs at e95ea68 is in
docs/compatibility/effect-machine.md. The model covers only selected operand shapes. Stored maps are association
lists in which an update moves the entry to the front, as in the source evaluator. Equality
uses serialized cell sizes. Event bounds cover the emitted versioned records. Gas, cache
hits and the stack height limit are outside the model. Instructions outside the model do not
decode, so no accepted execution contains one.

Counters: `lt` pops the right operand first, reads both cells as 64-bit values and pushes a
strong Boolean. `addi` and `subi` take a 32-bit operand and fail outside 64 bits. The native
tests runtime/tests/counter_compare.rs and counter_amounts.rs run the same bounds.

Branches: `typeOf` is the VM's `type` (0x03), which replaces the top value by the number of its
type: 0 for a cell, 1 for null, 2 for a map and 3 + 8n for an array of n values. `branch n` (0x12)
drops the top cell and skips the next n instructions unless the cell holds zero. A branch past the
end of the program is rejected there; here the final state then still has a skip and equals no
encoded state. Only the pop of a list uses these two.

Lists: `swap n` (0x40 + n) exchanges the top value with the
one `n + 1` places below it, and only `n = 0` is decoded. An array of three nodes holds the
head, the tail and the 64-bit length, and an empty list holds null, null and zero. A record is
one cell with one atom per field. The native tests native_list.rs and list_outcomes.rs in
runtime/tests check that layout, that a pop leaves an empty list as it is, and the refusal of a
missing path. constructor_record_list.rs reads a head, and flat_record_cell.rs and
generic_record_map.rs read stored records back.

Query context: `dup n` (0x30 + n) copies the value `n` places below the top. A call starts with
its context at the bottom of the stack, then its effects, then the contract state, as
`to_vm_stack` in onchain-runtime/src/context.rs orders them. That file stores the contract
address as item 0 of the context and the block time, a 64-bit number, as item 2. The native
tests native_block_time.rs and native_contract_address.rs in runtime/tests run both reads. -/
namespace Noctium.EffectCall

open Verification.NativeRelation

/-- An aligned ledger value by its public fields: one tag per atom, then the value limbs. -/
structure Cell where
  tags : List Scalar
  limbs : List Scalar
  deriving DecidableEq, Repr

inductive Node where
  | null
  | cell (c : Cell)
  | map (entries : List (Cell × Node))
  | array (items : List Node)
  deriving Repr

inductive Op where
  | dup | new | member | remove | size | less | same | log | swap | typeOf | pop
  | copy (depth : Nat)
  | push (storage : Bool) (value : Node)
  | popeq (c : Cell)
  | bump (subtract : Bool) (amount : Nat)
  | index (path : Bool) (keys : List Cell)
  | insert (count : Nat)
  | branch (count : Nat)
  deriving Repr

/-- The top of the stack is the first item. The flag is the value's strength. A taken branch sets
`skip` to the number of following instructions that do not run. -/
structure Machine where
  stack : List (Bool × Node)
  events : List Node
  skip : Nat
  deriving Repr

/-! ### Decoding -/

def fieldTag : Scalar := scalar (Field.modulus - 2)

/-- The number of limbs of one atom: one for a field element, one per 31 bytes otherwise. -/
def width (tag : Scalar) : Nat := if tag = fieldTag then 1 else (tag.val + 30) / 31

def widths (tags : List Scalar) : Nat := (tags.map width).sum

def Cell.fields (c : Cell) : List Scalar := scalar c.tags.length :: c.tags ++ c.limbs

/-- The limbs match the declared atoms, and the atom count fits in one opcode operand. -/
def Cell.Fits (c : Cell) : Prop := c.tags.length < 256 ∧ c.limbs.length = widths c.tags

instance (c : Cell) : Decidable c.Fits := inferInstanceAs (Decidable (_ ∧ _))

def takeCell : List Scalar → Option (Cell × List Scalar)
  | [] => none
  | count :: rest =>
    let c : Cell := ⟨rest.take count.val,
      (rest.drop count.val).take (widths (rest.take count.val))⟩
    if c.tags.length = count.val ∧ c.limbs.length = widths c.tags then
      some (c, (rest.drop count.val).drop (widths c.tags))
    else none

def takeCells : Nat → List Scalar → Option (List Cell × List Scalar)
  | 0, rest => some ([], rest)
  | n + 1, fields => do
    let (c, rest) ← takeCell fields
    let (cs, rest) ← takeCells n rest
    return (c :: cs, rest)

/-- A null value or a cell with its state tag. -/
def takeLeaf : List Scalar → Option (Node × List Scalar)
  | [] => none
  | tag :: rest =>
    if tag.val = 0 then some (.null, rest)
    else if tag.val = 1 then (takeCell rest).map fun r => (.cell r.1, r.2)
    else none

def takeLeaves : Nat → List Scalar → Option (List Node × List Scalar)
  | 0, rest => some ([], rest)
  | n + 1, fields => do
    let (v, rest) ← takeLeaf fields
    let (vs, rest) ← takeLeaves n rest
    return (v :: vs, rest)

/-- A pushed state value: a leaf, or an array of leaves. -/
def takeNode : List Scalar → Option (Node × List Scalar)
  | [] => none
  | tag :: rest =>
    if tag.val % 16 = 3 then (takeLeaves (tag.val / 16) rest).map fun r => (.array r.1, r.2)
    else takeLeaf (tag :: rest)

/-- The operand consumed the whole row. -/
def whole {α β : Type} (make : α → β) : Option (α × List Scalar) → Option β
  | some (a, []) => some (make a)
  | _ => none

def plain (op : Op) : List Scalar → Option Op
  | [] => some op
  | _ => none

/-- An operand of 32 bits. -/
def immediate (make : Nat → Op) : List Scalar → Option Op
  | [amount] => if amount.val < 2 ^ 32 then some (make amount.val) else none
  | _ => none

/-- One instruction from the fields of one row. -/
def decode : List Scalar → Option Op
  | [] => none
  | code :: args => match code.val with
    | 0x01 => plain .less args
    | 0x02 => plain .same args
    | 0x03 => plain .typeOf args
    | 0x04 => plain .size args
    | 0x05 => plain .new args
    | 0x09 => plain .log args
    | 0x0b => plain .pop args
    | 0x0c | 0x0d => whole .popeq (takeCell args)
    | 0x0e => immediate (.bump false) args
    | 0x0f => immediate (.bump true) args
    | 0x10 => whole (.push false) (takeNode args)
    | 0x11 => whole (.push true) (takeNode args)
    | 0x12 => immediate .branch args
    | 0x18 => plain .member args
    | 0x19 => plain .remove args
    | 0x30 => plain .dup args
    | 0x40 => plain .swap args
    | n =>
      if n / 16 = 3 then plain (.copy (n % 16)) args
      else if n / 16 = 5 then whole (.index false) (takeCells (n % 16 + 1) args)
      else if n / 16 = 7 then whole (.index true) (takeCells (n % 16 + 1) args)
      else if n / 16 = 9 then plain (.insert (n % 16)) args
      else none

/-! ### Execution -/

/-- A Boolean result: one atom of one byte. -/
def bitCell (b : Bool) : Cell := ⟨[scalar 1], [bit b]⟩

/-- A counter or a size: one atom of eight bytes. -/
def countCell (n : Nat) : Cell := ⟨[scalar 8], [scalar n]⟩

def Cell.number (c : Cell) (limit : Nat) : Option Nat :=
  match c.tags with
  | [_] =>
    let n := (c.limbs.getLast?.map (·.val)).getD 0
    if c.limbs.dropLast.all (fun x => x.val == 0) ∧ n < limit then some n else none
  | _ => none

theorem number_one (tag v : Scalar) (limit : Nat) :
    (Cell.mk [tag] [v]).number limit = if v.val < limit then some v.val else none := by
  simp [Cell.number]

def Cell.position (c : Cell) : Option Nat := c.number 256

/-- A map returns null for a missing key. An array rejects a missing position. -/
def child : Node → Cell → Option Node
  | .map entries, k => some ((entries.lookup k).getD .null)
  | .array items, k => k.position.bind (items[·]?)
  | _, _ => none

def store : Node → Cell → Node → Option Node
  | .map entries, k, v => some (.map (updateAssoc k v entries))
  | .array items, k, v => k.position.bind fun i =>
    if i < items.length then some (.array (items.set i v)) else none
  | _, _, _ => none

/-- Follow the keys. `path` leaves each container and key below the result. -/
def descend (path : Bool) : List Cell → Bool × Node → List (Bool × Node) →
    Option (List (Bool × Node))
  | [], current, stack => some (current :: stack)
  | k :: ks, (strong, container), stack => do
    let next ← child container k
    descend path ks (strong, next)
      (if path then (false, .cell k) :: (strong, container) :: stack else stack)

/-- Store a value through pairs of a key and its container. -/
def ascend : Nat → Bool × Node → List (Bool × Node) → Option (List (Bool × Node))
  | 0, current, stack => some (current :: stack)
  | n + 1, (strong, value), (_, .cell k) :: (strong', container) :: stack => do
    let next ← store container k value
    ascend n (strong && strong', next) stack
  | _ + 1, _, _ => none

/-- A changed 64-bit count. The ledger rejects a result outside 64 bits. -/
def adjusted (subtract : Bool) (current amount : Nat) : Option Nat :=
  if subtract then if amount ≤ current ∧ current < 2 ^ 64 then some (current - amount) else none
  else if current + amount < 2 ^ 64 then some (current + amount) else none

/-- The number that `type` gives for a node. An array gives its length as well. -/
def Node.code : Node → Option Nat
  | .cell _ => some 0
  | .null => some 1
  | .map _ => some 2
  | .array items => if items.length ≤ 16 then some (3 + 8 * items.length) else none

def flaggedSize (n : Nat) : Nat :=
  if n < 32 then 1 else if n < 4096 then 2 else if n < 524288 then 3 else 1000

def atomLength (limbs : List Scalar) : Nat :=
  match limbs.dropWhile (fun v => v.val == 0) with
  | [] => 0
  | v :: rest => 31 * rest.length + v.val.log2 / 8 + 1

def atomSize (tag : Scalar) (limbs : List Scalar) : Nat :=
  let capacity := if tag = fieldTag then 32 else tag.val
  let n := min capacity (atomLength limbs)
  let alignment := if tag = fieldTag then 1 else flaggedSize capacity
  let small := n = 1 ∧ (limbs.getLast?.map (·.val)).getD 0 < 32
  alignment + (if small then 1 else flaggedSize n + n)

def atomsSize : List Scalar → List Scalar → Nat
  | [], _ => 0
  | tag :: tags, limbs =>
    atomSize tag (limbs.take (width tag)) + atomsSize tags (limbs.drop (width tag))

def Cell.serializedSize (c : Cell) : Nat :=
  (if c.tags.length = 1 then 0 else 2 * flaggedSize c.tags.length) + atomsSize c.tags c.limbs

def Cell.logSize (c : Cell) : Nat := 65 + c.serializedSize

def maxCellSize (n : Nat) : Nat := 2 * flaggedSize n + n

def maxLogSize (n : Nat) : Nat := 65 + maxCellSize n

def logLimit : Nat := 1024

def logInputLimit : Nat := 524288

def Cell.recordSize (c a b : Cell) : Nat :=
  202 + a.logSize + (if b = a then 0 else b.logSize) +
    (if c = a ∨ c = b then 0 else c.logSize)

def recordLog (m : Machine) (rest : List (Bool × Node)) (v : Node)
    (dataSize inputSize : Nat) : Option Machine :=
  if dataSize ≤ logLimit then some { m with stack := rest, events := m.events ++ [v] }
  else if inputSize ≤ logInputLimit then some { m with stack := rest }
  else none

def eqLimit : Nat := 64

theorem flaggedSize_mono {a b : Nat} (h : a ≤ b) : flaggedSize a ≤ flaggedSize b := by
  unfold flaggedSize
  grind

theorem cellSize_bound (n : Nat) (small : n < 524288) (limbs : List Scalar) :
    (Cell.mk [scalar n] limbs).serializedSize ≤ maxCellSize n := by
  have modulus : n < Field.modulus - 2 := Nat.lt_trans small (by decide)
  have val : (scalar n).val = n := Nat.mod_eq_of_lt (by omega)
  have different : scalar n ≠ fieldTag := by
    intro same
    have field : fieldTag.val = Field.modulus - 2 := Nat.mod_eq_of_lt (by decide)
    rw [same, field] at val
    omega
  simp only [Cell.serializedSize, List.length_cons, List.length_nil, ite_true, Nat.zero_add,
    atomsSize, Nat.add_zero, atomSize, different, ite_false, val, maxCellSize]
  have le := Nat.min_le_left n (atomLength (limbs.take (width (scalar n))))
  have bound := flaggedSize_mono le
  have pos : 0 < flaggedSize n := by unfold flaggedSize; grind
  split <;> omega

theorem count_fits (n : Nat) : (countCell n).serializedSize ≤ eqLimit :=
  Nat.le_trans (cellSize_bound 8 (by decide) [scalar n]) (by decide)

theorem event_fits (kind : EventKind) (limbs : List Scalar) :
    (Cell.mk [scalar kind.payloadSize] limbs).logSize ≤ logLimit := by
  have small : kind.payloadSize < 524288 := by cases kind <;> decide
  have upper := cellSize_bound _ small limbs
  have limit : maxLogSize kind.payloadSize ≤ logLimit := by cases kind <;> decide
  unfold Cell.logSize
  unfold maxLogSize at limit
  omega

def logItem (version kind : Nat) (data : Node) : Node :=
  .array [.cell ⟨[scalar 4], [scalar version]⟩, .cell ⟨[scalar 1], [scalar kind]⟩, data]

def logRecord (m : Machine) (rest : List (Bool × Node)) (a b c : Cell) : Option Machine :=
  let size := c.recordSize a b
  match a.number (2 ^ 32), b.number 11 with
  | some version, some kind =>
    recordLog m rest (logItem version kind (.cell c)) c.logSize size
  | _, _ =>
    recordLog m rest (logItem 0 10 (.array [.cell a, .cell b, .cell c])) size size

def Cell.branchSkip (count : Nat) : Cell → Nat
  | ⟨[_], [v]⟩ => if v.val = 0 then 0 else count
  | ⟨[_], limbs⟩ => if limbs.all (fun x => x.val == 0) then 0 else count
  | _ => count

def freshNode (v : Nat) : Option Node :=
  if v ≥ 256 then none else
  match v % 8 with
  | 0 => some (.cell ⟨[], []⟩)
  | 1 => some .null
  | 2 => some (.map [])
  | 3 => if v / 8 ≤ 16 then some (.array (List.replicate (v / 8) .null)) else none
  | _ => none

/-- One instruction that is not skipped. -/
def perform (m : Machine) : Op → Option Machine
  | .dup => match m.stack with
    | x :: rest => some { m with stack := x :: x :: rest }
    | _ => none
  | .copy depth => m.stack[depth]?.map fun x => { m with stack := x :: m.stack }
  | .swap => match m.stack with
    | x :: y :: rest => some { m with stack := y :: x :: rest }
    | _ => none
  | .pop => match m.stack with
    | _ :: rest => some { m with stack := rest }
    | _ => none
  | .typeOf => match m.stack with
    | (_, n) :: rest => n.code.map fun code =>
      { m with stack := (true, .cell ⟨[scalar 1], [scalar code]⟩) :: rest }
    | _ => none
  | .new => match m.stack with
    | (_, .cell c) :: rest =>
      (c.position.bind freshNode).map fun n => { m with stack := (true, n) :: rest }
    | _ => none
  | .member => match m.stack with
    | (_, .cell k) :: (_, .map entries) :: rest =>
      some { m with stack := (true, .cell (bitCell (entries.lookup k).isSome)) :: rest }
    | _ => none
  | .remove => match m.stack with
    | (_, .cell k) :: (strong, .map entries) :: rest =>
      some { m with stack := (strong, .map (entries.filter fun e => !(e.1 == k))) :: rest }
    | _ => none
  | .size => match m.stack with
    | (_, .array items) :: rest =>
      some { m with stack := (true, .cell (countCell items.length)) :: rest }
    | (_, .map entries) :: rest =>
      if entries.length < 2 ^ 64 then
        some { m with stack := (true, .cell (countCell entries.length)) :: rest }
      else none
    | _ => none
  | .less => match m.stack with
    | (_, .cell b) :: (_, .cell a) :: rest => do
      let x ← a.number (2 ^ 64)
      let y ← b.number (2 ^ 64)
      return { m with stack := (true, .cell (bitCell (decide (x < y)))) :: rest }
    | _ => none
  | .same => match m.stack with
    | (_, .cell a) :: (_, .cell b) :: rest =>
      if a.serializedSize ≤ eqLimit ∨ b.serializedSize ≤ eqLimit then
        some { m with stack := (true, .cell (bitCell (decide (a = b)))) :: rest }
      else none
    | _ => none
  | .log => match m.stack with
    | (_, .array [.cell a, .cell b, .cell c]) :: rest => logRecord m rest a b c
    | (_, .cell c) :: rest => recordLog m rest (logItem 0 10 (.cell c)) c.logSize c.logSize
    | (_, .null) :: rest => some { m with stack := rest, events := m.events ++ [logItem 0 10 .null] }
    | _ => none
  | .push storage value => some { m with stack := (storage, value) :: m.stack }
  | .popeq c => match m.stack with
    | (_, .cell d) :: rest => if d = c then some { m with stack := rest } else none
    | _ => none
  | .bump subtract amount => match m.stack with
    | (_, .cell c) :: rest =>
      ((c.number (2 ^ 64)).bind (adjusted subtract · amount)).map fun n =>
        { m with stack := (true, .cell (countCell n)) :: rest }
    | _ => none
  | .index path keys => match m.stack with
    | x :: rest => (descend path keys x rest).map ({ m with stack := · })
    | _ => none
  | .insert count => match m.stack with
    | x :: rest => (ascend count x rest).map ({ m with stack := · })
    | _ => none
  | .branch count => match m.stack with
    | (_, .cell c) :: rest =>
      some { m with stack := rest, skip := c.branchSkip count }
    | _ => none

/-- Run one instruction, or count it as skipped. -/
def step (m : Machine) (op : Op) : Option Machine := match m.skip with
  | 0 => perform m op
  | n + 1 => some { m with skip := n }

def run (ops : List Op) (m : Machine) : Option Machine := ops.foldlM step m

/-- Decode and run published instruction groups in order. -/
def execute (groups : List (List Scalar)) (m : Machine) : Option Machine :=
  groups.foldlM (fun m fields => (decode fields).bind (step m)) m

def shortForm (n : Nat) : Option Scalar :=
  if small : n < Field.modulus then some ⟨n, small⟩ else none

def shortForms (row : List Nat) : Option (List Scalar) := row.mapM shortForm

def executeWritten (groups : List (List Nat)) (m : Machine) : Option Machine :=
  (groups.mapM shortForms).bind (execute · m)

theorem mapM_written {α β : Type} {read : α → Option β} {write : β → α}
    (back : ∀ b, read (write b) = some b) (bs : List β) :
    (bs.map write).mapM read = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, List.mapM_cons, back, ih]
    rfl

theorem mapM_read {α β : Type} {read : α → Option β} {write : β → α}
    (only : ∀ a b, read a = some b → a = write b) {as : List α} {bs : List β}
    (found : as.mapM read = some bs) : as = bs.map write := by
  induction as generalizing bs with
  | nil => cases found; rfl
  | cons a as ih =>
    rw [List.mapM_cons] at found
    obtain ⟨b, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rest, more, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    rw [List.map_cons, ← only a b one, ← ih more]

theorem shortForm_val (x : Scalar) : shortForm x.val = some x := by
  simp [shortForm, x.isLt]

theorem shortForm_only (n : Nat) (x : Scalar) (read : shortForm n = some x) : n = x.val := by
  unfold shortForm at read
  split at read
  · cases read; rfl
  · contradiction

theorem executeWritten_short (groups : List (List Scalar)) (m : Machine) :
    executeWritten (groups.map (List.map Fin.val)) m = execute groups m := by
  unfold executeWritten
  rw [mapM_written (read := shortForms) (mapM_written shortForm_val) groups]
  rfl

theorem executeWritten_reads {groups : List (List Nat)} {m out : Machine}
    (ran : executeWritten groups m = some out) :
    ∃ words : List (List Scalar), groups = words.map (List.map Fin.val) ∧
      execute words m = some out := by
  unfold executeWritten at ran
  obtain ⟨words, read, ran⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨words, mapM_read (fun _ _ => mapM_read shortForm_only) read, ran⟩

theorem run_append (a b : List Op) (m : Machine) : run (a ++ b) m = (run a m).bind (run b) :=
  List.foldlM_append ..

theorem execute_append (a b : List (List Scalar)) (m : Machine) :
    execute (a ++ b) m = (execute a m).bind (execute b) := List.foldlM_append ..

theorem run_cons (op : Op) (ops : List Op) (m : Machine) :
    run (op :: ops) m = (step m op).bind (run ops) := by
  unfold run
  rw [List.foldlM_cons]
  rfl

/-- Groups that decode to these instructions run them. -/
theorem execute_run {groups : List (List Scalar)} {ops : List Op}
    (found : groups.mapM decode = some ops) (m : Machine) : execute groups m = run ops m := by
  induction groups generalizing ops m with
  | nil => cases found; rfl
  | cons g groups ih =>
    rw [List.mapM_cons] at found
    obtain ⟨op, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rest, two, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    rw [run_cons]
    unfold execute at ih ⊢
    rw [List.foldlM_cons, one]
    change (step m op).bind _ = _
    congr 1
    funext m
    exact ih two m

/-! ### Decoding what an encoder wrote -/

theorem scalar_small {n : Nat} (small : n < 256) : (scalar n).val = n :=
  scalar_no_wrap n (Nat.lt_trans small (by decide))

theorem takeCell_fields {c : Cell} (fits : c.Fits) (rest : List Scalar) :
    takeCell (c.fields ++ rest) = some (c, rest) := by
  obtain ⟨small, exact_⟩ := fits
  have count := scalar_small small
  have tags : (c.tags ++ c.limbs ++ rest).take c.tags.length = c.tags := by
    rw [List.append_assoc, List.take_left]
  have limbs : ((c.tags ++ c.limbs ++ rest).drop c.tags.length).take (widths c.tags) =
      c.limbs := by
    rw [List.append_assoc, List.drop_left, ← exact_, List.take_left]
  have last : ((c.tags ++ c.limbs ++ rest).drop c.tags.length).drop (widths c.tags) = rest := by
    rw [List.append_assoc, List.drop_left, ← exact_, List.drop_left]
  simp only [Cell.fields, List.cons_append, takeCell, count, tags, limbs, last, exact_, and_self,
    ite_true]

theorem takeCells_fields {cs : List Cell} (fits : ∀ c ∈ cs, c.Fits) (rest : List Scalar) :
    takeCells cs.length (cs.flatMap Cell.fields ++ rest) = some (cs, rest) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨here, others⟩ := List.forall_mem_cons.mp fits
    rw [List.flatMap_cons, List.append_assoc, List.length_cons, takeCells,
      takeCell_fields here]
    simp only [Option.bind_eq_bind, Option.bind_some, ih others, Option.pure_def]

end Noctium.EffectCall
