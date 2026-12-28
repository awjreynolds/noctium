import proofs.EffectCallValues

/-! The declared ledger state as one array of nodes, and the instruction sequences that read
and change it. Each sequence runs exactly when the path operation of the source succeeds. -/
namespace Noctium.EffectCall

open Verification.NativeRelation

/-! ### Declared state -/

def lifted (entries : List (Value × Value)) : List (Value × LedgerValue) :=
  entries.map fun e => (e.1, .scalar e.2)

/-- The source value of one declaration. A tree has no scalar map of the same name. -/
def stored (state : LedgerState) (d : StateDecl) : Option LedgerValue := match d.kind with
  | .cell _ => (state.cells.lookup d.name).map .scalar
  | .map .. => (state.maps.lookup d.name).map fun entries => .map (lifted entries)
  | .tree _ => if (state.maps.lookup d.name).isSome then none else state.trees.lookup d.name
  | _ => none

/-- Merkle trees and opaque strings have no shape. -/
def declShape (d : StateDecl) : Option Shape :=
  match d.kind with
    | .cell ty => some (.scalar ty)
    | .map key value => some (.map (.scalar key) (.scalar value))
    | .tree s => shapeOf s
    | _ => none

def encodeState (decls : List StateDecl) (state : LedgerState) : Option (List Node) :=
  decls.mapM fun d => (declShape d).bind fun s => (stored state d).bind (encodeTree s)

/-- A small integer cell of an emitted event record. -/
def atom (width value : Nat) : Cell := ⟨[scalar width], [scalar value]⟩

/-- The limbs of a byte string: 31-byte little-endian chunks, the last chunk first. -/
def byteLimbs (bytes : List Nat) : List Scalar :=
  let chunk (i : Nat) := (bytes.drop (31 * i)).take 31
  ((List.range ((bytes.length + 30) / 31)).map fun i =>
    scalar (Verification.NativeRelationJson.littleEndianValue (chunk i))).reverse

/-- The log record of one event: version, kind and payload bytes. -/
def eventNode (e : EventKind × List Nat) : Node :=
  .array [.cell (atom 4 1), .cell (atom 1 e.1.tag),
    .cell ⟨[scalar e.1.payloadSize], byteLimbs e.2⟩]

/-- The machine that holds a contract state above the given lower stack. -/
def holding (below : List (_root_.Bool × Node)) (xs : List Node)
    (events : List (EventKind × List Nat)) : Machine :=
  ⟨(Bool.true, .array xs) :: below, events.map eventNode, 0⟩

def slotCell (i : Nat) : Cell := ⟨[scalar 1], [scalar i]⟩

/-- The position, declaration and shape of a named state. A contract with more fields than one
root array holds has nested segments, which this model does not have. -/
def slotOf (decls : List StateDecl) (name : String) : Option (Nat × StateDecl × Shape) := do
  let i ← decls.findIdx? (·.name == name)
  let d ← decls[i]?
  let s ← declShape d
  guard (decls.length ≤ Backend.Impact.rootSegmentLength)
  return (i, d, s)

variable {decls : List StateDecl} {state state' : LedgerState} {xs : List Node}
  {name : String} {i : Nat} {d : StateDecl} {s : Shape}

theorem slotOf_some (found : slotOf decls name = some (i, d, s)) :
    decls[i]? = some d ∧ d.name = name ∧ declShape d = some s ∧ i < 256 := by
  obtain ⟨j, at_, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨e, get, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨t, shape, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, small, found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  obtain ⟨lt, same, _⟩ := List.findIdx?_eq_some_iff_getElem.mp at_
  rw [List.getElem?_eq_getElem lt] at get
  cases get
  have small : decls.length ≤ Backend.Impact.rootSegmentLength := by simpa [guard] using small
  exact ⟨List.getElem?_eq_getElem lt, beq_iff_eq.mp same, shape,
    Nat.lt_of_lt_of_le lt (Nat.le_trans small (by decide))⟩

theorem mapM_get {α β : Type} {f : α → Option β} {ys : List α} {bs : List β}
    (found : ys.mapM f = some bs) {i : Nat} {a : α} (at_ : ys[i]? = some a) :
    ∃ b, f a = some b ∧ bs[i]? = some b := by
  induction ys generalizing bs i with
  | nil => cases at_
  | cons x ys ih =>
    rw [List.mapM_cons] at found
    obtain ⟨b, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rest, two, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    cases i with
    | zero => cases at_; exact ⟨b, one, rfl⟩
    | succ i => exact ih two at_

/-- The slot of a named state holds the encoding of its source value. -/
theorem slot_stored (encoded : encodeState decls state = some xs)
    (found : slotOf decls name = some (i, d, s)) :
    ∃ v n, stored state d = some v ∧ encodeTree s v = some n ∧ xs[i]? = some n := by
  obtain ⟨at_, _, shape, _⟩ := slotOf_some found
  obtain ⟨n, value, get⟩ := mapM_get encoded at_
  rw [shape, Option.bind_some] at value
  obtain ⟨v, have_, enc⟩ := Option.bind_eq_some_iff.mp value
  exact ⟨v, n, have_, enc, get⟩

private theorem mapM_same {α β : Type} {f g : α → Option β} {ys : List α}
    (same : ∀ a ∈ ys, g a = f a) : ys.mapM g = ys.mapM f := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨here, others⟩ := List.forall_mem_cons.mp same
    rw [List.mapM_cons, List.mapM_cons, here, ih others]

private theorem mapM_set {α β : Type} {f g : α → Option β} {ys : List α} {bs : List β}
    (found : ys.mapM f = some bs) {i : Nat} {a : α} {b : β} (at_ : ys[i]? = some a)
    (here : g a = some b) (others : ∀ j c, ys[j]? = some c → j ≠ i → g c = f c) :
    ys.mapM g = some (bs.set i b) := by
  induction ys generalizing bs i with
  | nil => cases at_
  | cons x ys ih =>
    rw [List.mapM_cons] at found ⊢
    obtain ⟨y, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rest, two, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    cases i with
    | zero =>
      cases at_
      have same : ys.mapM g = ys.mapM f := by
        refine mapM_same fun c inside => ?_
        obtain ⟨j, get⟩ := List.getElem?_of_mem inside
        exact others (j + 1) c get (by omega)
      rw [here, same, two]
      rfl
    | succ i =>
      rw [others 0 x rfl (by omega), one, ih two at_ fun j c get ne =>
        others (j + 1) c get (by omega)]
      rfl

/-- Replacing one stored value replaces one slot. -/
theorem slot_replace (distinct : (decls.map (·.name)).Nodup)
    (encoded : encodeState decls state = some xs) (found : slotOf decls name = some (i, d, s))
    {v : LedgerValue} {n : Node} (here : stored state' d = some v)
    (value : encodeTree s v = some n)
    (others : ∀ e : StateDecl, e.name ≠ name → stored state' e = stored state e) :
    encodeState decls state' = some (xs.set i n) := by
  obtain ⟨at_, named, shape, _⟩ := slotOf_some found
  refine mapM_set encoded at_ (by rw [shape, here]; exact value) fun j e get ne => ?_
  rw [others]
  intro same
  apply ne
  have one : (decls.map (·.name))[j]? = some name := by rw [List.getElem?_map, get, ← same]; rfl
  have two : (decls.map (·.name))[i]? = some name := by rw [List.getElem?_map, at_, ← named]; rfl
  obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp one
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp two
  exact distinct.getElem_inj.mp (ej.trans ei.symm)

/-! ### The query context -/

/-- The block time that the ledger can store. -/
def timeAt (ctx : EvalContext) : Option Nat :=
  ctx.blockTimeSeconds.bind fun n => if n < 2 ^ 64 then some n else none

/-- The address that the ledger can store. -/
def addressAt (ctx : EvalContext) : Option (List Nat) :=
  ctx.ownContractAddress.bind fun bytes =>
    if bytes.length = 32 ∧ ∀ b ∈ bytes, b < 256 then some bytes else none

/-- Null stands for a value that the source context does not have. The ledger always has one. -/
def timeNode (ctx : EvalContext) : Node := match timeAt ctx with
  | some n => .cell (countCell n)
  | none => .null

def addressNode (ctx : EvalContext) : Node :=
  match (addressAt ctx).bind fun bytes => encodeValue (.bytes 32) (.bytes 32 bytes) with
  | some c => .cell c
  | none => .null

/-- The stack below the contract state holds the effects and a query context with the address
and the time of the source context. The other items are arbitrary. -/
def Surrounds (ctx : EvalContext) (below : List (_root_.Bool × Node)) : Prop :=
  ∃ effects strong items rest, below = effects :: (strong, .array items) :: rest ∧
    items[0]? = some (addressNode ctx) ∧ items[2]? = some (timeNode ctx)

theorem child_item (items : List Node) {i : Nat} (small : i < 256) :
    child (.array items) (atom 1 i) = items[i]? := by
  simp [child, atom, Cell.position, scalar_small small, small]

/-! ### Paths from the root array -/

theorem slot_position (small : i < 256) : (slotCell i).position = some i := by
  simp [slotCell, Cell.position, scalar_small small, small]

theorem child_slot (small : i < 256) : child (.array xs) (slotCell i) = xs[i]? := by
  simp [child, slot_position small]

theorem store_slot (small : i < 256) {n v : Node} (get : xs[i]? = some n) :
    store (.array xs) (slotCell i) v = some (.array (xs.set i v)) := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp get
  simp [store, slot_position small, lt]

/-- What a read below a slot finds, on both sides. -/
theorem read_agrees (encoded : encodeState decls state = some xs)
    (found : slotOf decls name = some (i, d, s)) {tys : List Key} {inner : Shape}
    {ks : List Value} {cs : List Cell} (at_ : s.at tys = some inner)
    (keys : encodeKeys tys ks = some cs) : ∃ root, stored state d = some root ∧
      match (evaluator% treeLookup) root ks with
      | some v => ∃ n, nodeAt (.array xs) (slotCell i :: cs) = some n ∧ encodeTree inner v = some n
      | none => ∀ n, nodeAt (.array xs) (slotCell i :: cs) = some n → n = .null := by
  obtain ⟨root, node, have_, enc, get⟩ := slot_stored encoded found
  refine ⟨root, have_, ?_⟩
  have := lookup_agrees at_ enc keys
  rw [nodeAt, child_slot (slotOf_some found).2.2.2, get]
  exact this

/-- What a change below a slot does, on both sides. -/
theorem slot_change (encoded : encodeState decls state = some xs)
    (found : slotOf decls name = some (i, d, s)) {tys : List Key} {inner : Shape}
    {ks : List Value} {cs : List Cell} {F : LedgerValue → Option LedgerValue}
    {f : Node → Option Node} (at_ : s.at tys = some inner)
    (same : ∀ v n, encodeTree inner v = some n → match F v with
      | some v' => ∃ n', f n = some n' ∧ encodeTree inner v' = some n'
      | none => f n = none)
    (empty : f .null = none) (keys : encodeKeys tys ks = some cs) :
    ∃ root, stored state d = some root ∧ match treeChange F root ks with
      | some root' => ∃ n, nodeChange f (.array xs) (slotCell i :: cs) =
          some (.array (xs.set i n)) ∧ encodeTree s root' = some n
      | none => nodeChange f (.array xs) (slotCell i :: cs) = none := by
  obtain ⟨root, node, have_, enc, get⟩ := slot_stored encoded found
  refine ⟨root, have_, ?_⟩
  have small := (slotOf_some found).2.2.2
  have := change_agrees at_ same empty enc keys
  revert this
  rw [nodeChange, child_slot small, get, Option.bind_some]
  cases treeChange F root ks with
  | none => intro this; simp only [this, Option.bind_none]
  | some root' =>
    rintro ⟨n, ran, enc⟩
    exact ⟨n, by rw [ran]; exact store_slot small get, enc⟩

/-! ### Instruction sequences -/

variable {below : List (_root_.Bool × Node)} {events : List Node}

theorem descend_down (ks : List Cell) (strong : _root_.Bool) (n : Node)
    (st : List (_root_.Bool × Node)) :
    descend Bool.false ks (strong, n) st = (nodeAt n ks).map fun r => (strong, r) :: st := by
  induction ks generalizing n with
  | nil => rfl
  | cons k ks ih =>
    unfold descend nodeAt
    cases child n k with
    | none => rfl
    | some c => exact ih c

private theorem ascend_succ (m : Nat) (x : _root_.Bool × Node)
    (st : List (_root_.Bool × Node)) : ascend (m + 1) x st = (ascend m x st).bind fun r =>
      match r with
      | y :: rest => ascend 1 y rest
      | [] => none := by
  induction m generalizing x st with
  | zero => rfl
  | succ m ih =>
    obtain ⟨strong, v⟩ := x
    match st with
    | (_, .cell k) :: (strong', container) :: rest =>
      rw [ascend, ascend]
      cases store container k v with
      | none => rfl
      | some next => exact ih _ _
    | [] => rfl
    | [(_, .cell _)] => rfl
    | (_, .null) :: _ => rfl
    | (_, .map _) :: _ => rfl
    | (_, .array _) :: _ => rfl

theorem descend_top {path : _root_.Bool} {ks : List Cell} {strong : _root_.Bool} {n : Node}
    {st r : List (_root_.Bool × Node)} (found : descend path ks (strong, n) st = some r) :
    ∃ c rest, r = (strong, c) :: rest := by
  induction ks generalizing n st with
  | nil => cases found; exact ⟨_, _, rfl⟩
  | cons k ks ih =>
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    exact ih found

/-- Going down a path, changing the last node and going back up changes the root. -/
theorem descend_ascend (f : Node → Option Node) (ks : List Cell) (n : Node)
    (st : List (_root_.Bool × Node)) :
    ((descend Bool.true ks (Bool.true, n) st).bind fun r => match r with
      | (_, c) :: rest => (f c).bind fun c' => ascend ks.length (Bool.true, c') rest
      | [] => none) = (nodeChange f n ks).map fun n' => (Bool.true, n') :: st := by
  induction ks generalizing n st with
  | nil => cases h : f n <;> simp [descend, nodeChange, ascend, h]
  | cons k ks ih =>
    unfold descend nodeChange
    cases child n k with
    | none => rfl
    | some c =>
      have next := ih c ((Bool.false, .cell k) :: (Bool.true, n) :: st)
      simp only [Option.bind_eq_bind, Option.bind_some, ite_true] at next ⊢
      cases down : descend Bool.true ks (Bool.true, c)
          ((Bool.false, .cell k) :: (Bool.true, n) :: st) with
      | none =>
        rw [down, Option.bind_none] at next
        cases changed : nodeChange f c ks <;> simp [changed] at next ⊢
      | some r =>
        obtain ⟨last, rest, rfl⟩ := descend_top down
        rw [down, Option.bind_some] at next
        dsimp only at next
        simp only [Option.bind_some]
        cases ran : f last with
        | none =>
          rw [ran, Option.bind_none] at next
          cases changed : nodeChange f c ks <;> simp [changed] at next ⊢
        | some c' =>
          rw [ran, Option.bind_some] at next
          rw [Option.bind_some, List.length_cons, ascend_succ, next]
          cases nodeChange f c ks with
          | none => rfl
          | some c'' =>
            simp only [Option.map_some, Option.bind_some, ascend]
            cases store n k c'' <;> rfl

/-- Leave the root in place and put the node at a path on top. -/
theorem open_run (n : Node) (ks : List Cell) :
    run [.dup, .index Bool.false ks] ⟨(Bool.true, n) :: below, events, 0⟩ =
      (nodeAt n ks).map fun r => ⟨(Bool.true, r) :: (Bool.true, n) :: below, events, 0⟩ := by
  simp only [run, List.foldlM_cons, List.foldlM_nil, step, perform, Option.bind_eq_bind,
    Option.bind_some, descend_down, Option.map_map]
  cases nodeAt n ks <;> rfl

/-- The index instruction of a change. A change of a whole slot needs none. -/
def enter (parents : List Cell) : List Op :=
  if parents = [] then [] else [.index Bool.true parents]

private theorem enter_run (n : Node) (ks : List Cell) :
    run (enter ks) ⟨(Bool.true, n) :: below, events, 0⟩ =
      (descend Bool.true ks (Bool.true, n) below).map fun st => ⟨st, events, 0⟩ := by
  unfold enter
  split
  · rename_i h; subst h; rfl
  · simp only [run, List.foldlM_cons, List.foldlM_nil, step, perform, Option.bind_eq_bind]
    cases descend Bool.true ks (Bool.true, n) below <;> rfl

/-- Instructions that change the top node, between `enter` and the insertions. -/
theorem change_run {f : Node → Option Node} {body : List Op} {ks : List Cell} (n : Node)
    (does : ∀ c rest, run body ⟨(Bool.true, c) :: rest, events, 0⟩ =
      (f c).bind fun c' => (ascend ks.length (Bool.true, c') rest).map (⟨·, events, 0⟩)) :
    run (enter ks ++ body) ⟨(Bool.true, n) :: below, events, 0⟩ =
      (nodeChange f n ks).map fun n' => ⟨(Bool.true, n') :: below, events, 0⟩ := by
  rw [run_append, enter_run]
  have whole := descend_ascend f ks n below
  cases down : descend Bool.true ks (Bool.true, n) below with
  | none =>
    rw [down, Option.bind_none] at whole
    cases changed : nodeChange f n ks <;> simp [changed] at whole ⊢
  | some r =>
    obtain ⟨c, rest, rfl⟩ := descend_top down
    rw [down, Option.bind_some] at whole
    have := congrArg (Option.map fun st => (⟨st, events, 0⟩ : Machine)) whole
    rw [Option.map_map] at this
    rw [Option.map_some, Option.bind_some, does]
    refine Eq.trans ?_ this
    dsimp only
    cases f c <;> rfl

private theorem insert_run (count : Nat) (x : _root_.Bool × Node)
    (rest : List (_root_.Bool × Node)) :
    run [.insert count] ⟨x :: rest, events, 0⟩ = (ascend count x rest).map (⟨·, events, 0⟩) := by
  simp only [run, List.foldlM_cons, List.foldlM_nil, step, perform, Option.bind_eq_bind]
  cases ascend count x rest <;> rfl

/-- Store a value under the last key. -/
theorem write_run {value : List Op} {v : Node} (parents : List Cell) (last : Cell) (n : Node)
    (pushes : ∀ st, run value ⟨st, events, 0⟩ = some ⟨(Bool.true, v) :: st, events, 0⟩) :
    run (enter parents ++ (.push Bool.false (.cell last) :: (value ++
      [.insert (parents.length + 1)]))) ⟨(Bool.true, n) :: below, events, 0⟩ =
      (nodeChange (store · last v) n parents).map fun n' =>
        ⟨(Bool.true, n') :: below, events, 0⟩ := by
  refine change_run n fun c rest => ?_
  rw [run_cons]
  simp only [step, perform, Option.bind_some, run_append, pushes, insert_run, ascend]
  cases store c last v <;> rfl

/-- Remove the last key. -/
def removeKey (k : Cell) : Node → Option Node
  | .map entries => some (.map (entries.filter fun e => !(e.1 == k)))
  | _ => none

theorem remove_run (parents : List Cell) (last : Cell) (n : Node) :
    run (enter parents ++ [.push Bool.false (.cell last), .remove, .insert parents.length])
      ⟨(Bool.true, n) :: below, events, 0⟩ =
      (nodeChange (removeKey last) n parents).map fun n' =>
        ⟨(Bool.true, n') :: below, events, 0⟩ := by
  refine change_run n fun c rest => ?_
  rw [run_cons]
  change run [.remove, .insert parents.length] _ = _
  rw [run_cons]
  cases c with
  | «map» entries => exact insert_run ..
  | _ => rfl

/-- Change a count in place. -/
def bumpCount (subtract : _root_.Bool) (amount : Nat) : Node → Option Node
  | .cell ⟨_, [v]⟩ => (adjusted subtract v.val amount).map fun n => .cell (countCell n)
  | _ => none

theorem bump_run (subtract : _root_.Bool) (amount : Nat) (ks : List Cell) (n : Node) :
    run (enter ks ++ [.bump subtract amount, .insert ks.length])
      ⟨(Bool.true, n) :: below, events, 0⟩ =
      (nodeChange (bumpCount subtract amount) n ks).map fun n' =>
        ⟨(Bool.true, n') :: below, events, 0⟩ := by
  refine change_run n fun c rest => ?_
  rw [run_cons]
  match c with
  | .cell ⟨_, [v]⟩ =>
    simp only [step, perform, bumpCount]
    cases adjusted subtract v.val amount with
    | none => rfl
    | some _ => exact insert_run ..
  | .cell ⟨_, []⟩ | .cell ⟨_, _ :: _ :: _⟩ | .null | .map _ | .array _ => rfl

def boundCount (bound : CounterBound) (limit : Scalar) : Node → Option Node
  | .cell ⟨tags, [v]⟩ =>
    if v.val < 2 ^ 64 ∧ limit.val < 2 ^ 64 then
      let keep := match bound with
        | .raiseTo => decide (limit.val < v.val)
        | .lowerTo => decide (v.val < limit.val)
      some (if keep then .cell ⟨tags, [v]⟩ else .cell ⟨[scalar 8], [limit]⟩)
    else none
  | _ => none

def boundOps (bound : CounterBound) (limit : Scalar) (n : Nat) : List Op :=
  let copies : List Op := match bound with
    | .raiseTo => [.dup, .copy 2]
    | .lowerTo => [.copy 1, .copy 1]
  [.push Bool.true (.cell ⟨[scalar 8], [limit]⟩)] ++ copies ++
    [.less, .branch 1, .swap, .pop, .insert n]

theorem bound_run (bound : CounterBound) (limit : Scalar) (ks : List Cell) (n : Node) :
    run (enter ks ++ boundOps bound limit ks.length)
      ⟨(Bool.true, n) :: below, events, 0⟩ =
      (nodeChange (boundCount bound limit) n ks).map fun n' =>
        ⟨(Bool.true, n') :: below, events, 0⟩ := by
  refine change_run n fun c rest => ?_
  match c with
  | .cell ⟨tags, [v]⟩ =>
    cases bound with
    | raiseTo =>
      change run [.less, .branch 1, .swap, .pop, .insert ks.length]
        ⟨(Bool.true, .cell ⟨tags, [v]⟩) :: (Bool.true, .cell ⟨[scalar 8], [limit]⟩) ::
         (Bool.true, .cell ⟨[scalar 8], [limit]⟩) :: (Bool.true, .cell ⟨tags, [v]⟩) :: rest,
          events, 0⟩ = _
      rw [run_cons]
      simp only [step, perform, boundCount]
      by_cases fits : v.val < 2 ^ 64 ∧ limit.val < 2 ^ 64
      · simp only [fits.1, fits.2, and_self, ite_true, Option.bind_some]
        cases decide (limit.val < v.val) <;> exact insert_run ..
      · have reverse := mt And.symm fits
        simp only [fits, reverse, ite_false, Option.bind_none]
    | lowerTo =>
      change run [.less, .branch 1, .swap, .pop, .insert ks.length]
        ⟨(Bool.true, .cell ⟨[scalar 8], [limit]⟩) :: (Bool.true, .cell ⟨tags, [v]⟩) ::
         (Bool.true, .cell ⟨[scalar 8], [limit]⟩) :: (Bool.true, .cell ⟨tags, [v]⟩) :: rest,
          events, 0⟩ = _
      rw [run_cons]
      simp only [step, perform, boundCount]
      by_cases fits : v.val < 2 ^ 64 ∧ limit.val < 2 ^ 64
      · simp only [fits]
        cases decide (v.val < limit.val) <;> exact insert_run ..
      · simp only [fits, ite_false, Option.bind_none]
  | .cell ⟨_, []⟩ | .cell ⟨_, _ :: _ :: _⟩ | .null | .map _ | .array _ => cases bound <;> rfl

/-! ### Lists -/

/-- An encoded list is a node of its entries. -/
theorem list_value {tys : List Ty} {v : LedgerValue} {n : Node}
    (enc : encodeTree (.list tys) v = some n) :
      ∃ entries, v = .list entries ∧ entries.length < 2 ^ 64 ∧
        listNode (fun vs => (encodeFields tys vs).map .cell) entries = some n := by
  cases v <;> simp only [encodeTree, reduceCtorEq] at enc
  rw [Option.ite_none_right_eq_some] at enc
  exact ⟨_, rfl, enc⟩

/-- The third node of a list counts its entries. -/
theorem list_count {item : List Value → Option Node} {entries : List (List Value)} {n : Node}
    (found : listNode item entries = some n) :
    child n (atom 1 2) = some (.cell (countCell entries.length)) := by
  cases entries with
  | nil => cases found; rfl
  | cons vs rest =>
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
    rfl

/-- Replace a list node by its tail. An empty list has a null head and stays as it is. -/
def dropHead (n : Node) : Option Node :=
  (child n (atom 1 0)).bind fun head => head.code.bind fun code =>
    if (scalar code).val = 0 then child n (atom 1 1) else some n

theorem drop_run (ks : List Cell) (n : Node) :
    run (enter ks ++ [.dup, .index Bool.false [atom 1 0], .typeOf, .branch 1,
      .index Bool.false [atom 1 1], .insert ks.length]) ⟨(Bool.true, n) :: below, events, 0⟩ =
      (nodeChange dropHead n ks).map fun n' => ⟨(Bool.true, n') :: below, events, 0⟩ := by
  refine change_run n fun c rest => ?_
  unfold dropHead
  simp only [run_cons, step, perform, Option.bind_some, descend]
  cases child c (atom 1 0) with
  | none => rfl
  | some head =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, Bool.false_eq_true,
      ite_false, run_cons, step, perform]
    cases head.code with
    | none => rfl
    | some code =>
      by_cases zero : (scalar code).val = 0
      · simp only [Cell.branchSkip, zero, ite_true, Option.map_some, Option.bind_some, run_cons, step, perform,
          descend, Option.bind_eq_bind, Bool.false_eq_true, ite_false]
        cases child c (atom 1 1) with
        | none => rfl
        | some tail => exact insert_run ..
      · simp only [Cell.branchSkip, zero, ite_false, Option.map_some, Option.bind_some, run_cons, step, perform]
        exact insert_run ..

/-- Put a head before a list node and count it. -/
def addHead (head n : Node) : Option Node :=
  (child n (atom 1 2)).bind fun count => (bumpCount Bool.false 1 count).map fun next =>
    .array [head, n, next]

theorem add_run (head : Node) (ks : List Cell) (n : Node) :
    run (enter ks ++ [.dup, .index Bool.false [atom 1 2], .bump Bool.false 1,
      .push Bool.true (.array [head, .null, .null]), .swap, .push Bool.false (.cell (atom 1 2)),
      .swap, .insert 1, .swap, .push Bool.false (.cell (atom 1 1)), .swap,
      .insert (ks.length + 1)]) ⟨(Bool.true, n) :: below, events, 0⟩ =
      (nodeChange (addHead head) n ks).map fun n' => ⟨(Bool.true, n') :: below, events, 0⟩ := by
  refine change_run n fun c rest => ?_
  unfold addHead
  simp only [run_cons, step, perform, Option.bind_some, descend]
  cases child c (atom 1 2) with
  | none => rfl
  | some count =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, Bool.false_eq_true,
      ite_false]
    match count with
    | .cell ⟨_, [v]⟩ =>
      simp only [bumpCount, run_cons, step, perform]
      cases adjusted Bool.false v.val 1 with
      | none => rfl
      | some _ => exact insert_run ..
    | .cell ⟨_, []⟩ | .cell ⟨_, _ :: _ :: _⟩ | .null | .map _ | .array _ => rfl

end Noctium.EffectCall
