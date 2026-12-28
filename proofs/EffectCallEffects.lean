import proofs.EffectCallPieces

/-! Each state effect runs in the source exactly when its instructions run in the ledger VM,
provided the wires carry the values that the effect reads. One rule covers each family:
scalar reads, membership, sizes, and changes below a declared state. -/
namespace Noctium.EffectCall

open Verification Verification.NativeRelation
open OpenZeppelinPort.ConfidentialTokenNative
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)

/-! ### Compilation -/

/-- The instructions of one effect, its read and the operands that it evaluates. -/
structure Piece where
  gets : Option Read := none
  used : Cells := {}
  syms : List Sym := []

def slotSym (i : Nat) : SymCell := ⟨[scalar 1], [lit i]⟩

/-- The kinds of state that an effect can address at a path of this length. -/
inductive Reach where
  | cell | flat | tree | whole | removal

def Reach.admits (r : Reach) (depth : Nat) : StateKind → _root_.Bool
  | .cell _ => (r matches .cell)
  | .map .. => match r with
    | .flat => depth = 1
    | .whole => depth = 0
    | .removal => depth = 1
    | _ => Bool.false
  | .tree _ => match r with
    | .tree | .whole | .removal => Bool.true
    | _ => Bool.false
  | _ => Bool.false

/-- The slot of a state and the shape that a typed path reaches below it. -/
def place (decls : List StateDecl) (name : String) (r : Reach) (tys : List Key) :
    Option (Nat × Shape) := do
  let (i, d, s) ← slotOf decls name
  guard (r.admits tys.length d.kind)
  return (i, ← s.at tys)

def load (full : List SymCell) (rest : List Sym) : List Sym :=
  .dup :: .index Bool.false full :: rest

/-- Follow all keys but the last, change the container and store it back. -/
def change (full : List SymCell) (body : SymCell → List Sym) (count : Nat) : Option (List Sym) := do
  let last ← full.getLast?
  let parents := full.dropLast
  return (if parents = [] then [] else [.index Bool.true parents]) ++
    (body last ++ [.insert count])

def put (full : List SymCell) (value : List Sym) : Option (List Sym) :=
  change full (fun last => .push Bool.false last :: value) full.length

/-- A new container or null value from its type tag. -/
def fresh (tag : Nat) : List Sym := [.push Bool.false ⟨[fieldTag], [lit tag]⟩, .new]

def bitSym (a : Operand) : SymCell := ⟨[scalar 1], [⟨a, Bool.true⟩]⟩
def countSym (a : Operand) : SymCell := ⟨[scalar 8], [⟨a, Bool.false⟩]⟩

def Rep.operand : Rep → Option Operand
  | .field a => some a
  | _ => none

def loadScalar (steps : List Step) (decls : List StateDecl) (name dst : String) (r : Reach)
    (used : Cells) (ty : Ty) : Option Piece := do
  let (i, s) ← place decls name r used.tys
  guard (s = .scalar ty)
  let got ← readOf steps dst ty
  let c ← cellOf ty got.rep
  return ⟨some got, used, load (slotSym i :: used.cells) [.popeq Bool.false c]⟩

def loadMember (steps : List Step) (decls : List StateDecl) (name dst : String) (r : Reach)
    (used : Cells) : Option Piece := do
  let (i, _) ← place decls name r used.tys
  guard (used.cells ≠ [])
  let full := slotSym i :: used.cells
  let last ← full.getLast?
  let got ← readOf steps dst .bool
  let a ← Rep.operand got.rep
  return ⟨some got, used, load full.dropLast
    [.push Bool.false last, .member, .popeq Bool.false (bitSym a)]⟩

def loadSize (steps : List Step) (decls : List StateDecl) (name dst : String) (used : Cells) :
    Option Piece := do
  let (i, s) ← place decls name .whole used.tys
  guard (s matches .map ..)
  let got ← readOf steps dst (.uint (2 ^ 64 - 1))
  let a ← Rep.operand got.rep
  return ⟨some got, used, load (slotSym i :: used.cells) [.size, .popeq Bool.false (countSym a)]⟩

def loadEmpty (steps : List Step) (decls : List StateDecl) (name dst : String) (used : Cells) :
    Option Piece := do
  let (i, s) ← place decls name .whole used.tys
  guard (s matches .map ..)
  let got ← readOf steps dst .bool
  let a ← Rep.operand got.rep
  return ⟨some got, used, load (slotSym i :: used.cells)
    [.size, .push Bool.false ⟨[scalar 8], [lit 0]⟩, .same, .popeq Bool.true (bitSym a)]⟩

def loadCount (steps : List Step) (decls : List StateDecl) (name dst : String) (used : Cells) :
    Option Piece := do
  let (i, s) ← place decls name .tree used.tys
  guard (s = .counter)
  let got ← readOf steps dst (.uint (2 ^ 64 - 1))
  let a ← Rep.operand got.rep
  return ⟨some got, used, load (slotSym i :: used.cells) [.popeq Bool.false (countSym a)]⟩

/-- Compare a count with a located limit. -/
def loadLess (steps : List Step) (decls : List StateDecl) (name dst : String) (used : Cells)
    (limit : Operand) (more : Cells) : Option Piece := do
  let (i, s) ← place decls name .tree used.tys
  guard (s = .counter)
  let got ← readOf steps dst .bool
  let a ← Rep.operand got.rep
  return ⟨some got, ⟨[], used.cells ++ more.cells, used.rows ++ more.rows, used.bits ++ more.bits⟩,
    load (slotSym i :: used.cells)
      [.push Bool.false (countSym limit), .less, .popeq Bool.false (bitSym a)]⟩

/-- The key of an item in a list node. -/
def itemSym (i : Nat) : SymCell := ⟨[scalar 1], [lit i]⟩

def loadLength (steps : List Step) (decls : List StateDecl) (name dst : String) (used : Cells) :
    Option Piece := do
  let (i, s) ← place decls name .tree used.tys
  guard (s matches .list ..)
  let got ← readOf steps dst (.uint (2 ^ 64 - 1))
  let a ← Rep.operand got.rep
  return ⟨some got, used, load (slotSym i :: used.cells)
    [.index Bool.false [itemSym 2], .popeq Bool.false (countSym a)]⟩

/-- Compare the block time with a located deadline. The deadline is pushed first when it is the
left operand, and the context is then one place deeper. -/
def timeSyms (before : _root_.Bool) (limit a : Operand) : List Sym :=
  (if before then
    [.copy 2, .index Bool.false [itemSym 2], .push Bool.false (countSym limit)]
  else [.push Bool.false (countSym limit), .copy 3, .index Bool.false [itemSym 2]]) ++
    [.less, .popeq Bool.false (bitSym a)]

def loadTime (steps : List Step) (dst : String) (before : _root_.Bool) (limit : Operand)
    (more : Cells) : Option Piece := do
  let got ← readOf steps dst .bool
  let a ← Rep.operand got.rep
  return ⟨some got, more, timeSyms before limit a⟩

def loadAddress (steps : List Step) (dst : String) : Option Piece := do
  let got ← readOf steps dst (.bytes 32)
  let c ← cellOf (.bytes 32) got.rep
  return ⟨some got, {}, [.copy 2, .index Bool.false [itemSym 0], .popeq Bool.false c]⟩

/-- Change the node at a path in place. The instructions depend on the length of the path. -/
def revise (decls : List StateDecl) (name : String) (used more : Cells)
    (admits : Shape → _root_.Bool) (body : Nat → List Sym) : Option Piece := do
  let (i, s) ← place decls name .tree used.tys
  guard (admits s)
  return ⟨none, ⟨[], used.cells ++ more.cells, used.rows ++ more.rows, used.bits ++ more.bits⟩,
    .index Bool.true (slotSym i :: used.cells) :: body (used.cells.length + 1)⟩

def boundSyms (bound : CounterBound) (a : Operand) (n : Nat) : List Sym :=
  let copies : List Sym := match bound with
    | .raiseTo => [.dup, .copy 2]
    | .lowerTo => [.copy 1, .copy 1]
  [.push Bool.true (countSym a)] ++ copies ++ [.less, .branch 1, .swap, .pop, .insert n]

/-- Replace a list by its tail. The branch keeps a list whose head is null. -/
def popSyms (n : Nat) : List Sym :=
  [.dup, .index Bool.false [itemSym 0], .typeOf, .branch 1, .index Bool.false [itemSym 1],
    .insert n]

/-- Build a list node from a head, the old list and its length plus one. -/
def pushSyms (head : SymCell) (n : Nat) : List Sym :=
  [.dup, .index Bool.false [itemSym 2], .bump Bool.false (.immediate (scalar 1)), .first head,
    .swap, .push Bool.false (itemSym 2), .swap, .insert 1, .swap, .push Bool.false (itemSym 1),
    .swap, .insert (n + 1)]

/-- Store a value of the given shape at a path. -/
def store? (decls : List StateDecl) (name : String) (r : Reach) (used : Cells)
    (admits : Shape → _root_.Bool) (value : List Sym) (more : Cells := {}) : Option Piece := do
  let (i, s) ← place decls name r used.tys
  guard (admits s)
  let syms ← put (slotSym i :: used.cells) value
  return ⟨none, ⟨[], used.cells ++ more.cells, used.rows ++ more.rows,
    used.bits ++ more.bits⟩, syms⟩

def storeScalar (decls : List StateDecl) (name : String) (r : Reach) (used value : Cells)
    (ty : Ty) : Option Piece :=
  store? decls name r used (· = .scalar ty) (value.cells.map (.push Bool.true)) value

/-- Store a record of the declared type at a path. -/
def storeRecord (decls : List StateDecl) (name : String) (used : Cells) (value : Joined)
    (type : Types.CompositeType) : Option Piece := do
  store? decls name .tree used (· = .record type value.tys)
    (value.value.cells.map (.push Bool.true)) value.value

/-- Remove the last key of a path. -/
def dropKey (decls : List StateDecl) (name : String) (r : Reach) (used : Cells) :
    Option Piece := do
  let (i, _) ← place decls name r used.tys
  guard (used.cells ≠ [])
  let syms ← change (slotSym i :: used.cells) (fun last => [.push Bool.false last, .remove])
    used.cells.length
  return ⟨none, used, syms⟩

/-- The rows and instructions of one effect. An effect that has none is not supported. -/
def compileEffect (steps : List Step) (decls : List StateDecl) (Γ : Symbols) :
    Effect → Option Piece
  | .readCell name dst ty => loadScalar steps decls name dst .cell {} ty
  | .readMap name dst _ ty key => do
    loadScalar steps decls name dst .flat (← locateCell steps Γ key) ty
  | .readPath name dst keys ty => do
    loadScalar steps decls name dst .tree (← locateKeys steps Γ keys) ty
  | .readMember name dst _ ty key => do
    let used ← locateCell steps Γ key
    guard ((← place decls name .flat used.tys).2 = .scalar ty)
    loadMember steps decls name dst .flat used
  | .memberPath name dst keys => do
    loadMember steps decls name dst .tree (← locateKeys steps Γ keys)
  | .mapSize name dst keys => do loadSize steps decls name dst (← locateKeys steps Γ keys)
  | .mapIsEmpty name dst keys => do loadEmpty steps decls name dst (← locateKeys steps Γ keys)
  | .counterRead name dst keys => do loadCount steps decls name dst (← locateKeys steps Γ keys)
  | .counterLessThan name dst keys limit => do
    let used ← locateKeys steps Γ keys
    let (a, more) ← locateWord steps Γ limit
    loadLess steps decls name dst used a more
  | .counterBound name keys bound threshold => do
    let used ← locateKeys steps Γ keys
    let (a, more) ← locateWord steps Γ threshold
    revise decls name used more (· = .counter) (boundSyms bound a)
  | .counterAdjust name keys subtract amount => do
    let used ← locateKeys steps Γ keys
    let (a, more) ← locateWord steps Γ amount
    revise decls name used more (· = .counter) fun n => [.bump subtract a, .insert n]
  | .writeCell name ty value => do
    storeScalar decls name .cell {} (← locateCell steps Γ value) ty
  | .writeMap name _ ty key value => do
    storeScalar decls name .flat (← locateCell steps Γ key) (← locateCell steps Γ value) ty
  | .insertPath name keys ty value | .writePath name keys ty value => do
    storeScalar decls name .tree (← locateKeys steps Γ keys) (← locateCell steps Γ value) ty
  | .setInsert name keys => do
    store? decls name .tree (← locateKeys steps Γ keys) (· = .null) (fresh 1)
  | .emptyMapPath name keys => do
    store? decls name .whole (← locateKeys steps Γ keys) (· matches .map ..) (fresh 2)
  | .counterReset name keys => do
    store? decls name .tree (← locateKeys steps Γ keys) (· = .counter)
      [.push Bool.true ⟨[scalar 8], [lit 0]⟩]
  | .listLength name dst keys => do loadLength steps decls name dst (← locateKeys steps Γ keys)
  | .listPushFront name keys _ items => do
    let used ← locateKeys steps Γ keys
    let value ← locateFields steps Γ items
    guard (value.tys ≠ [])
    revise decls name used value.value (· = .list value.tys)
      (pushSyms value.whole)
  | .listPopFront name keys => do
    revise decls name (← locateKeys steps Γ keys) {} (· matches .list ..) popSyms
  | .listReset name keys => do
    store? decls name .tree (← locateKeys steps Γ keys) (· matches .list ..) [.vacant]
  | .blockTimeCompare dst before deadline => do
    let (a, more) ← locateWord steps Γ deadline
    loadTime steps dst before a more
  | .readContractAddress dst => loadAddress steps dst
  | .removePath name keys => do dropKey decls name .removal (← locateKeys steps Γ keys)
  | .readRecordMap name dst ty values keys => do
    loadScalar steps decls name dst .tree (← locateEntry steps Γ keys values) ty
  | .memberRecordMap name dst values keys | .memberRecordSet name dst keys values => do
    loadMember steps decls name dst .tree (← locateEntry steps Γ keys values)
  | .writeRecordMap name values ty value keys => do
    storeScalar decls name .tree (← locateEntry steps Γ keys values) (← locateCell steps Γ value)
      ty
  | .writeRecordMapComposite name type values items keys => do
    storeRecord decls name (← locateEntry steps Γ keys values) (← locateFields steps Γ items) type
  | .writeCompositePath name keys type items => do
    storeRecord decls name (← locateKeys steps Γ keys) (← locateFields steps Γ items) type
  | .setInsertRecord name keys values => do
    store? decls name .tree (← locateEntry steps Γ keys values) (· = .null) (fresh 1)
  | .removeRecordMap name values keys | .removeRecordSet name keys values => do
    dropKey decls name .tree (← locateEntry steps Γ keys values)
  | .emitEvent kind payload => do
    let used ← locatePayload steps Γ kind.payloadSize payload
    let [c] := used.cells | none
    return ⟨none, used, [.record kind.tag c, .log]⟩
  | .require condition => do
    let f ← locate steps fuel Γ condition
    let a ← Rep.operand f.rep
    guard (instr (.assert a) ∈ steps)
    return ⟨none, { rows := instr (.assert a) :: f.rows, bits := a :: f.bits }, []⟩
  | _ => none

/-- The effects that read the query context. -/
def contextual : Effect → _root_.Bool
  | .blockTimeCompare .. | .readContractAddress .. => Bool.true
  | _ => Bool.false

/-! ### The statement for one effect -/

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step}
  {decls : List StateDecl} {Γ : Symbols} {env : EvalEnv} {state : LedgerState}
  {below : List (_root_.Bool × Node)} {xs : List Node}

/-- The source environment binds only names that the search knows. -/
def Known (Γ : Symbols) (env : EvalEnv) : Prop :=
  ∀ name, Γ.lookup name = none → env.lookup name = none

theorem Known.cons {Γ : Symbols} {env : EvalEnv} (known : Known Γ env) {name : String}
    {s : Ty × Rep} {v : Value} : Known ((name, s) :: Γ) ((name, v) :: env) := by
  intro other missing
  rw [List.lookup_cons] at missing ⊢
  split at missing
  · cases missing
  · exact known other missing

/-- A lookup finds nothing exactly when no entry has the name. -/
theorem lookup_missing {β : Type} {n : String} {entries : List (String × β)} :
    entries.lookup n = none ↔ n ∉ entries.map Prod.fst := by
  rw [List.lookup_eq_none_iff]
  constructor
  · intro all inside
    obtain ⟨e, there, rfl⟩ := List.mem_map.mp inside
    simpa using all e there
  · intro out e inside
    simpa using fun eq : n = e.1 => out (eq ▸ List.mem_map_of_mem (f := Prod.fst) inside)

/-- What holds before each effect. -/
structure Ready (ctx : EvalContext) (w : Witness) (steps : List Step) (decls : List StateDecl)
    (Γ : Symbols) (env : EvalEnv) (state : LedgerState) (xs : List Node) : Prop where
  modulus : ctx.modulus = Field.modulus
  defined : ∀ step ∈ steps, Defines ctx w step
  bound : Bound ctx w Γ env
  distinct : (decls.map (·.name)).Nodup
  encoded : encodeState decls state = some xs
  known : Known Γ env

abbrev Piece.ops (p : Piece) (w : Witness) : List Op := p.syms.map (·.op w)

/-- The effect ran in the source and the wires carry its read. -/
def Sourced (ctx : EvalContext) (w : Witness) (p : Piece) (effect : Effect) (env : EvalEnv)
    (state : LedgerState) : Prop :=
  Coordinates ctx ∧ ∃ env' state', act ctx env state effect = .ok (env', state') ∧
    ∀ r, p.gets = some r → ∃ u, env'.lookup r.name = some (Value.pack r.ty u) ∧
      Carried ctx w r.name r.ty u

/-- The effect ran on at least one side. The published fields are known to be the expected
instructions only once every Boolean operand is a bit, so the native side may assume that. -/
def Tried (ctx : EvalContext) (hash : Hash) (w : Witness) (steps : List Step) (p : Piece)
    (effect : Effect) (env : EvalEnv) (state : LedgerState) (m : Machine) : Prop :=
  ((∀ step ∈ steps, Holds ctx hash w step) ∧
    ((∀ s ∈ p.syms, s.Fine w) → ∃ last, run (p.ops w) m = some last)) ∨
  Sourced ctx w p effect env state

/-- The effect ran on at least one side, with every Boolean operand a bit. -/
def Went (ctx : EvalContext) (w : Witness) (p : Piece) (effect : Effect) (env : EvalEnv)
    (state : LedgerState) (m : Machine) : Prop :=
  (∃ last, run (p.ops w) m = some last) ∨ Sourced ctx w p effect env state

theorem Tried.went {p : Piece} {effect : Effect} {m : Machine}
    (tried : Tried ctx hash w steps p effect env state m) (fine : ∀ s ∈ p.syms, s.Fine w) :
    Went ctx w p effect env state m := tried.imp (fun h => h.2 fine) id

/-- The new binding of an effect, with the wires that carry it. -/
def New (ctx : EvalContext) (hash : Hash) (w : Witness) : Option Read → EvalEnv → Prop
  | none, new => new = []
  | some r, new => ∃ u, new = [(r.name, Value.pack r.ty u)] ∧ r.Has ctx hash w u

structure Ran (ctx : EvalContext) (hash : Hash) (w : Witness) (decls : List StateDecl)
    (p : Piece) (effect : Effect) (env : EvalEnv) (state : LedgerState)
    (below : List (_root_.Bool × Node)) (xs : List Node) (new : EvalEnv) (state' : LedgerState)
    (xs' : List Node) : Prop where
  source : act ctx env state effect = .ok (new ++ env, state')
  encoded : encodeState decls state' = some xs'
  fresh : New ctx hash w p.gets new
  rows : ∀ step ∈ p.used.rows, Holds ctx hash w step
  bits : ∀ a ∈ p.used.bits, a.read w.native = zero ∨ a.read w.native = one
  fine : ∀ s ∈ p.syms, s.Fine w
  moved : run (p.ops w) (holding below xs state.events) = some (holding below xs' state'.events)

/-- An effect that ran on one side ran on both. -/
abbrev Agrees (ctx : EvalContext) (hash : Hash) (w : Witness) (steps : List Step)
    (decls : List StateDecl) (p : Piece) (effect : Effect) (env : EvalEnv) (state : LedgerState)
    (below : List (_root_.Bool × Node)) (xs : List Node) : Prop :=
  Tried ctx hash w steps p effect env state (holding below xs state.events) →
    ∃ new state' xs', Ran ctx hash w decls p effect env state below xs new state' xs'

/-! ### Reads -/

theorem load_run {n : Node} {events : List Node} (path : List Cell) (rest : List Op) :
    run (.dup :: .index Bool.false path :: rest) ⟨(Bool.true, n) :: below, events, 0⟩ =
      (nodeAt n path).bind fun r =>
        run rest ⟨(Bool.true, r) :: (Bool.true, n) :: below, events, 0⟩ := by
  change run ([.dup, .index Bool.false path] ++ rest) _ = _
  rw [run_append, open_run]
  cases nodeAt n path <;> rfl

theorem popeq_run {c d : Cell} {s : _root_.Bool} {rest : List (_root_.Bool × Node)}
    {events : List Node} : run [.popeq c] ⟨(s, .cell d) :: rest, events, 0⟩ =
      if d = c then some ⟨rest, events, 0⟩ else none := by
  rw [run_cons]
  simp only [step, perform]
  split <;> rfl

/-- A read that finds one value on both sides binds the value that the wires carry. -/
private theorem settle {effect : Effect} {p : Piece} {r : Read} {raw : Value} {c d : Cell}
    {m : Machine} (reads : p.gets = some r) (kind : hosted r.ty = Bool.true)
    (modulus : ctx.modulus = Field.modulus) {u : r.ty.Denote}
    (has : r.Has ctx hash w u)
    (acted : result (act ctx env state effect) = some ((r.name, raw) :: env, state))
    (ran : run (p.ops w) m = if d = c then some m else none)
    (same : raw = Value.pack r.ty u ↔ d = c) (tried : Went ctx w p effect env state m) :
    act ctx env state effect = .ok ([(r.name, Value.pack r.ty u)] ++ env, state) ∧
      run (p.ops w) m = some m := by
  have eq : raw = Value.pack r.ty u := by
    rcases tried with ⟨last, went⟩ | ⟨_, env', state', went, back⟩
    · rw [ran, Option.ite_none_right_eq_some] at went
      exact same.mpr went.1
    · cases Except.ok.inj ((result_some.mp acted).symm.trans went)
      obtain ⟨v, at_, carries⟩ := back r reads
      rw [List.lookup_cons_self] at at_
      rw [Option.some.inj at_, carries_unique modulus kind carries has.carries]
  rw [ran, ite_eq_left (same.mp eq), ← eq]
  exact ⟨result_some.mp acted, rfl⟩

private theorem dead {effect : Effect} {p : Piece} {m : Machine}
    (acted : result (act ctx env state effect) = none) (ran : run (p.ops w) m = none)
    (tried : Went ctx w p effect env state m) : False := by
  rcases tried with ⟨last, went⟩ | ⟨_, env', state', went, _⟩
  · rw [ran] at went; cases went
  · rw [went] at acted; cases acted

theorem readOf_tried (ready : Ready ctx w steps decls Γ env state xs) {name : String} {ty : Ty}
    {r : Read} {p : Piece} {effect : Effect} {m : Machine} (found : readOf steps name ty = some r)
    (reads : p.gets = some r) (tried : Tried ctx hash w steps p effect env state m) :
    ∃ rep rows bits, r = ⟨name, ty, rep, rows, bits⟩ ∧ hosted ty = Bool.true ∧
      ∃ u, r.Has ctx hash w u := by
  have named : r.name = name ∧ r.ty = ty := by
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    exact ⟨rfl, rfl⟩
  refine readOf_sound ready.modulus ready.defined found (tried.imp And.left ?_)
  rintro ⟨_, env', _, _, back⟩
  obtain ⟨v, _, carries⟩ := back r reads
  obtain ⟨_, _, _, _, _⟩ := r
  obtain ⟨rfl, rfl⟩ := named
  exact ⟨v, carries⟩

/-- The slot, shape and keys that an effect addresses. -/
structure Placed (decls : List StateDecl) (state : LedgerState) (xs : List Node) (w : Witness)
    (name : String) (r : Reach) (used : Cells) (ks : List Value) (i : Nat) (inner : Shape)
    (d : StateDecl) (s : Shape) (root : LedgerValue) : Prop where
  slot : slotOf decls name = some (i, d, s)
  reach : r.admits used.tys.length d.kind = Bool.true
  shape : s.at used.tys = some inner
  keys : encodeKeys used.tys ks = some (used.cells.map (·.read w))
  stored : stored state d = some root

theorem place_some (encoded : encodeState decls state = some xs) {name : String} {r : Reach}
    {used : Cells} {ks : List Value} {i : Nat} {inner : Shape}
    (found : place decls name r used.tys = some (i, inner))
    (keys : encodeKeys used.tys ks = some (used.cells.map (·.read w))) :
    ∃ d s root, Placed decls state xs w name r used ks i inner d s root := by
  obtain ⟨⟨j, d, s⟩, slot, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, reach, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨t, shape, found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  obtain ⟨root, n, stored, _, _⟩ := slot_stored encoded slot
  exact ⟨d, s, root, slot, by simpa [guard] using reach, shape, keys, stored⟩

theorem slotSym_read (i : Nat) : (slotSym i).read w = slotCell i := rfl

private theorem slot_fine (i : Nat) : ∀ p ∈ (slotSym i).parts, p.Fine w := by
  simp [slotSym, lit, Part.Fine]

/-- The parts of cell operands are readable. -/
theorem fields_fine {c : SymCell} (fine : ∀ p ∈ c.parts, p.Fine w) :
    ∀ p ∈ c.fields, p.Fine w := by
  refine List.forall_mem_cons.mpr ⟨nofun, fun p inside => ?_⟩
  rcases List.mem_append.mp inside with inside | inside
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside
    exact nofun
  · exact fine p inside

theorem index_fine {path : _root_.Bool} {full : List SymCell}
    (fine : ∀ c ∈ full, ∀ p ∈ c.parts, p.Fine w) : (Sym.index path full).Fine w := by
  refine ⟨List.forall_mem_cons.mpr ⟨nofun, fun p inside => ?_⟩, trivial⟩
  obtain ⟨c, there, inside⟩ := List.mem_flatMap.mp inside
  exact fields_fine (fine c there) p inside

theorem push_fine {storage : _root_.Bool} {c : SymCell} (fine : ∀ p ∈ c.parts, p.Fine w) :
    (Sym.push storage c).Fine w :=
  ⟨List.forall_mem_cons.mpr ⟨nofun, List.forall_mem_cons.mpr ⟨nofun, fields_fine fine⟩⟩, trivial⟩

theorem popeq_fine {cached : _root_.Bool} {c : SymCell} (fine : ∀ p ∈ c.parts, p.Fine w) :
    (Sym.popeq cached c).Fine w := ⟨List.forall_mem_cons.mpr ⟨nofun, fields_fine fine⟩, trivial⟩

theorem plain_fine {s : Sym} (none_ : ∀ p ∈ s.fields, p.flag = Bool.false)
    (small : s.Small w := by exact trivial) : s.Fine w :=
  ⟨fun p inside flag => absurd ((none_ p inside).symm.trans flag) nofun, small⟩

theorem item_fine (i : Nat) : (Sym.index Bool.false [itemSym i]).Fine w :=
  index_fine (by simp [itemSym, lit, Part.Fine])

theorem first_fine {c : SymCell} (fine : ∀ p ∈ c.parts, p.Fine w) : (Sym.first c).Fine w := by
  refine ⟨List.forall_mem_cons.mpr ⟨nofun, List.forall_mem_cons.mpr ⟨nofun,
    List.forall_mem_cons.mpr ⟨nofun, List.forall_mem_append.mpr ⟨fields_fine fine, ?_⟩⟩⟩⟩, trivial⟩
  simp [lit, Part.Fine]

theorem full_fine {used : Cells} (ok : used.Ok ctx hash w) (i : Nat) :
    ∀ c ∈ slotSym i :: used.cells, ∀ p ∈ c.parts, p.Fine w :=
  List.forall_mem_cons.mpr ⟨slot_fine i, ok.fine⟩

theorem load_fine {full : List SymCell} {rest : List Sym}
    (fine : ∀ c ∈ full, ∀ p ∈ c.parts, p.Fine w) (more : ∀ s ∈ rest, s.Fine w) :
    ∀ s ∈ load full rest, s.Fine w :=
  List.forall_mem_cons.mpr ⟨plain_fine (by simp [Sym.fields, lit]),
    List.forall_mem_cons.mpr ⟨index_fine fine, more⟩⟩

/-- The value that a scalar read binds. -/
def scalarAt (ctx : EvalContext) (root : LedgerValue) (ks : List Value) (ty : Ty) :
    Option ty.Denote :=
  match (evaluator% treeLookup) root ks with
  | some (.scalar raw) => (raw.as ty).bind fun t =>
    if (evaluator% canonical) ctx ty t then some t else none
  | _ => none

theorem loadScalar_agrees (ready : Ready ctx w steps decls Γ env state xs) {name dst : String}
    {r : Reach} {used : Cells} {ks : List Value} {ty : Ty} {p : Piece} {effect : Effect}
    (compiled : loadScalar steps decls name dst r used ty = some p) (ok : used.Ok ctx hash w)
    (keys : encodeKeys used.tys ks = some (used.cells.map (·.read w)))
    (acted : ∀ i d s root, Placed decls state xs w name r used ks i (.scalar ty) d s root →
      result (act ctx env state effect) = (scalarAt ctx root ks ty).map fun t =>
        ((dst, Value.pack ty t) :: env, state)) :
    Agrees ctx hash w steps decls p effect env state below xs := by
  intro tried
  obtain ⟨⟨i, inner⟩, placed, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, shape, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨got, reads, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨c, cell_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  have shape : inner = .scalar ty := by simpa [guard] using shape
  subst shape
  obtain ⟨d, s, root, placed⟩ := place_some (state := state) ready.encoded placed keys
  obtain ⟨rep, rows, bits, rfl, kind, u, has⟩ := readOf_tried ready reads rfl tried
  obtain ⟨enc, fine⟩ := cellOf_sound cell_ has.is
  have acted := acted i d s root placed
  obtain ⟨_, stored, look⟩ := read_agrees ready.encoded placed.slot placed.shape placed.keys
  cases Option.some.inj (placed.stored.symm.trans stored)
  have ran : run (Piece.ops ⟨some ⟨dst, ty, rep, rows, bits⟩, used,
      load (slotSym i :: used.cells) [.popeq Bool.false c]⟩ w) (holding below xs state.events) =
      (nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w))).bind fun r =>
        run [.popeq (c.read w)] ⟨(Bool.true, r) :: (Bool.true, .array xs) :: below,
          state.events.map eventNode, 0⟩ := load_run ..
  have fine := load_fine (full_fine ok i) (List.forall_mem_singleton.mpr
    (popeq_fine (cached := Bool.false) fine))
  have tried := tried.went fine
  unfold scalarAt at acted
  revert look
  cases found : (evaluator% treeLookup) root ks with
  | none =>
    intro look
    rw [found] at acted
    refine (dead acted ?_ tried).elim
    rw [ran]
    cases at_ : nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w)) with
    | none => rfl
    | some n => rw [look n at_]; rfl
  | some v =>
    rintro ⟨n, at_, enc'⟩
    cases v <;> simp only [encodeTree, reduceCtorEq] at enc'
    rename_i raw
    obtain ⟨e, value, rfl⟩ := Option.map_eq_some_iff.mp enc'
    obtain ⟨t, rfl, typed, canon⟩ := encodeValue_typed (ctx := ctx) ready.modulus value
    simp only [found, typed, canon, Option.bind_some, ite_true, Option.map_some] at acted
    rw [at_, Option.bind_some, popeq_run] at ran
    obtain ⟨source, moved⟩ := settle (r := ⟨dst, ty, rep, rows, bits⟩) rfl kind ready.modulus has
      acted ran ⟨fun eq => Option.some.inj ((eq ▸ value).symm.trans enc),
        fun eq => encodeValue_inj value (eq ▸ enc)⟩ tried
    exact ⟨_, _, xs, source, ready.encoded, ⟨u, rfl, has⟩, ok.rows, ok.bits,
      fine, moved⟩

/-- The last located key and its parents, on the wires. -/
private theorem last_sym {i : Nat} {cells : List SymCell} {last : SymCell}
    (found : (slotSym i :: cells).getLast? = some last) :
    slotCell i :: cells.map (·.read w) =
      ((slotSym i :: cells).dropLast.map (·.read w)) ++ [last.read w] ∧
    last ∈ slotSym i :: cells := by
  obtain ⟨front, whole⟩ := List.getLast?_eq_some_iff.mp found
  refine ⟨?_, List.mem_of_getLast? found⟩
  rw [whole, List.dropLast_concat, ← List.map_singleton, ← List.map_append, ← whole]
  rfl

theorem operand_some {rep : Rep} {a : Operand} (found : Rep.operand rep = some a) :
    rep = .field a := by
  cases rep <;> cases found
  rfl

private theorem member_run {k c : Cell} {entries : List (Cell × Node)}
    {rest : List (_root_.Bool × Node)} {events : List Node} :
    run [.push Bool.false (.cell k), .member, .popeq c]
      ⟨(Bool.true, .map entries) :: rest, events, 0⟩ =
      if bitCell (entries.lookup k).isSome = c then some ⟨rest, events, 0⟩ else none := popeq_run

private theorem member_dead {k c : Cell} {n : Node} {rest : List (_root_.Bool × Node)}
    {events : List Node} (other : ∀ entries, n ≠ .map entries) :
    run [.push Bool.false (.cell k), .member, .popeq c] ⟨(Bool.true, n) :: rest, events, 0⟩ =
      none := by
  cases n with
  | «map» entries => exact absurd rfl (other entries)
  | _ => rfl

private theorem bit_cell {a : Operand} {b c : _root_.Bool} (at_ : a.read w.native = bit c) :
    Value.bool b = Value.pack .bool c ↔ bitCell b = (bitSym a).read w := by
  simp only [bitCell, bitSym, SymCell.read, Part.read, List.map_cons, List.map_nil, at_, Value.pack]
  cases b <;> cases c <;> simp [bit, zero_ne_one, zero_ne_one.symm]

private theorem bit_fine {a : Operand} {b : _root_.Bool} (at_ : a.read w.native = bit b) :
    ∀ p ∈ (bitSym a).parts, p.Fine w := by
  simp only [bitSym, List.mem_singleton, forall_eq, Part.Fine, Part.read, at_]
  cases b
  · exact fun _ => .inl rfl
  · exact fun _ => .inr rfl

/-- The map that a membership test reads, by all keys but the last. -/
def memberAt (root : LedgerValue) (ks : List Value) : Option _root_.Bool :=
  result ((evaluator% treeMember) root ks)

theorem loadMember_agrees (ready : Ready ctx w steps decls Γ env state xs) {name dst : String}
    {r : Reach} {used : Cells} {ks : List Value} {p : Piece} {effect : Effect}
    (compiled : loadMember steps decls name dst r used = some p) (ok : used.Ok ctx hash w)
    (keys : encodeKeys used.tys ks = some (used.cells.map (·.read w)))
    (acted : ∀ i inner d s root, Placed decls state xs w name r used ks i inner d s root →
      result (act ctx env state effect) = (memberAt root ks).map fun b =>
        ((dst, .bool b) :: env, state)) :
    Agrees ctx hash w steps decls p effect env state below xs := by
  intro tried
  obtain ⟨⟨i, inner⟩, placed, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, some_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨last, final, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨got, reads, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨a, operand, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  have some_ : used.cells ≠ [] := by simpa [guard] using some_
  obtain ⟨d, s, root, placed⟩ := place_some (state := state) ready.encoded placed keys
  obtain ⟨rep, rows, bits, rfl, kind, u, has⟩ := readOf_tried ready reads rfl tried
  cases operand_some operand
  have at_ : a.read w.native = bit u := has.is
  have acted := acted i inner d s root placed
  obtain ⟨split_, inside⟩ := last_sym (w := w) final
  obtain ⟨tp, tl, kp, kl, cp, cl, tys, rfl, cells, shape, front, one⟩ :=
    keys_last placed.shape placed.keys (by simpa using some_)
  rw [cells, ← List.cons_append] at split_
  obtain ⟨parents, same⟩ := List.append_inj' split_ rfl
  cases same
  obtain ⟨_, stored, look⟩ := read_agrees ready.encoded placed.slot shape front
  cases Option.some.inj (placed.stored.symm.trans stored)
  let piece : Piece := ⟨some ⟨dst, .bool, .field a, rows, bits⟩, used,
    load (slotSym i :: used.cells).dropLast
      [.push Bool.false last, .member, .popeq Bool.false (bitSym a)]⟩
  have ran : run (piece.ops w) (holding below xs state.events) =
      (nodeAt (.array xs) (slotCell i :: cp)).bind fun r =>
        run [.push Bool.false (.cell (last.read w)), .member, .popeq ((bitSym a).read w)]
          ⟨(Bool.true, r) :: (Bool.true, .array xs) :: below, state.events.map eventNode, 0⟩ := by
    rw [parents]
    exact load_run ..
  have fine : ∀ s ∈ piece.syms, s.Fine w :=
    load_fine (fun c m => full_fine ok i c (List.dropLast_subset _ m))
      (List.forall_mem_cons.mpr ⟨push_fine (full_fine ok i last inside),
        List.forall_mem_cons.mpr ⟨plain_fine (by simp [Sym.fields, lit]),
          List.forall_mem_singleton.mpr (popeq_fine (bit_fine at_))⟩⟩)
  have tried := Tried.went (p := piece) tried fine
  rw [memberAt, treeMember_snoc] at acted
  revert look
  cases found : (evaluator% treeLookup) root kp with
  | none =>
    intro look
    rw [found] at acted
    refine (dead (p := piece) acted ?_ tried).elim
    rw [ran]
    cases here : nodeAt (.array xs) (slotCell i :: cp) with
    | none => rfl
    | some n => rw [look n here]; rfl
  | some v =>
    rintro ⟨n, here, enc⟩
    obtain ⟨entries, nodes, rfl, rfl, eq⟩ := encodeTree_map enc
    simp only [found, Option.map_some] at acted
    rw [here, Option.bind_some, member_run] at ran
    have alike : (nodes.lookup (last.read w)).isSome = (entries.lookup kl).isSome := by
      have := entries_lookup encodeKey_beq eq one
      revert this
      cases entries.lookup kl with
      | none => intro this; rw [this]; rfl
      | some _ => rintro ⟨_, this, _⟩; rw [this]; rfl
    rw [alike] at ran
    obtain ⟨source, moved⟩ := settle (p := piece) (r := ⟨dst, .bool, .field a, rows, bits⟩) rfl
      kind ready.modulus has acted ran (bit_cell at_) tried
    exact ⟨_, _, xs, source, ready.encoded, ⟨u, rfl, has⟩, ok.rows, ok.bits, fine, moved⟩

/-! ### Sizes -/

private theorem count_inj {a : Operand} {n u : Nat} (small : n < 2 ^ 64)
    (at_ : (a.read w.native).val = u) :
    Value.uint (2 ^ 64 - 1) n = Value.pack (.uint (2 ^ 64 - 1)) u ↔
      countCell n = (countSym a).read w := by
  have wide : n < Field.modulus := Nat.lt_trans small (by decide)
  simp only [countCell, countSym, SymCell.read, Part.read, List.map_cons, List.map_nil, Value.pack,
    Value.uint.injEq, true_and, Cell.mk.injEq, List.cons.injEq, and_true]
  constructor
  · rintro rfl
    rw [← at_, scalar_val]
  · intro same
    rw [← at_, ← same, scalar_no_wrap _ wide]

private theorem count_fine (a : Operand) : ∀ p ∈ (countSym a).parts, p.Fine w := by
  simp [countSym, Part.Fine]

private theorem size_run {rest : List Op} {entries : List (Cell × Node)}
    {stack : List (_root_.Bool × Node)} {events : List Node} :
    run (.size :: rest) ⟨(Bool.true, .map entries) :: stack, events, 0⟩ =
      if entries.length < 2 ^ 64 then
        run rest ⟨(Bool.true, .cell (countCell entries.length)) :: stack, events, 0⟩ else none := by
  rw [run_cons]
  simp only [step, perform]
  split <;> rfl

private theorem is_map {s : Shape} {u : Unit}
    (shape : (guard (s matches .map ..) : Option Unit) = some u) :
    ∃ key value, s = .map key value := by
  cases s with
  | «map» key value => exact ⟨key, value, rfl⟩
  | _ => cases shape

/-- The map at a path, on both sides, with the machine at its node. -/
private theorem map_at {name : String} {r : Reach} {used : Cells} {ks : List Value} {i : Nat}
    {inner : Shape} {d : StateDecl} {s : Shape} {root : LedgerValue}
    (encoded : encodeState decls state = some xs)
    (placed : Placed decls state xs w name r used ks i inner d s root)
    (shape : ∃ key value, inner = .map key value) :
    (∃ entries nodes, (evaluator% treeLookup) root ks = some (.map entries) ∧
      nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w)) = some (.map nodes) ∧
      nodes.length = entries.length) ∨
    ((evaluator% treeLookup) root ks = none ∧
      ∀ n, nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w)) = some n → n = .null) := by
  obtain ⟨_, stored, look⟩ := read_agrees encoded placed.slot placed.shape placed.keys
  cases Option.some.inj (placed.stored.symm.trans stored)
  revert look
  cases (evaluator% treeLookup) root ks with
  | none => exact fun look => .inr ⟨rfl, look⟩
  | some v =>
    rintro ⟨n, here, enc⟩
    obtain ⟨key, value, rfl⟩ := shape
    obtain ⟨entries, nodes, rfl, rfl, eq⟩ := encodeTree_map enc
    exact .inl ⟨entries, nodes, rfl, here, entries_length eq⟩

theorem loadSize_agrees (ready : Ready ctx w steps decls Γ env state xs) {name dst : String}
    {used : Cells} {ks : List Value} {p : Piece} {effect : Effect}
    (compiled : loadSize steps decls name dst used = some p) (ok : used.Ok ctx hash w)
    (keys : encodeKeys used.tys ks = some (used.cells.map (·.read w)))
    (acted : ∀ i inner d s root, Placed decls state xs w name .whole used ks i inner d s root →
      result (act ctx env state effect) = (sizeOf root ks).map fun n =>
        ((dst, .uint (2 ^ 64 - 1) n) :: env, state)) :
    Agrees ctx hash w steps decls p effect env state below xs := by
  intro tried
  obtain ⟨⟨i, inner⟩, placed, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, shape, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨got, reads, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨a, operand, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨d, s, root, placed⟩ := place_some (state := state) ready.encoded placed keys
  obtain ⟨rep, rows, bits, rfl, kind, u, has⟩ := readOf_tried ready reads rfl tried
  cases operand_some operand
  have acted := acted i inner d s root placed
  let piece : Piece := ⟨some ⟨dst, .uint (2 ^ 64 - 1), .field a, rows, bits⟩, used,
    load (slotSym i :: used.cells) [.size, .popeq Bool.false (countSym a)]⟩
  have ran : run (piece.ops w) (holding below xs state.events) =
      (nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w))).bind fun r =>
        run [.size, .popeq ((countSym a).read w)] ⟨(Bool.true, r) :: (Bool.true, .array xs) ::
          below, state.events.map eventNode, 0⟩ := load_run ..
  have fine : ∀ s ∈ piece.syms, s.Fine w := load_fine (full_fine ok i)
    (List.forall_mem_cons.mpr ⟨plain_fine (by simp [Sym.fields, lit]),
      List.forall_mem_singleton.mpr (popeq_fine (count_fine a))⟩)
  have tried := Tried.went (p := piece) tried fine
  unfold sizeOf at acted
  rcases map_at ready.encoded placed (is_map shape) with
    ⟨entries, nodes, look, here, length⟩ | ⟨look, null⟩
  · rw [here, Option.bind_some, size_run, length] at ran
    rw [look] at acted
    dsimp only at acted
    by_cases small : entries.length < 2 ^ 64
    · rw [ite_eq_left small, popeq_run] at ran
      rw [ite_eq_left small] at acted
      obtain ⟨source, moved⟩ := settle (p := piece)
        (r := ⟨dst, .uint (2 ^ 64 - 1), .field a, rows, bits⟩) rfl kind ready.modulus has
        acted ran (count_inj small has.is.1) tried
      exact ⟨_, _, xs, source, ready.encoded, ⟨u, rfl, has⟩, ok.rows, ok.bits, fine, moved⟩
    · rw [ite_eq_right small] at ran acted
      exact (dead (p := piece) acted ran tried).elim
  · rw [look] at acted
    refine (dead (p := piece) acted ?_ tried).elim
    rw [ran]
    cases at_ : nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w)) with
    | none => rfl
    | some n => rw [null n at_]; rfl

private theorem count_zero {n : Nat} (small : n < 2 ^ 64) :
    decide (countCell 0 = countCell n) = (n == 0) := by
  have wide : n < Field.modulus := Nat.lt_trans small (by decide)
  by_cases h : n = 0
  · subst h; rfl
  · rw [beq_eq_false_iff_ne.mpr h, decide_eq_false_iff_not]
    intro same
    simp only [countCell, Cell.mk.injEq, List.cons.injEq, and_true, true_and] at same
    exact h (scalar_inj wide (by decide) same.symm)

theorem loadEmpty_agrees (ready : Ready ctx w steps decls Γ env state xs) {name dst : String}
    {used : Cells} {ks : List Value} {p : Piece} {effect : Effect}
    (compiled : loadEmpty steps decls name dst used = some p) (ok : used.Ok ctx hash w)
    (keys : encodeKeys used.tys ks = some (used.cells.map (·.read w)))
    (acted : ∀ i inner d s root, Placed decls state xs w name .whole used ks i inner d s root →
      result (act ctx env state effect) = (sizeOf root ks).map fun n =>
        ((dst, .bool (n == 0)) :: env, state)) :
    Agrees ctx hash w steps decls p effect env state below xs := by
  intro tried
  obtain ⟨⟨i, inner⟩, placed, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, shape, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨got, reads, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨a, operand, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨d, s, root, placed⟩ := place_some (state := state) ready.encoded placed keys
  obtain ⟨rep, rows, bits, rfl, kind, u, has⟩ := readOf_tried ready reads rfl tried
  cases operand_some operand
  have at_ : a.read w.native = bit u := has.is
  have acted := acted i inner d s root placed
  let piece : Piece := ⟨some ⟨dst, .bool, .field a, rows, bits⟩, used,
    load (slotSym i :: used.cells) [.size, .push Bool.false ⟨[scalar 8], [lit 0]⟩, .same,
      .popeq Bool.true (bitSym a)]⟩
  have ran : run (piece.ops w) (holding below xs state.events) =
      (nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w))).bind fun r =>
        run [.size, .push Bool.false (.cell (countCell 0)), .same, .popeq ((bitSym a).read w)]
          ⟨(Bool.true, r) :: (Bool.true, .array xs) :: below, state.events.map eventNode, 0⟩ :=
    load_run ..
  have fine : ∀ s ∈ piece.syms, s.Fine w := load_fine (full_fine ok i)
    (List.forall_mem_cons.mpr ⟨plain_fine (by simp [Sym.fields, lit]),
      List.forall_mem_cons.mpr ⟨push_fine (by simp [Part.Fine]),
        List.forall_mem_cons.mpr ⟨plain_fine (by simp [Sym.fields, lit]),
          List.forall_mem_singleton.mpr (popeq_fine (bit_fine at_))⟩⟩⟩)
  have tried := Tried.went (p := piece) tried fine
  unfold sizeOf at acted
  rcases map_at ready.encoded placed (is_map shape) with
    ⟨entries, nodes, look, here, length⟩ | ⟨look, null⟩
  · rw [here, Option.bind_some, size_run, length] at ran
    rw [look] at acted
    dsimp only at acted
    by_cases small : entries.length < 2 ^ 64
    · rw [ite_eq_left small] at ran acted
      have ran : run (piece.ops w) (holding below xs state.events) =
          if bitCell (entries.length == 0) = (bitSym a).read w then
            some (holding below xs state.events) else none := by
        rw [ran, ← count_zero small, run_cons]
        simp only [step, perform, Option.bind_some]
        rw [run_cons]
        simp only [step, perform, Option.bind_some, count_fits, true_or, ite_true]
        exact popeq_run
      obtain ⟨source, moved⟩ := settle (p := piece)
        (r := ⟨dst, .bool, .field a, rows, bits⟩) rfl kind ready.modulus has
        acted ran (bit_cell at_) tried
      exact ⟨_, _, xs, source, ready.encoded, ⟨u, rfl, has⟩, ok.rows, ok.bits, fine, moved⟩
    · rw [ite_eq_right small] at ran acted
      exact (dead (p := piece) acted ran tried).elim
  · rw [look] at acted
    refine (dead (p := piece) acted ?_ tried).elim
    rw [ran]
    cases at_ : nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w)) with
    | none => rfl
    | some n => rw [null n at_]; rfl

/-! ### Counters -/

/-- The value that a counter read binds. -/
def countAt (root : LedgerValue) (ks : List Value) : Option Nat :=
  match (evaluator% treeLookup) root ks with
  | some (.scalar (.uint m n)) => if m = 2 ^ 64 - 1 ∧ n ≤ m then some n else none
  | _ => none

theorem loadCount_agrees (ready : Ready ctx w steps decls Γ env state xs) {name dst : String}
    {used : Cells} {ks : List Value} {p : Piece} {effect : Effect}
    (compiled : loadCount steps decls name dst used = some p) (ok : used.Ok ctx hash w)
    (keys : encodeKeys used.tys ks = some (used.cells.map (·.read w)))
    (acted : ∀ i d s root, Placed decls state xs w name .tree used ks i .counter d s root →
      result (act ctx env state effect) = (countAt root ks).map fun n =>
        ((dst, .uint (2 ^ 64 - 1) n) :: env, state)) :
    Agrees ctx hash w steps decls p effect env state below xs := by
  intro tried
  obtain ⟨⟨i, inner⟩, placed, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, shape, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨got, reads, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨a, operand, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  have shape : inner = .counter := by simpa [guard] using shape
  subst shape
  obtain ⟨d, s, root, placed⟩ := place_some (state := state) ready.encoded placed keys
  obtain ⟨rep, rows, bits, rfl, kind, u, has⟩ := readOf_tried ready reads rfl tried
  cases operand_some operand
  have acted := acted i d s root placed
  let piece : Piece := ⟨some ⟨dst, .uint (2 ^ 64 - 1), .field a, rows, bits⟩, used,
    load (slotSym i :: used.cells) [.popeq Bool.false (countSym a)]⟩
  have ran : run (piece.ops w) (holding below xs state.events) =
      (nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w))).bind fun r =>
        run [.popeq ((countSym a).read w)] ⟨(Bool.true, r) :: (Bool.true, .array xs) ::
          below, state.events.map eventNode, 0⟩ := load_run ..
  obtain ⟨_, stored, look⟩ := read_agrees ready.encoded placed.slot placed.shape placed.keys
  cases Option.some.inj (placed.stored.symm.trans stored)
  have fine : ∀ s ∈ piece.syms, s.Fine w := load_fine (full_fine ok i)
    (List.forall_mem_singleton.mpr (popeq_fine (count_fine a)))
  have tried := Tried.went (p := piece) tried fine
  unfold countAt at acted
  revert look
  cases found : (evaluator% treeLookup) root ks with
  | none =>
    intro look
    rw [found] at acted
    refine (dead (p := piece) acted ?_ tried).elim
    rw [ran]
    cases at_ : nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w)) with
    | none => rfl
    | some n => rw [look n at_]; rfl
  | some v =>
    rintro ⟨n, at_, enc⟩
    rw [found] at acted
    unfold encodeTree at enc
    split at enc <;> try contradiction
    rename_i m count
    rw [Option.ite_none_right_eq_some] at enc
    obtain ⟨most, enc⟩ := enc
    cases enc
    dsimp only at acted
    rw [ite_eq_left most, Option.map_some] at acted
    obtain ⟨rfl, most⟩ := most
    rw [at_, Option.bind_some, popeq_run] at ran
    obtain ⟨source, moved⟩ := settle (p := piece)
      (r := ⟨dst, .uint (2 ^ 64 - 1), .field a, rows, bits⟩) rfl kind ready.modulus has
      acted ran (count_inj (Nat.lt_of_le_of_lt most (by decide)) has.is.1) tried
    exact ⟨_, _, xs, source, ready.encoded, ⟨u, rfl, has⟩, ok.rows, ok.bits, fine, moved⟩

theorem loadLength_agrees (ready : Ready ctx w steps decls Γ env state xs) {name dst : String}
    {used : Cells} {ks : List Value} {p : Piece} {effect : Effect}
    (compiled : loadLength steps decls name dst used = some p) (ok : used.Ok ctx hash w)
    (keys : encodeKeys used.tys ks = some (used.cells.map (·.read w)))
    (acted : ∀ i inner d s root, Placed decls state xs w name .tree used ks i inner d s root →
      result (act ctx env state effect) = (lengthAt root ks).map fun n =>
        ((dst, .uint (2 ^ 64 - 1) n) :: env, state)) :
    Agrees ctx hash w steps decls p effect env state below xs := by
  intro tried
  obtain ⟨⟨i, inner⟩, placed, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, shape, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨got, reads, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨a, operand, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨tys, rfl⟩ : ∃ tys, inner = .list tys := by
    cases inner <;> simp [guard] at shape
    exact ⟨_, rfl⟩
  obtain ⟨d, s, root, placed⟩ := place_some (state := state) ready.encoded placed keys
  obtain ⟨rep, rows, bits, rfl, kind, u, has⟩ := readOf_tried ready reads rfl tried
  cases operand_some operand
  have acted := acted i _ d s root placed
  let piece : Piece := ⟨some ⟨dst, .uint (2 ^ 64 - 1), .field a, rows, bits⟩, used,
    load (slotSym i :: used.cells)
      [.index Bool.false [itemSym 2], .popeq Bool.false (countSym a)]⟩
  have ran : run (piece.ops w) (holding below xs state.events) =
      (nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w))).bind fun r =>
        run [.index Bool.false [atom 1 2], .popeq ((countSym a).read w)] ⟨(Bool.true, r) ::
          (Bool.true, .array xs) :: below, state.events.map eventNode, 0⟩ := load_run ..
  obtain ⟨_, stored, look⟩ := read_agrees ready.encoded placed.slot placed.shape placed.keys
  cases Option.some.inj (placed.stored.symm.trans stored)
  have fine : ∀ s ∈ piece.syms, s.Fine w := load_fine (full_fine ok i)
    (List.forall_mem_cons.mpr ⟨item_fine 2, List.forall_mem_singleton.mpr
      (popeq_fine (count_fine a))⟩)
  have tried := Tried.went (p := piece) tried fine
  unfold lengthAt at acted
  revert look
  cases found : (evaluator% treeLookup) root ks with
  | none =>
    intro look
    rw [found] at acted
    refine (dead (p := piece) acted ?_ tried).elim
    rw [ran]
    cases at_ : nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w)) with
    | none => rfl
    | some n => rw [look n at_]; rfl
  | some v =>
    rintro ⟨n, at_, enc⟩
    rw [found] at acted
    obtain ⟨entries, rfl, most, node⟩ := list_value enc
    dsimp only at acted
    rw [ite_eq_left most, Option.map_some] at acted
    have count (st : List (_root_.Bool × Node)) (events : List Node) :
        run [.index Bool.false [atom 1 2], .popeq ((countSym a).read w)]
          ⟨(Bool.true, n) :: st, events, 0⟩ =
        run [.popeq ((countSym a).read w)]
          ⟨(Bool.true, .cell (countCell entries.length)) :: st, events, 0⟩ := by
      rw [run_cons]
      simp only [step, perform, descend, list_count node]
      rfl
    rw [at_, Option.bind_some, count, popeq_run] at ran
    obtain ⟨source, moved⟩ := settle (p := piece)
      (r := ⟨dst, .uint (2 ^ 64 - 1), .field a, rows, bits⟩) rfl kind ready.modulus has
      acted ran (count_inj most has.is.1) tried
    exact ⟨_, _, xs, source, ready.encoded, ⟨u, rfl, has⟩, ok.rows, ok.bits, fine, moved⟩

private theorem less_run {n : Nat} {strong : _root_.Bool} {limit a : Operand} {t : Nat}
    (small : n < 2 ^ 64) (at_ : (limit.read w.native).val = t) (most : t < 2 ^ 64)
    {stack : List (_root_.Bool × Node)} {events : List Node} :
    run [.push Bool.false (.cell ((countSym limit).read w)), .less, .popeq ((bitSym a).read w)]
      ⟨(strong, .cell (countCell n)) :: stack, events, 0⟩ =
      if bitCell (decide (n < t)) = (bitSym a).read w then some ⟨stack, events, 0⟩ else none := by
  have wide : (scalar n).val = n := scalar_no_wrap _ (Nat.lt_trans small (by decide))
  rw [run_cons]
  change run [.less, .popeq ((bitSym a).read w)] ⟨(Bool.false, .cell ((countSym limit).read w)) ::
    (strong, .cell (countCell n)) :: stack, events, 0⟩ = _
  rw [run_cons]
  simp only [step, perform, number_one, Option.bind_eq_bind, Option.pure_def, countCell, countSym, SymCell.read, Part.read, List.map_cons,
    List.map_nil, wide, small, most, ite_true, Option.bind_some, at_]
  exact popeq_run

theorem loadLess_agrees (ready : Ready ctx w steps decls Γ env state xs) {name dst : String}
    {used more : Cells} {ks : List Value} {limit : Operand} {t : Nat} {p : Piece}
    {effect : Effect} (compiled : loadLess steps decls name dst used limit more = some p)
    (ok : used.Ok ctx hash w) (extra : more.Ok ctx hash w)
    (keys : encodeKeys used.tys ks = some (used.cells.map (·.read w)))
    (at_ : (limit.read w.native).val = t) (most : t < 2 ^ 64)
    (acted : ∀ i d s root, Placed decls state xs w name .tree used ks i .counter d s root →
      result (act ctx env state effect) = (countAt root ks).map fun n =>
        ((dst, .bool (decide (n < t))) :: env, state)) :
    Agrees ctx hash w steps decls p effect env state below xs := by
  intro tried
  obtain ⟨⟨i, inner⟩, placed, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, shape, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨got, reads, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨a, operand, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  have shape : inner = .counter := by simpa [guard] using shape
  subst shape
  obtain ⟨d, s, root, placed⟩ := place_some (state := state) ready.encoded placed keys
  obtain ⟨rep, rows, bits, rfl, kind, u, has⟩ := readOf_tried ready reads rfl tried
  cases operand_some operand
  have flag : a.read w.native = bit u := has.is
  have acted := acted i d s root placed
  let piece : Piece := ⟨some ⟨dst, .bool, .field a, rows, bits⟩,
    ⟨[], used.cells ++ more.cells, used.rows ++ more.rows, used.bits ++ more.bits⟩,
    load (slotSym i :: used.cells)
      [.push Bool.false (countSym limit), .less, .popeq Bool.false (bitSym a)]⟩
  have both := (ok.append extra)
  have ran : run (piece.ops w) (holding below xs state.events) =
      (nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w))).bind fun r =>
        run [.push Bool.false (.cell ((countSym limit).read w)), .less,
          .popeq ((bitSym a).read w)] ⟨(Bool.true, r) :: (Bool.true, .array xs) ::
          below, state.events.map eventNode, 0⟩ := load_run ..
  obtain ⟨_, stored, look⟩ := read_agrees ready.encoded placed.slot placed.shape placed.keys
  cases Option.some.inj (placed.stored.symm.trans stored)
  have fine : ∀ s ∈ piece.syms, s.Fine w := load_fine (full_fine ok i)
    (List.forall_mem_cons.mpr ⟨push_fine (count_fine limit),
      List.forall_mem_cons.mpr ⟨plain_fine (by simp [Sym.fields, lit]),
        List.forall_mem_singleton.mpr (popeq_fine (bit_fine flag))⟩⟩)
  have tried := Tried.went (p := piece) tried fine
  unfold countAt at acted
  revert look
  cases found : (evaluator% treeLookup) root ks with
  | none =>
    intro look
    rw [found] at acted
    refine (dead (p := piece) acted ?_ tried).elim
    rw [ran]
    cases here : nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w)) with
    | none => rfl
    | some n => rw [look n here]; rfl
  | some v =>
    rintro ⟨n, here, enc⟩
    rw [found] at acted
    unfold encodeTree at enc
    split at enc <;> try contradiction
    rename_i m count
    rw [Option.ite_none_right_eq_some] at enc
    obtain ⟨fits, enc⟩ := enc
    cases enc
    dsimp only at acted
    rw [ite_eq_left fits, Option.map_some] at acted
    obtain ⟨rfl, fits⟩ := fits
    rw [here, Option.bind_some, less_run (Nat.lt_of_le_of_lt fits (by decide)) at_ most] at ran
    obtain ⟨source, moved⟩ := settle (p := piece) (r := ⟨dst, .bool, .field a, rows, bits⟩) rfl
      kind ready.modulus has acted ran (bit_cell flag) tried
    exact ⟨_, _, xs, source, ready.encoded, ⟨u, rfl, has⟩, both.rows, both.bits, fine, moved⟩

/-! ### The query context -/

private theorem time_run {before : _root_.Bool} {limit a : Operand} {t : Nat} {n : Node}
    {events : List Node} (scene : Surrounds ctx below) (at_ : (limit.read w.native).val = t)
    (most : t < 2 ^ 64) :
    run ((timeSyms before limit a).map (·.op w)) ⟨(Bool.true, n) :: below, events, 0⟩ =
      (timeAt ctx).bind fun s =>
        if bitCell (if before then decide (s < t) else decide (t < s)) = (bitSym a).read w then
          some ⟨(Bool.true, n) :: below, events, 0⟩
        else none := by
  obtain ⟨effects, strong, items, rest, rfl, _, time⟩ := scene
  have look : child (.array items) (atom 1 2) = some (timeNode ctx) :=
    (child_item items (by decide)).trans time
  have wide {s : Nat} (small : s < 2 ^ 64) : (scalar s).val = s :=
    scalar_no_wrap _ (Nat.lt_trans small (by decide))
  cases before
  · change run [.push Bool.false (.cell ⟨[scalar 8], [limit.read w.native]⟩), .copy 3,
      .index Bool.false [atom 1 2], .less, .popeq ((bitSym a).read w)] _ = _
    simp only [run_cons, step, perform, Option.bind_some, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, descend, look, Option.bind_eq_bind,
      Bool.false_eq_true, ite_false]
    unfold timeNode
    cases spent : timeAt ctx with
    | none => rfl
    | some s =>
      have small : s < 2 ^ 64 := by
        obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp spent
        rw [Option.ite_none_right_eq_some] at eq
        cases eq.2
        exact eq.1
      simp only [countCell, wide small, at_, small, most, number_one, Option.pure_def, ite_true, Option.bind_some]
      exact popeq_run
  · change run [.copy 2, .index Bool.false [atom 1 2],
      .push Bool.false (.cell ((countSym limit).read w)), .less, .popeq ((bitSym a).read w)] _ = _
    rw [run_cons]
    simp only [step, perform, Option.bind_some, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some]
    rw [run_cons]
    simp only [step, perform, descend, look, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    unfold timeNode
    cases spent : timeAt ctx with
    | none => rfl
    | some s =>
      have small : s < 2 ^ 64 := by
        obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp spent
        rw [Option.ite_none_right_eq_some] at eq
        cases eq.2
        exact eq.1
      exact less_run small at_ most

theorem loadTime_agrees (ready : Ready ctx w steps decls Γ env state xs)
    (scene : Surrounds ctx below) {dst : String} {before : _root_.Bool} {limit : Operand}
    {t : Nat} {more : Cells} {p : Piece} {effect : Effect}
    (compiled : loadTime steps dst before limit more = some p) (ok : more.Ok ctx hash w)
    (at_ : (limit.read w.native).val = t) (most : t < 2 ^ 64)
    (acted : result (act ctx env state effect) = (timeAt ctx).map fun n =>
      ((dst, .bool (if before then decide (n < t) else decide (t < n))) :: env, state)) :
    Agrees ctx hash w steps decls p effect env state below xs := by
  intro tried
  obtain ⟨got, reads, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨a, operand, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨rep, rows, bits, rfl, kind, u, has⟩ := readOf_tried ready reads rfl tried
  cases operand_some operand
  have flag : a.read w.native = bit u := has.is
  let piece : Piece := ⟨some ⟨dst, .bool, .field a, rows, bits⟩, more, timeSyms before limit a⟩
  have fine : ∀ s ∈ piece.syms, s.Fine w := by
    have copies (n : Nat) : (Sym.copy n).Fine w := plain_fine (by simp [Sym.fields, lit])
    refine List.forall_mem_append.mpr ⟨?_, List.forall_mem_cons.mpr ⟨plain_fine
      (by simp [Sym.fields, lit]), List.forall_mem_singleton.mpr (popeq_fine (bit_fine flag))⟩⟩
    cases before
    · exact List.forall_mem_cons.mpr ⟨push_fine (count_fine limit), List.forall_mem_cons.mpr
        ⟨copies 3, List.forall_mem_singleton.mpr (item_fine 2)⟩⟩
    · exact List.forall_mem_cons.mpr ⟨copies 2, List.forall_mem_cons.mpr ⟨item_fine 2,
        List.forall_mem_singleton.mpr (push_fine (count_fine limit))⟩⟩
  have ran : run (piece.ops w) (holding below xs state.events) = _ := time_run scene at_ most
  have tried := Tried.went (p := piece) tried fine
  cases spent : timeAt ctx with
  | none =>
    rw [spent] at acted ran
    exact (dead (p := piece) acted ran tried).elim
  | some n =>
    rw [spent, Option.map_some] at acted
    rw [spent, Option.bind_some] at ran
    obtain ⟨source, moved⟩ := settle (p := piece) (r := ⟨dst, .bool, .field a, rows, bits⟩) rfl
      kind ready.modulus has acted ran (bit_cell flag) tried
    exact ⟨_, _, xs, source, ready.encoded, ⟨u, rfl, has⟩, ok.rows, ok.bits, fine, moved⟩

theorem loadAddress_agrees (ready : Ready ctx w steps decls Γ env state xs)
    (scene : Surrounds ctx below) {dst : String} {p : Piece} {effect : Effect}
    (compiled : loadAddress steps dst = some p)
    (acted : result (act ctx env state effect) = (addressAt ctx).map fun bytes =>
      ((dst, .bytes 32 bytes) :: env, state)) :
    Agrees ctx hash w steps decls p effect env state below xs := by
  intro tried
  obtain ⟨got, reads, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨c, cell_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨rep, rows, bits, rfl, kind, u, has⟩ := readOf_tried ready reads rfl tried
  obtain ⟨enc, parts⟩ := cellOf_sound cell_ has.is
  let piece : Piece := ⟨some ⟨dst, .bytes 32, rep, rows, bits⟩, {},
    [.copy 2, .index Bool.false [itemSym 0], .popeq Bool.false c]⟩
  have fine : ∀ s ∈ piece.syms, s.Fine w := List.forall_mem_cons.mpr
    ⟨plain_fine (by simp [Sym.fields, lit]), List.forall_mem_cons.mpr
      ⟨item_fine 0, List.forall_mem_singleton.mpr (popeq_fine parts)⟩⟩
  obtain ⟨effects, strong, items, rest, rfl, address, _⟩ := scene
  have look : child (.array items) (atom 1 0) = some (addressNode ctx) :=
    (child_item items (by decide)).trans address
  have ran : run (piece.ops w) (holding (effects :: (strong, .array items) :: rest) xs
      state.events) = run [.popeq (c.read w)] ⟨(strong, addressNode ctx) ::
        (Bool.true, .array xs) :: effects :: (strong, .array items) :: rest,
        state.events.map eventNode, 0⟩ := by
    change run [.copy 2, .index Bool.false [atom 1 0], .popeq (c.read w)] _ = _
    rw [run_cons]
    simp only [holding, step, perform, Option.bind_some, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some]
    rw [run_cons]
    simp only [step, perform, descend, look, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    rfl
  have tried := Tried.went (p := piece) tried fine
  unfold addressNode at ran
  cases held : addressAt ctx with
  | none =>
    rw [held] at acted ran
    exact (dead (p := piece) acted ran tried).elim
  | some bytes =>
    have valid : bytes.length = 32 ∧ ∀ b ∈ bytes, b < 256 := by
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp held
      rw [Option.ite_none_right_eq_some] at eq
      cases eq.2
      exact eq.1
    obtain ⟨d, value⟩ : ∃ d, encodeValue (.bytes 32) (.bytes 32 bytes) = some d :=
      ⟨_, ite_eq_left valid⟩
    rw [held, Option.map_some] at acted
    rw [held, Option.bind_some, value, popeq_run] at ran
    obtain ⟨source, moved⟩ := settle (p := piece) (r := ⟨dst, .bytes 32, rep, rows, bits⟩) rfl
      kind ready.modulus has acted ran ⟨fun eq => Option.some.inj ((eq ▸ value).symm.trans enc),
        fun eq => encodeValue_inj value (eq ▸ enc)⟩ tried
    exact ⟨_, _, xs, source, ready.encoded, ⟨u, rfl, has⟩, by simp, by simp,
      fine, moved⟩

/-! ### Changes -/

/-- The source effect replaces one declared state, or fails. -/
def Writes (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (effect : Effect)
    (d : StateDecl) : Option LedgerValue → Prop
  | some root => ∃ next, act ctx env state effect = .ok (env, next) ∧ Replaces state next d root
  | none => result (act ctx env state effect) = none

/-- An effect that changes one slot alike on both sides. -/
private theorem change_agrees_with (ready : Ready ctx w steps decls Γ env state xs)
    {name : String} {i : Nat} {d : StateDecl} {s : Shape} {p : Piece} {effect : Effect}
    (slot : slotOf decls name = some (i, d, s)) {next : Option LedgerValue}
    {f : Node → Option Node} {path : List Cell}
    (none_ : p.gets = none) (ok : p.used.Ok ctx hash w) (fine : ∀ s ∈ p.syms, s.Fine w)
    (ran : run (p.ops w) (holding below xs state.events) = (nodeChange f (.array xs) path).map
      fun n => ⟨(Bool.true, n) :: below, state.events.map eventNode, 0⟩)
    (same : match next with
      | some root => ∃ n, nodeChange f (.array xs) path = some (.array (xs.set i n)) ∧
          encodeTree s root = some n
      | none => nodeChange f (.array xs) path = none)
    (writes : Writes ctx env state effect d next) :
    Agrees ctx hash w steps decls p effect env state below xs := by
  intro tried
  cases next with
  | none => exact (dead writes (by rw [ran, same]; rfl) (tried.went fine)).elim
  | some root =>
    obtain ⟨n, changed, enc⟩ := same
    obtain ⟨next, source, replaces⟩ := writes
    obtain ⟨_, named, _, _⟩ := slotOf_some slot
    subst named
    refine ⟨[], next, xs.set i n, source,
      slot_replace ready.distinct ready.encoded slot replaces.here enc replaces.others,
      by rw [none_]; rfl, ok.rows, ok.bits, fine, ?_⟩
    rw [ran, changed, Option.map_some, holding, replaces.events]

private theorem change_some {full : List SymCell} {body : SymCell → List Sym} {count : Nat}
    {syms : List Sym} (found : change full body count = some syms) :
    ∃ last, full.getLast? = some last ∧
      syms = (if full.dropLast = [] then [] else [.index Bool.true full.dropLast]) ++
        (body last ++ [.insert count]) := by
  obtain ⟨last, final, found⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨last, final, (Option.some.inj found).symm⟩

private theorem getLast_split {full : List SymCell} {last : SymCell}
    (found : full.getLast? = some last) :
    full.map (·.read w) = full.dropLast.map (·.read w) ++ [last.read w] ∧ last ∈ full ∧
      full.length = (full.dropLast.map (·.read w)).length + 1 := by
  obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp found
  simp

private theorem enter_syms (parents : List SymCell) :
    (if parents = [] then [] else [Sym.index Bool.true parents]).map (·.op w) =
      enter (parents.map (·.read w)) := by
  unfold enter
  cases parents <;> rfl

private theorem enter_fine {parents : List SymCell}
    (fine : ∀ c ∈ parents, ∀ p ∈ c.parts, p.Fine w) :
    ∀ s ∈ (if parents = [] then [] else [Sym.index Bool.true parents]), s.Fine w := by
  split
  · nofun
  · exact List.forall_mem_singleton.mpr (index_fine fine)

theorem Cells.Ok.with {a b : Cells} (x : a.Ok ctx hash w) (y : b.Ok ctx hash w) (tys : List Key) :
    Cells.Ok ⟨tys, a.cells ++ b.cells, a.rows ++ b.rows, a.bits ++ b.bits⟩ ctx hash w :=
  ⟨(x.append y).rows, (x.append y).bits, (x.append y).fine⟩

theorem store_agrees (ready : Ready ctx w steps decls Γ env state xs) {name : String}
    {r : Reach} {used more : Cells} {ks : List Value} {p : Piece} {effect : Effect}
    {admits : Shape → _root_.Bool} {syms : List Sym} {value : LedgerValue} {node : Node}
    (compiled : store? decls name r used admits syms more = some p) (ok : used.Ok ctx hash w)
    (extra : more.Ok ctx hash w)
    (keys : encodeKeys used.tys ks = some (used.cells.map (·.read w)))
    (pushes : ∀ st events, run (syms.map (·.op w)) ⟨st, events, 0⟩ =
      some ⟨(Bool.true, node) :: st, events, 0⟩)
    (fine : ∀ s ∈ syms, s.Fine w)
    (enc : ∀ inner, admits inner = Bool.true → encodeTree inner value = some node)
    (acted : ∀ i inner d s root, Placed decls state xs w name r used ks i inner d s root →
      admits inner = Bool.true →
        Writes ctx env state effect d ((evaluator% treeSet) root ks value)) :
    Agrees ctx hash w steps decls p effect env state below xs := by
  obtain ⟨⟨i, inner⟩, placed, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, shape, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨all, put_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨last, final, rfl⟩ := change_some put_
  cases compiled
  obtain ⟨d, s, root, placed⟩ := place_some (state := state) ready.encoded placed keys
  obtain ⟨split_, inside, length⟩ := getLast_split (w := w) final
  have shape : admits inner = Bool.true := by simpa [guard] using shape
  obtain ⟨_, stored, same⟩ := put_agrees ready.encoded placed.slot placed.shape placed.keys
    (enc inner shape) split_
  cases Option.some.inj (placed.stored.symm.trans stored)
  have parts := full_fine ok i
  refine change_agrees_with ready placed.slot rfl (ok.with extra []) ?_ ?_ same
    (acted i inner d s root placed shape)
  · refine List.forall_mem_append.mpr ⟨enter_fine fun c m => parts c (List.dropLast_subset _ m),
      List.forall_mem_append.mpr ⟨List.forall_mem_cons.mpr ⟨push_fine (parts last inside), fine⟩,
        List.forall_mem_singleton.mpr (plain_fine (by simp [Sym.fields, lit]))⟩⟩
  · simp only [Piece.ops, List.map_append, enter_syms, List.map_cons, List.map_nil, length,
      List.cons_append]
    exact write_run _ _ _ fun st => pushes st _

/-- A stored scalar value. -/
theorem scalar_pushes {ty : Ty} {v : ty.Denote} {c : SymCell}
    (enc : encodeValue ty (Value.pack ty v) = some (c.read w)) :
    (∀ st events, run ([Sym.push Bool.true c].map (·.op w)) ⟨st, events, 0⟩ =
      some ⟨(Bool.true, .cell (c.read w)) :: st, events, 0⟩) ∧
    ∀ inner, decide (inner = .scalar ty) = Bool.true →
      encodeTree inner (.scalar (Value.pack ty v)) = some (.cell (c.read w)) := by
  refine ⟨fun _ _ => rfl, fun inner same => ?_⟩
  cases of_decide_eq_true same
  simp only [encodeTree, enc, Option.map_some]

/-- A stored record. -/
theorem record_pushes {type : Types.CompositeType} {j : Joined} {vs : List Value}
    (enc : encodeFields j.tys vs = some (j.whole.read w)) :
    (∀ st events, run ((j.value.cells.map (Sym.push Bool.true)).map (·.op w))
      ⟨st, events, 0⟩ = some ⟨(Bool.true, .cell (j.whole.read w)) :: st, events, 0⟩) ∧
    ∀ inner, decide (inner = .record type j.tys) = Bool.true →
      encodeTree inner (.composite type vs) = some (.cell (j.whole.read w)) := by
  refine ⟨fun _ _ => rfl, fun inner same => ?_⟩
  cases of_decide_eq_true same
  simp only [encodeTree, enc, ite_true, Option.map_some]

theorem remove_agrees (ready : Ready ctx w steps decls Γ env state xs) {name : String}
    {r : Reach} {used : Cells} {ks : List Value} {effect : Effect} {p : Piece}
    (compiled : dropKey decls name r used = some p) (ok : used.Ok ctx hash w)
    (keys : encodeKeys used.tys ks = some (used.cells.map (·.read w)))
    (acted : ∀ i inner d s root, Placed decls state xs w name r used ks i inner d s root →
      Writes ctx env state effect d ((evaluator% treeRemove) root ks)) :
    Agrees ctx hash w steps decls p effect env state below xs := by
  obtain ⟨⟨i, inner⟩, place_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, some_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨syms, changed, made⟩ := Option.bind_eq_some_iff.mp compiled
  cases made
  have some_ : used.cells ≠ [] := by simpa [guard] using some_
  obtain ⟨last, final, rfl⟩ := change_some changed
  obtain ⟨d, s, root, placed⟩ := place_some (state := state) ready.encoded place_ keys
  obtain ⟨split_, inside, length⟩ := getLast_split (w := w) final
  obtain ⟨_, stored, same⟩ := drop_agrees ready.encoded placed.slot placed.shape placed.keys
    (by simpa using some_) split_
  cases Option.some.inj (placed.stored.symm.trans stored)
  have parts := full_fine ok i
  refine change_agrees_with ready placed.slot rfl ok ?_ ?_ same (acted i inner d s root placed)
  · refine List.forall_mem_append.mpr ⟨enter_fine fun c m => parts c (List.dropLast_subset _ m),
      List.forall_mem_append.mpr ⟨List.forall_mem_cons.mpr ⟨push_fine (parts last inside),
        List.forall_mem_singleton.mpr (plain_fine (by simp [Sym.fields, lit]))⟩,
        List.forall_mem_singleton.mpr (plain_fine (by simp [Sym.fields, lit]))⟩⟩
  · rw [List.length_cons, Nat.add_right_cancel_iff] at length
    simp only [Piece.ops, List.map_append, enter_syms, List.map_cons, List.map_nil, length]
    exact remove_run _ _ _

/-- A change of the node at a path, in place. -/
theorem revise_agrees (ready : Ready ctx w steps decls Γ env state xs) {name : String}
    {used more : Cells} {ks : List Value} {p : Piece} {effect : Effect}
    {admits : Shape → _root_.Bool} {body : Nat → List Sym}
    {F : LedgerValue → Option LedgerValue} {f : Node → Option Node}
    (compiled : revise decls name used more admits body = some p) (ok : used.Ok ctx hash w)
    (extra : more.Ok ctx hash w)
    (keys : encodeKeys used.tys ks = some (used.cells.map (·.read w)))
    (fine : ∀ n, ∀ s ∈ body n, s.Fine w)
    (runs : ∀ path n st events, run (enter path ++ (body path.length).map (·.op w))
      ⟨(Bool.true, n) :: st, events, 0⟩ =
        (nodeChange f n path).map fun n' => ⟨(Bool.true, n') :: st, events, 0⟩)
    (empty : f .null = none)
    (same : ∀ inner, admits inner = Bool.true → ∀ v n, encodeTree inner v = some n →
      match F v with
      | some v' => ∃ n', f n = some n' ∧ encodeTree inner v' = some n'
      | none => f n = none)
    (acted : ∀ i inner d s root, Placed decls state xs w name .tree used ks i inner d s root →
      Writes ctx env state effect d (treeChange F root ks)) :
    Agrees ctx hash w steps decls p effect env state below xs := by
  obtain ⟨⟨i, inner⟩, place_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, shape, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨d, s, root, placed⟩ := place_some (state := state) ready.encoded place_ keys
  obtain ⟨_, stored, same⟩ := slot_change ready.encoded placed.slot placed.shape
    (same inner (by simpa [guard] using shape)) empty placed.keys
  cases Option.some.inj (placed.stored.symm.trans stored)
  refine change_agrees_with ready placed.slot rfl (ok.with extra [])
    (List.forall_mem_cons.mpr ⟨index_fine (full_fine ok i), fine _⟩) ?_ same
    (acted i inner d s root placed)
  have := runs (slotCell i :: used.cells.map (·.read w)) (.array xs) below
    (state.events.map eventNode)
  simpa [Piece.ops, Sym.op, enter, slotSym_read, holding] using this

/-! ### Events and conditions -/

theorem event_agrees (ready : Ready ctx w steps decls Γ env state xs) {kind : EventKind}
    {e : Expr (.bytes kind.payloadSize)} {used : Cells} {c : SymCell} {bs : List Nat}
    (value : e.eval ctx env = .ok bs) (cells : used.cells = [c]) (ok : used.Ok ctx hash w)
    (enc : c.read w = ⟨[scalar kind.payloadSize], byteLimbs bs⟩) :
    Agrees ctx hash w steps decls ⟨none, used, [.record kind.tag c, .log]⟩ (.emitEvent kind e)
      env state below xs := by
  intro _
  refine ⟨[], _, xs, act_emitEvent value, ?_, rfl, ok.rows, ok.bits, ?_, ?_⟩
  · rw [← ready.encoded]
    rfl
  · refine List.forall_mem_cons.mpr ⟨⟨?_, trivial⟩, List.forall_mem_singleton.mpr
      (plain_fine (by simp [Sym.fields, lit]))⟩
    have parts := ok.fine c (by simp [cells])
    intro p inside
    simp only [Sym.fields, List.mem_cons] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | inside
    iterate 11 exact fun flag => Bool.noConfusion flag
    exact fields_fine parts p inside
  · have header : (atom 1 kind.tag).number 11 = some kind.tag := by cases kind <;> decide
    have version : (atom 4 1).number (2 ^ 32) = some 1 := by decide
    simp only [Piece.ops, List.map_cons, List.map_nil, Sym.op, enc, holding, List.map_append,
      run_cons, step, perform, Option.bind_some, logRecord, header, version, recordLog, event_fits, ite_true]
    rfl

theorem require_agrees (ready : Ready ctx w steps decls Γ env state xs) {e : Expr .bool}
    {p : Piece} (compiled : compileEffect steps decls Γ (.require e) = some p) :
    Agrees ctx hash w steps decls p (.require e) env state below xs := by
  intro tried
  obtain ⟨f, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨a, operand, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, present, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  have present : instr (.assert a) ∈ steps := by simpa [guard] using present
  cases compiled
  obtain ⟨b, value, is, ok⟩ := locate_sound (hash := hash) ready.modulus ready.defined located
    ready.bound (tried.imp And.left fun ⟨law, _, _, went, _⟩ => ⟨law, ran_require went⟩)
  rw [operand_some operand] at is
  have at_ : a.read w.native = bit b := is
  have on : b = Bool.true := by
    rcases tried with ⟨holds, _⟩ | ⟨_, env', state', went, _⟩
    · have : a.read w.native ≠ zero := holds _ present
      cases b with
      | «true» => rfl
      | «false» => exact absurd at_ this
    · have closed := act_require (state := state) value
      rw [went] at closed
      cases b with
      | «true» => rfl
      | «false» => cases closed
  subst on
  have asserted : a.read w.native ≠ zero := by rw [at_]; exact zero_ne_one.symm
  exact ⟨[], state, xs, result_some.mp (act_require value), ready.encoded, rfl,
    List.forall_mem_cons.mpr ⟨asserted, ok.rows⟩, List.forall_mem_cons.mpr ⟨.inr at_, ok.bits⟩,
    nofun, rfl⟩

end Noctium.EffectCall
