import proofs.EffectCallPieces

/-! The ledger instructions that each state effect must publish, over the wires of its operands. -/
namespace Noctium.EffectCall

open Verification Verification.NativeRelation
open OpenZeppelinPort.ConfidentialTokenNative
open Zkir (Constraint)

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

def loadScalar (steps : List Constraint) (decls : List StateDecl) (name dst : String) (r : Reach)
    (used : Cells) (ty : Ty) : Option Piece := do
  let (i, s) ← place decls name r used.tys
  guard (s = .scalar ty)
  let got ← readOf steps dst ty
  let c ← cellOf ty got.rep
  return ⟨some got, used, load (slotSym i :: used.cells) [.popeq Bool.false c]⟩

def loadMember (steps : List Constraint) (decls : List StateDecl) (name dst : String) (r : Reach)
    (used : Cells) : Option Piece := do
  let (i, _) ← place decls name r used.tys
  guard (used.cells ≠ [])
  let full := slotSym i :: used.cells
  let last ← full.getLast?
  let got ← readOf steps dst .bool
  let a ← Rep.operand got.rep
  return ⟨some got, used, load full.dropLast
    [.push Bool.false last, .member, .popeq Bool.false (bitSym a)]⟩

def loadSize (steps : List Constraint) (decls : List StateDecl) (name dst : String) (used : Cells) :
    Option Piece := do
  let (i, s) ← place decls name .whole used.tys
  guard (s matches .map ..)
  let got ← readOf steps dst (.uint (2 ^ 64 - 1))
  let a ← Rep.operand got.rep
  return ⟨some got, used, load (slotSym i :: used.cells) [.size, .popeq Bool.false (countSym a)]⟩

def loadEmpty (steps : List Constraint) (decls : List StateDecl) (name dst : String) (used : Cells) :
    Option Piece := do
  let (i, s) ← place decls name .whole used.tys
  guard (s matches .map ..)
  let got ← readOf steps dst .bool
  let a ← Rep.operand got.rep
  return ⟨some got, used, load (slotSym i :: used.cells)
    [.size, .push Bool.false ⟨[scalar 8], [lit 0]⟩, .same, .popeq Bool.true (bitSym a)]⟩

def loadCount (steps : List Constraint) (decls : List StateDecl) (name dst : String) (used : Cells) :
    Option Piece := do
  let (i, s) ← place decls name .tree used.tys
  guard (s = .counter)
  let got ← readOf steps dst (.uint (2 ^ 64 - 1))
  let a ← Rep.operand got.rep
  return ⟨some got, used, load (slotSym i :: used.cells) [.popeq Bool.false (countSym a)]⟩

/-- Compare a count with a located limit. -/
def loadLess (steps : List Constraint) (decls : List StateDecl) (name dst : String) (used : Cells)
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

def loadLength (steps : List Constraint) (decls : List StateDecl) (name dst : String) (used : Cells) :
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

def loadTime (steps : List Constraint) (dst : String) (before : _root_.Bool) (limit : Operand)
    (more : Cells) : Option Piece := do
  let got ← readOf steps dst .bool
  let a ← Rep.operand got.rep
  return ⟨some got, more, timeSyms before limit a⟩

def loadAddress (steps : List Constraint) (dst : String) : Option Piece := do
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
def compileEffect (steps : List Constraint) (decls : List StateDecl) (Γ : Symbols) :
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
    guard (Constraint.assert a ∈ steps)
    return ⟨none, { rows := (.assert a) :: f.rows, bits := a :: f.bits }, []⟩
  | _ => none

/-- The effects that read the query context. -/
def contextual : Effect → _root_.Bool
  | .blockTimeCompare .. | .readContractAddress .. => Bool.true
  | _ => Bool.false

end Noctium.EffectCall
