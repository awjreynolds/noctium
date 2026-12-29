import proofs.ConfidentialTokenNativeMachine

/-! Expected instructions of each ledger effect.

`effectPiece` gives the plan items, circuit rows and new names of one source effect.
Every operand of a ledger access is a reference to a located value. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation
open Zkir (Constraint)
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactPlan (Term Operation RecordKind)
open ConfidentialTokenMintSupply (uint128Max)

/-- What the check records for one effect. -/
structure Piece where
  /-- Names that the effect binds, with the wires that carry them. -/
  binds : Symbols := []
  items : List Item := []
  rows : List Constraint := []
  bits : List Operand := []
  tests : List Test := []

def refOf : {ty : Ty} → Expr ty → Option String
  | _, .ref name => some name
  | _, .disclose _ value => refOf value
  | _, _ => none

def keyName (Γ : Symbols) : PathKey → Option String
  | .mk (.bytes 32) value => do
    let name ← refOf value
    let (.bytes 32, .bytes _ _) ← Γ.lookup name | none
    return name
  | _ => none

/-- A record field is a constant or a name with a located wire. -/
def fieldTerm (Γ : Symbols) : LedgerFieldExpr → Option Term
  | .mk .native (.native n) => if n < Field.modulus then some (.field n) else none
  | .mk .native value => do
    let name ← refOf value
    let (.native, .field _) ← Γ.lookup name | none
    return .ref name
  | _ => none

def shape (kind : RecordKind) : Types.CompositeType := Types.CompositeType.structure (layout kind)

def kindOf (ty : Types.CompositeType) : Option RecordKind :=
  [.jubjubKey, .pending, .spendable, .memo, .escrow].find? fun kind =>
    ty = shape kind

def unguarded (ops : List Operation) : List Item := ops.map fun op => ⟨none, .base op⟩

/-- Write one value under the last key of a path. -/
def writeOps (i : Nat) (names : List String) (make : List Operation) :
    Option (List Item) := do
  let last ← names.getLast?
  let parents := names.dropLast
  return unguarded (.indexPath i Bool.true (parents.map .ref) ::
    .push Bool.false .bytes32 (.ref last) :: make ++ [.insert (parents.length + 2)])

def fuel : Nat := 256

/-- The names in scope. The host must be able to hold each value. -/
def scope (Γ : Symbols) : Option (List String) :=
  if Γ.all fun s => hosted s.2.1 then some (Γ.map Prod.fst) else none

def effectPiece (steps : List Constraint) (Γ : Symbols) : Effect → Option Piece
  | .readCell "initialized" d .bool => do
    let f ← locateInput steps d .«public» .bool
    let items := unguarded [.dup, .index 5 Bool.false, .popeq (.bytes 1) (.cast .native (.ref d))]
    return { binds := [(d, (.bool, f.rep))], items, rows := f.rows, bits := f.bits }
  | .memberPath name d path => do
    let (i, depth, _) ← treeSlot name
    let names ← path.mapM (keyName Γ)
    guard (names.length ≤ depth)
    let last ← names.getLast?
    let f ← locateInput steps d .«public» .bool
    let items := unguarded [.dup, .indexPath i Bool.false (names.dropLast.map .ref),
        .push Bool.false .bytes32 (.ref last),
        .member, .popeq .bit (.ref d)]
    return { binds := [(d, (.bool, f.rep))], items, rows := f.rows, bits := f.bits }
  | .readCompositePath name _ path ty destinations => do
    let (i, depth, .record kind) ← treeSlot name | none
    let names ← path.mapM (keyName Γ)
    guard (names.length = depth ∧ ty = shape kind ∧
      destinations.length = kind.fields.length ∧ ∀ d ∈ destinations, d.2 = .native)
    return {
      binds := destinations.map fun d => (d.1, (.native, .field (.reference ("%input_" ++ d.1))))
      items := unguarded [.dup, .indexPath i Bool.false (names.map .ref),
        .popeqFields kind (destinations.map fun d => .ref d.1)] }
  | .counterRead name d path => do
    let (i, depth, .number) ← treeSlot name | none
    let names ← path.mapM (keyName Γ)
    guard (names.length = depth)
    let f ← locateInput steps d .«public» (.uint (2 ^ 64 - 1))
    let items := unguarded [.dup, .indexPath i Bool.false (names.map .ref), .popeq .u64 (.ref d)]
    return { binds := [(d, (.uint (2 ^ 64 - 1), f.rep))], items, rows := f.rows, bits := f.bits }
  | .emptyMapPath name path => do
    let (i, depth, _) ← treeSlot name
    let names ← path.mapM (keyName Γ)
    guard (names.length < depth)
    return { items := ← writeOps i names [.push Bool.false .field (.field 2), .newMap] }
  | .counterReset name path => do
    let (i, depth, .number) ← treeSlot name | none
    let names ← path.mapM (keyName Γ)
    guard (names.length = depth)
    return { items := ← writeOps i names [.push Bool.true .u64 (.uint (2 ^ 64 - 1) 0)] }
  | .writeCompositePath name path ty values => do
    let (i, depth, .record kind) ← treeSlot name | none
    let names ← path.mapM (keyName Γ)
    let fields ← values.mapM (fieldTerm Γ)
    guard (names.length = depth ∧ ty = shape kind ∧
      fields.length = kind.fields.length)
    return { items := ← writeOps i names [.pushFields Bool.true kind fields] }
  | .counterAdjust name path «false» (.uint _ amount) => do
    let (i, depth, .number) ← treeSlot name | none
    let names ← path.mapM (keyName Γ)
    guard (names.length = depth ∧ amount < 2 ^ 32)
    return { items := unguarded [.indexPath i Bool.true (names.map .ref), .addImmediate amount,
      .insert (names.length + 1)] }
  | .removePath name path => do
    let (i, depth, _) ← treeSlot name
    let names ← path.mapM (keyName Γ)
    guard (names.length ≤ depth ∧ 2 ≤ names.length)
    return { items := [⟨none, .drop i (names.map .ref)⟩] }
  | .listReset name path => do
    let (i, depth, .memos) ← treeSlot name | none
    let names ← path.mapM (keyName Γ)
    guard (names.length = depth ∧ depth = 1)
    return { items := unguarded [.listReset i (names.map .ref)] }
  | .listPushFront name path ty values => do
    let (i, depth, .memos) ← treeSlot name | none
    let names ← path.mapM (keyName Γ)
    let fields ← values.mapM (fieldTerm Γ)
    guard (names.length = depth ∧ depth = 1 ∧ ty = shape .memo ∧
      fields.length = RecordKind.memo.fields.length)
    return { items := unguarded [.listPushFront i (names.map .ref) .memo fields] }
  | .readCell "totalSupply" d (.uint maximum) => do
    guard (maximum = uint128Max)
    let f ← locateInput steps d .«public» (.uint uint128Max)
    let items := unguarded [.dup, .index 6 Bool.false, .popeq (.bytes 16) (.cast .native (.ref d))]
    return { binds := [(d, (.uint uint128Max, f.rep))], items, rows := f.rows, bits := f.bits }
  | .writeCell "totalSupply" (.uint maximum) value => do
    guard (maximum = uint128Max)
    let f ← locate steps fuel Γ value
    let t ← termOf (← scope Γ) value
    let items := unguarded [.push Bool.false (.bytes 1) (.field 6),
      .push Bool.true (.bytes 16) (.cast .native t), .insert 1]
    return { items, rows := f.rows, bits := f.bits }
  | _ => none

/-- The rows that force an inactive guarded read to zero. -/
def zeroRows (steps : List Constraint) (g : Operand) (x : String) : Option (List Constraint) := do
  let s ← wire steps fun d => .select g (.reference x) (.immediate zero) d
  let t ← wire steps fun d => .testEq (.reference x) (.reference s) d
  guard (Constraint.assert (.reference t) ∈ steps)
  return [.assert (.reference t)]

/-- One source effect with its optional activity guard. -/
def compile (steps : List Constraint) (Γ : Symbols) : Effect × Option (Expr .bool) → Option Piece
  | (.require condition, none) => do
    let f ← locate steps fuel Γ condition
    let .field a := f.rep | none
    guard (Constraint.assert a ∈ steps)
    return { rows := (.assert a) :: f.rows, bits := a :: f.bits
             tests := [← testOf (← scope Γ) condition] }
  | (effect, none) => do
    let p ← effectPiece steps Γ effect
    guard (p.tests = [])
    return p
  | (effect, some condition) => do
    let f ← locate steps fuel Γ condition
    let .field g := f.rep | none
    let t ← termOf (← scope Γ) condition
    let p ← effectPiece steps Γ effect
    guard (p.tests = [] ∧ (∀ b ∈ p.binds, b.2.1 = .native ∨ b.2.1 = .bool) ∧
      (∀ item ∈ p.items, item.guard = none) ∧ (p.binds = [] → p.rows = [] ∧ p.bits = []))
    let zeros ← p.binds.mapM fun b => zeroRows steps g ("%input_" ++ b.1)
    return { p with
      items := p.items.map fun item => { item with guard := some t }
      rows := f.rows ++ (p.rows ++ zeros.flatten), bits := g :: (f.bits ++ p.bits) }

/-- Compile effects in order. The new names are distinct from all earlier names. -/
def compileAll (steps : List Constraint) : Symbols → List (Effect × Option (Expr .bool)) →
    Option (Symbols × Piece)
  | Γ, [] => some (Γ, {})
  | Γ, item :: rest => do
    let p ← compile steps Γ item
    guard ((p.binds.map Prod.fst).Nodup ∧ ∀ n ∈ p.binds.map Prod.fst, n ∉ Γ.map Prod.fst)
    let (last, q) ← compileAll steps (p.binds ++ Γ) rest
    return (last, { binds := p.binds ++ q.binds, items := p.items ++ q.items
                    rows := p.rows ++ q.rows, bits := p.bits ++ q.bits
                    tests := p.tests ++ q.tests })

end OpenZeppelinPort.ConfidentialTokenNative
