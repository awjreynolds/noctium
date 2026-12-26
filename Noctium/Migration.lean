import Noctium.Semantics

/-! A one-time step that turns the cells of one contract version into the cells of the next one. -/

namespace Noctium

/-- One alignment atom of a stored cell. -/
inductive StoredAtom where
  | field
  | bytes (width : Nat)
  | compress
  deriving Repr, DecidableEq

/-- The alignment that the ledger keeps beside a cell of this type. It refuses a read that expects
another one. -/
def Ty.storedAtoms : Ty → List StoredAtom
  | .bool => [.bytes 1]
  | .uint maximum => [.bytes (unsignedByteWidth maximum)]
  | .bytes length => [.bytes length]
  | .native | .jubjubScalar => [.field]
  | .jubjubPoint => [.field, .field]
  | .foreign kind => kind.fieldWidths.map fun
    | some width => .bytes width
    | none => .field
  | .opaqueBytes | .opaqueString => [.compress]

/-- The type that a cell value was written with. -/
def Value.ty? : Value → Option Ty
  | .native _ => some .native
  | .bool _ => some .bool
  | .uint maximum _ => some (.uint maximum)
  | .bytes length _ => some (.bytes length)
  | .opaqueBytes _ => some .opaqueBytes
  | .opaqueString _ => some .opaqueString
  | .jubjubScalar _ => some .jubjubScalar
  | .jubjubPoint .. => some .jubjubPoint
  | .foreignBase curve _ => some (.foreign (.base curve))
  | .foreignScalar curve _ => some (.foreign (.scalar curve))
  | .foreignPoint curve _ => some (.foreign (.point curve))
  | .record _ => none

/-- The number in a cell with one numeric atom. Bytes count from the lowest one. -/
def Value.storedNumber? : Value → Option Nat
  | .native value | .uint _ value | .jubjubScalar value => some value
  | .bool value => some (if value then 1 else 0)
  | .bytes _ values => some (values.foldr (fun byte rest => byte + 256 * rest) 0)
  | .opaqueBytes _ | .opaqueString _ | .jubjubPoint .. | .foreignBase .. | .foreignScalar ..
  | .foreignPoint .. | .record _ => none

/-- The value of this type that a stored number stands for. -/
def Value.ofStoredNumber? : Ty → Nat → Option Value
  | .native, number => some (.native number)
  | .jubjubScalar, number => some (.jubjubScalar number)
  | .uint maximum, number => if number ≤ maximum then some (.uint maximum number) else none
  | .bool, number => if number ≤ 1 then some (.bool (number == 1)) else none
  | .bytes length, number =>
    if number < 256 ^ length then
      some (.bytes length ((List.range length).map fun index => number / 256 ^ index % 256))
    else none
  | .opaqueBytes, _ | .opaqueString, _ | .jubjubPoint, _ | .foreign _, _ => none

/-- Read a stored cell with this type, whatever type wrote it. The stored alignment must agree.
Between types with several atoms the evaluator converts nothing and reports an error. -/
def Value.readStored (ty : Ty) (held : Value) : Except String Value := do
  let some written := held.ty? | throw "a cell holds no record"
  if written = ty then return held
  unless written.storedAtoms = ty.storedAtoms do throw "the stored form of the cell differs"
  let some value := held.storedNumber?.bind (Value.ofStoredNumber? ty)
    | throw "the cell does not fit its declared type"
  pure value

/-- A cell of the version that the contract still stores. -/
structure Migration.PriorCell where
  name : String
  ty : Ty
  span : SourceSpan := {}

/-- A cell of the new version, with the value that it gets. The value may use every prior cell. -/
structure Migration.NextCell where
  name : String
  ty : Ty
  value : Expr ty
  span : SourceSpan := {}

/-- The one-time step between two versions of a contract. The position of a cell is its slot. The
step reads every prior cell, computes every new value and then writes every slot. -/
structure Migration where
  name : String
  prior : List Migration.PriorCell
  next : List Migration.NextCell
  span : SourceSpan := {}

namespace Migration

def priorState (migration : Migration) : List StateDecl :=
  migration.prior.map fun cell => {name := cell.name, kind := .cell cell.ty, span := cell.span}

def nextState (migration : Migration) : List StateDecl :=
  migration.next.map fun cell => {name := cell.name, kind := .cell cell.ty, span := cell.span}

def reads (migration : Migration) : List Effect :=
  migration.prior.map fun cell => .readCell cell.name cell.name cell.ty

def writes (migration : Migration) : List Effect :=
  migration.next.map fun cell => .writeCell cell.name cell.ty cell.value

/-- The entrypoint name of every migration. -/
def entrypointName : String := "migrate"

/-- The single call that carries out the step. It takes no arguments and no witnesses. -/
def entrypoint (migration : Migration) : Entrypoint where
  name := entrypointName
  circuit := {name := migration.name ++ "." ++ entrypointName, span := migration.span}
  effects := migration.reads ++ migration.writes
  span := migration.span

/-- The number that an expression always gives because it is a literal. -/
def literal? : Expr ty → Option Nat
  | .uint _ value => some value
  | .cast (.uint _) value => literal? value
  | _ => none

def storedMaximum? : Ty → Option Nat
  | .bool => some 1
  | .uint maximum => some maximum
  | _ => none

/-- Whether the prior type can never read what this cell gets. -/
def marks (prior : PriorCell) (next : NextCell) : Bool :=
  prior.ty.storedAtoms != next.ty.storedAtoms ||
    match storedMaximum? prior.ty, storedMaximum? next.ty, literal? next.value with
    | some maximum, some _, some value => maximum < value
    | _, _, _ => false

/-- Whether a run on the result of a run always fails, because one slot no longer fits its prior
type. -/
def runsOnce (migration : Migration) : Bool :=
  (migration.prior.zip migration.next).any fun (prior, next) => marks prior next

private def validateCells (caps : Capabilities) (migration : Migration) :
    Except Diagnostic Unit := do
  for state in [migration.priorState, migration.nextState] do
    Contract.validate caps {name := migration.name, state, entrypoints := [], span := migration.span}
  unless !migration.prior.isEmpty do
    throw {span := migration.span, message := "a migration needs at least one prior cell"}
  unless migration.prior.length == migration.next.length do
    throw {span := migration.span, message :=
      s!"a migration keeps the number of cells: {migration.prior.length} prior, \
        {migration.next.length} next"}
  let holdsOpaqueBytes := fun (state : List StateDecl) =>
    state.any fun cell => cell.kind == .cell .opaqueBytes
  unless holdsOpaqueBytes migration.priorState == holdsOpaqueBytes migration.nextState do
    throw {span := migration.span, message :=
      "a migration cannot add or drop the last OpaqueBytes cell, because the contract's root then \
        has another length"}
  let environment := migration.prior.map fun cell => (cell.name, cell.ty)
  for cell in migration.next do
    (cell.value.validate caps environment).mapError fun message => {span := cell.span, message}

/-- The checks of the compiler on a migration. It refuses one that could run on its own result. A
later write by the new version can undo a mark that is only a large number in an unsealed cell. The
host therefore also requires a changed stored form or a sealed cell. -/
def validate (caps : Capabilities) (migration : Migration) : Except Diagnostic Unit := do
  migration.validateCells caps
  unless migration.runsOnce do
    throw {span := migration.span, message :=
      "this migration could run on its own result: one slot must change its stored width or \
        form, or get a number literal above the maximum of its prior type"}

theorem validate_runsOnce (caps : Capabilities) (migration : Migration)
    (accepted : migration.validate caps = .ok ()) : migration.runsOnce = true := by
  unfold validate at accepted
  cases cells : migration.validateCells caps with
  | error => simp [cells, bind, Except.bind] at accepted
  | ok =>
    cases once : migration.runsOnce with
    | true => rfl
    | false =>
      simp only [cells, once] at accepted
      contradiction

/-- Read every slot with its prior type. -/
def readSlots (ctx : EvalContext) : List PriorCell → List Value → Except String EvalEnv
  | [], [] => pure []
  | cell :: cells, held :: rest => do
    let value ← held.readStored cell.ty
    let value ← (Expr.ref cell.name : Expr cell.ty).eval ctx [(cell.name, value)]
    pure ((cell.name, Value.pack cell.ty value) :: (← readSlots ctx cells rest))
  | _, _ => throw "the contract has another number of cells"

/-- The slots after the step, from the slots before it. This states what the step means. It
replaces no check of the ledger. -/
def run (ctx : EvalContext) (migration : Migration) (slots : List Value) :
    Except String (List Value) := do
  let environment ← readSlots ctx migration.prior slots
  migration.next.mapM fun cell => do
    pure (Value.pack cell.ty (← cell.value.eval ctx environment))

end Migration

end Noctium
