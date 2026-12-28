import Noctium.Verification.ReuseAccess

/-! Builds the compiler without reuse from the compiler itself. `reuse_free f`
copies the definition of `f` and of every lowering helper it calls, with one
change: a read of either cache finds an empty cache. Nothing else in a body is
touched, so the copy cannot drift from the compiler. -/
namespace Noctium.Verification.ReuseStrip

open Lean Meta Elab Command Noctium.Backend.Zkir

/-- What a read of the expression cache finds. -/
abbrev noEntries (_ : LowerState) : List (ExpressionKey × String) := []

/-- What a read of the opened point cache finds. -/
abbrev noPoints (_ : LowerState) : List (String × (String × String)) := []

/-- The two caches and what a read of each finds instead. -/
def emptied : List (Name × Nat × Name) :=
  [(``LowerState.expressions, 2, ``noEntries), (``LowerState.pointCoordinates, 5, ``noPoints)]

/-- Where the copy of a compiler constant lives. -/
def copyName (name : Name) : Name :=
  [`Noctium.Backend.Zkir.Internal, `Noctium.Backend.Zkir, `Noctium.Verification.ReuseCache,
    `Noctium.Verification.ReuseHelpers].foldl (init := privateToUserName name)
      (·.replacePrefix · .anonymous) |> (`Noctium.Verification.ReuseFree ++ ·)

/-- The state whose cache `term` carries over unread into field `index`. -/
def carried (index : Nat) : Lean.Expr → Option Lean.Expr
  | .app (.const name _) state =>
    if emptied.any fun entry => entry.1 == name && entry.2.1 == index then some state else none
  | _ => none

/-- Copy one term. Building a state that carries a cache over is not a read. -/
partial def strip (copied : NameMap Name) (term : Lean.Expr) : Lean.Expr :=
  term.replace fun part => match part with
    | .const name levels => (copied.find? name).map (.const · levels)
    | .proj ``LowerState index state => (emptied.find? (·.2.1 == index)).map fun entry =>
        .app (.const entry.2.2 []) (strip copied state)
    | .app .. =>
      if part.isAppOfArity ``LowerState.mk 6 then
        some (mkAppN part.getAppFn (part.getAppArgs.mapIdx fun index field =>
          match carried index field with
          | some state => .app field.appFn! (strip copied state)
          | none => strip copied field))
      else none
    | _ => none

/-- A match on a whole state could read a cache without naming it. -/
def takesApart (info : ConstantInfo) : _root_.Bool :=
  (info.value? (allowOpaque := true)).any fun value => value.getUsedConstants.any fun name =>
    [``LowerState.casesOn, ``LowerState.rec, ``LowerState.recOn].contains name

initialize copies : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun held (name, copy) => held.insert name copy
    addImportedFn := fun imported => imported.foldl (init := {}) fun held entries =>
      entries.foldl (init := held) fun held (name, copy) => held.insert name copy }

/-- Every copy made so far, with the two caches. -/
def known (env : Environment) : NameMap Name :=
  emptied.foldl (init := copies.getState env) fun held (name, _, empty) => held.insert name empty

/-- Copy `name` if it reads a cache, directly or through another definition. A
theorem needs a copy when its statement does. -/
partial def copy (name : Name) (force : _root_.Bool := false) : StateT NameSet MetaM Unit := do
  if (← get).contains name || (known (← getEnv)).contains name then return
  modify (·.insert name)
  unless (`Noctium).isPrefixOf (privateToUserName name) do return
  let info ← getConstInfo name
  let some value := info.value? (allowOpaque := true) | return
  for used in info.type.getUsedConstants do copy used
  if info.isTheorem && !force && strip (known (← getEnv)) info.type == info.type then return
  for used in value.getUsedConstants do copy used
  let held := known (← getEnv)
  if takesApart info then throwError "{name} takes a whole lowering state apart"
  let target := copyName name
  let type := strip held info.type
  let changed := strip held value
  if type == info.type && changed == value then return
  let value := changed
  match info with
  | .thmInfo proof =>
    addDecl (.thmDecl {proof with name := target, type := type, value := value, all := [target]})
  | .defnInfo body =>
    addDecl (.defnDecl {body with name := target, type := type, value := value, all := [target]})
  | _ => throwError "{name} is neither a definition nor a theorem"
  setReducibilityStatus target (← getReducibilityStatus name)
  modifyEnv (copies.addEntry · (name, target))

/-- The defining equations of a copy are the copied equations. -/
def copyEquations (name : Name) : StateT NameSet MetaM Unit := do
  let some equations ← getEqnsFor? name | return
  for equation in equations do copy equation (force := true)

initialize registerGetEqnsFn fun name => do
  let held := copies.getState (← getEnv)
  let some (source, _) := held.toList.find? (·.2 == name) | return none
  let some equations ← getEqnsFor? source | return none
  return some (equations.filterMap held.find?)

elab "reuse_free " names:ident+ : command => liftTermElabM do
  let mut seen : NameSet := {}
  for ident in names do
    let name ← realizeGlobalConstNoOverloadWithInfo ident
    (_, seen) ← (copy name (force := true)).run seen
  let made := (copies.getState (← getEnv)).toList
  for (source, _) in made do
    unless (← getConstInfo source).isTheorem || (privateToUserName source).isInternal do
      (_, seen) ← (copyEquations source).run seen

end Noctium.Verification.ReuseStrip
