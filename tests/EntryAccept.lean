import Noctium.Verification.EntryAcceptTactic

open Noctium Noctium.Verification.Entry

namespace EntryAcceptTests

variable {ctx : EvalContext} {state : LedgerState}

def gate (effects : List Effect) (guards : List (Option (Expr .bool))) : Entrypoint where
  name := "gate"
  circuit := {name := "gate", inputs := [⟨"wish", .bool, .«public», {}⟩]}
  effects := effects
  effectGuards := guards
  returns := [⟨"done", .bool, .ref "wish", {}⟩]

def openGate := gate [.readCell "ready" "before" .bool, .require (.ref "before"),
  .readCell "ready" "again" .bool, .writeCell "ready" .bool (.ref "wish")]
  [none, none, some (.ref "wish"), none]

theorem open_gate_accepts (field : ctx.modulus = Field.modulus) (wish : Bool)
    (ready : state.cells.lookup "ready" = some (.bool true)) :
    ∃ result, openGate.run ctx [("wish", .bool wish)] state = .ok result := by
  accept_entry

def simpleGate := gate [.readCell "ready" "before" .bool, .require (.ref "before")]

theorem gate_without_guard_list_accepts (field : ctx.modulus = Field.modulus) (wish : Bool)
    (ready : state.cells.lookup "ready" = some (.bool true)) :
    ∃ result, (simpleGate []).run ctx [("wish", .bool wish)] state = .ok result := by
  accept_entry

theorem gate_with_empty_guards_accepts (field : ctx.modulus = Field.modulus) (wish : Bool)
    (ready : state.cells.lookup "ready" = some (.bool true)) :
    ∃ result, (simpleGate [none, none]).run ctx [("wish", .bool wish)] state = .ok result := by
  accept_entry

theorem gate_without_effects_accepts (field : ctx.modulus = Field.modulus) (wish : Bool) :
    ∃ result, (gate [] []).run ctx [("wish", .bool wish)] state = .ok result := by
  accept_entry

/--
error: accept_entry needs one guard for each effect, or no guard list
ctx : EvalContext
state : LedgerState
field : ctx.modulus = Field.modulus
ready : List.lookup "ready" state.cells = some (Value.bool true)
⊢ [].length = [Effect.require (Expr.ref "before")].length
-/
#guard_msgs (whitespace := lax) in
example (field : ctx.modulus = Field.modulus)
    (ready : state.cells.lookup "ready" = some (.bool true)) :
    ∃ result, (simpleGate [none]).run ctx [("wish", .bool true)] state = .ok result := by
  accept_entry

/--
error: accept_entry needs one guard for each effect, or no guard list
-/
#guard_msgs in
example (field : ctx.modulus = Field.modulus) :
    ∃ result, (gate [] [none]).run ctx [("wish", .bool true)] state = .ok result := by
  accept_entry

theorem open_gate_takes_only_its_input {inputs : EvalEnv} {result : EvalEnv × LedgerState}
    (ran : openGate.run ctx inputs state = .ok result) :
    ∃ wish : Bool, inputs = [("wish", .bool wish)] := by
  obtain ⟨wish, rfl, _⟩ := run_single (name := "wish") (ty := .bool) rfl ran
  exact ⟨wish, rfl⟩

/--
error: accept_entry needs this assert as a fact in the context
case good
ctx : EvalContext
state : LedgerState
field : ctx.modulus = Field.modulus
closed : List.lookup "ready" state.cells = some (Value.bool false)
⊢ false = true
-/
#guard_msgs (whitespace := lax) in
example (field : ctx.modulus = Field.modulus)
    (closed : state.cells.lookup "ready" = some (.bool false)) :
    ∃ result, openGate.run ctx [("wish", .bool true)] state = .ok result := by
  accept_entry

/--
error: accept_entry needs this stored value as a fact in the context
case stored
ctx : EvalContext
state : LedgerState
field : ctx.modulus = Field.modulus
⊢ List.lookup "ready" state.resetCallEffects.cells = some (Value.pack Ty.bool ?value)
-/
#guard_msgs (whitespace := lax) in
example (field : ctx.modulus = Field.modulus) :
    ∃ result, openGate.run ctx [("wish", .bool true)] state = .ok result := by
  accept_entry

def mapGate := gate [.readMap "rows" "row" .bool .bool (.ref "wish")] [none]

example (field : ctx.modulus = Field.modulus)
    (stored : state.maps.lookup "rows" = some [(.bool true, .bool false)]) :
    ∃ result, mapGate.run ctx [("wish", .bool true)] state = .ok result := by
  accept_entry

def writeWhen := gate [.writeCell "ready" .bool (.ref "wish")] [some (.ref "wish")]

example (field : ctx.modulus = Field.modulus)
    (ready : state.cells.lookup "ready" = some (.bool false)) :
    ∃ result, writeWhen.run ctx [("wish", .bool true)] state = .ok result := by
  accept_entry

def compares := gate [.require (.boolAnd (.ult (.uint 5 1) (.uint 5 2))
  (.eq (.uint 5 3) (.uint 5 3)))] [none]

example (field : ctx.modulus = Field.modulus) :
    ∃ result, compares.run ctx [("wish", .bool true)] state = .ok result := by
  accept_entry

def computed := gate [
  .require (.eq (.cast .native (.cast (.uint 7) (.usub (.uadd (.uint 2 1) (.uint 3 2))
    (.umul (.uint 1 1) (.uint 1 1))))) (.native 2)),
  .require (.letE "test" (.eq (.bool true) (.bool true))
    (.assertE (.ref "test") (.copyValue (.select (.ref "test") (.bool true) (.bool false))))),
  .require (.eq (.cast (.uint 5) (.sub (.mul (.add (.native 1) (.native 1)) (.native 2))
    (.native 1))) (.uint 5 3))] []

example (field : ctx.modulus = Field.modulus) :
    ∃ result, computed.run ctx [("wish", .bool true)] state = .ok result := by
  have nonzero : (ctx.modulus == 0) = false := by rw [field]; decide
  accept_entry

def mapWrites := gate [.readMember "rows" "seen" .bool .bool (.ref "wish"),
  .requireAbsent "rows" .bool (.ref "wish"),
  .writeMap "rows" .bool .bool (.ref "wish") (.bool true)] [none, none, some (.bool true)]

example (field : ctx.modulus = Field.modulus) (empty : state.maps.lookup "rows" = some []) :
    ∃ result, mapWrites.run ctx [("wish", .bool true)] state = .ok result := by
  accept_entry

def conditionalMap := gate [.readMap "rows" "seen" .bool .bool (.ref "wish"),
  .require (.ref "seen")] [some (.bool true), some (.bool true)]

example (field : ctx.modulus = Field.modulus)
    (stored : state.maps.lookup "rows" = some [(.bool true, .bool true)]) :
    ∃ result, conditionalMap.run ctx [("wish", .bool true)] state = .ok result := by
  accept_entry

def guardedByMember := gate [.readMember "rows" "seen" .bool .bool (.ref "wish"),
  .readMap "rows" "row" .bool .bool (.ref "wish"),
  .require (.boolOr (.ref "row") (.ref "wish"))]
  [none, some (.ref "seen"), none]

example {rows : List (Value × Value)} (field : ctx.modulus = Field.modulus)
    (stored : state.maps.lookup "rows" = some rows) (typed : TypedRows ctx .bool .bool rows)
    (found : rows.lookup (.bool true) = some (.bool true))
    (known : (rows.lookup (Value.pack .bool true)).isSome = true) :
    ∃ result, guardedByMember.run ctx [("wish", .bool true)] state = .ok result := by
  accept_entry

example {rows : List (Value × Value)} (field : ctx.modulus = Field.modulus)
    (stored : state.maps.lookup "rows" = some rows) (typed : TypedRows ctx .bool .bool rows)
    (unknown : (rows.lookup (Value.pack .bool true)).isSome = false) :
    ∃ result, guardedByMember.run ctx [("wish", .bool true)] state = .ok result := by
  accept_entry

/--
error: accept_entry needs ctx.modulus = Field.modulus as a fact in the context
case h.field
ctx : EvalContext
state : LedgerState
⊢ ctx.modulus = Field.modulus
-/
#guard_msgs (whitespace := lax) in
example : ∃ result, openGate.run ctx [("wish", .bool true)] state = .ok result := by
  accept_entry

run_cmd do
  for root in [``open_gate_accepts, ``gate_without_guard_list_accepts,
      ``gate_with_empty_guards_accepts, ``gate_without_effects_accepts,
      ``open_gate_takes_only_its_input] do
    for used in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

end EntryAcceptTests
