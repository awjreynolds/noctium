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

/--
error: accept_entry has no rule for the effect 'readMap':
  Effect.readMap "rows" "row" Ty.bool Ty.bool (Expr.ref "wish")
-/
#guard_msgs (whitespace := lax) in
example (field : ctx.modulus = Field.modulus) :
    ∃ result, mapGate.run ctx [("wish", .bool true)] state = .ok result := by
  accept_entry

def writeWhen := gate [.writeCell "ready" .bool (.ref "wish")] [some (.ref "wish")]

/--
error: accept_entry has no rule for the effect 'writeCell' under a 'when' condition:
  Effect.writeCell "ready" Ty.bool (Expr.ref "wish")
-/
#guard_msgs (whitespace := lax) in
example (field : ctx.modulus = Field.modulus) :
    ∃ result, writeWhen.run ctx [("wish", .bool true)] state = .ok result := by
  accept_entry

def compares := gate [.require (.ult (.uint 5 1) (.uint 5 2))] [none]

/--
error: accept_entry has no rule for the expression 'ult' in
  (Expr.uint 5 1).ult (Expr.uint 5 2)
-/
#guard_msgs (whitespace := lax) in
example (field : ctx.modulus = Field.modulus) :
    ∃ result, compares.run ctx [("wish", .bool true)] state = .ok result := by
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
