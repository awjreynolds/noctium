import proofs.BoundedScalarsVerification

/-! A declaration-specific comparison for examples/BoundedScalars.lean.
Only diagnostic locations are erased. The frontend and parser remain trusted. -/
namespace Noctium.BoundedScalarsElaboration

open BoundedScalarsVerification

def eraseLocations (contract : Contract) : Contract :=
  { contract with
    span := {}
    state := contract.state.map fun decl => { decl with span := {} }
    entrypoints := contract.entrypoints.map fun ep =>
      { ep with
        span := {}
        effectSpans := []
        circuit := { ep.circuit with
          span := {}
          inputs := ep.circuit.inputs.map fun arg => { arg with span := {} }
          outputs := ep.circuit.outputs.map fun out => { out with span := {} } } } }

/-- The local sum introduces a self-equality before the explicit assertion.
The internal output supplies the write. No public call return is declared. -/
def reviewed : Contract :=
  let sum := Expr.uadd (Expr.ref "left" : Expr (.uint 255)) (Expr.ref "right" : Expr (.uint 255))
  let circuit : Circuit := {
    name := "boundedRelation"
    inputs := [⟨"expected", .uint 510, .«public», {}⟩,
      ⟨"left", .uint 255, .«private», {}⟩, ⟨"right", .uint 255, .«private», {}⟩]
    constraints := [sum.eq sum, sum.eq (.ref "expected")]
    outputs := [⟨"result", .uint 510, .ref "expected", {}⟩] }
  { name := "BoundedScalars"
    state := [{ name := "total", kind := .cell (.uint 510) }]
    entrypoints := [{
      name := "apply"
      circuit := circuit
      effectGuards := [none, none, none]
      effects := [.readCell "total" "old" (.uint 510),
        .require ((Expr.cast .native (Expr.ref "old" : Expr (.uint 510))).eq (.native 0)),
        .writeCell "total" (.uint 510) (.ref "result")] }] }

theorem exact_declaration : eraseLocations BoundedScalars = reviewed := by
  with_unfolding_all rfl

/-- Interpret the bounded addition and zero guard directly. A refusal
has no successor. The observation excludes diagnostic error strings. -/
def meaning (expected prior : Fin 511) (left right : Fin 256) : Option (EvalEnv × LedgerState) :=
  if left.val + right.val = expected.val ∧ prior.val = 0 then
    some ([("result", .uint 510 expected.val)], state expected.val)
  else none

theorem decision (expected prior : Fin 511) (left right : Fin 256) :
    (applyEntry.run context (inputEnvironment ⟨expected, left, right⟩) (state prior)).toOption =
      meaning expected prior left right := by
  let input : Inputs := ⟨expected, left, right⟩
  have spec := fun outputs after => apply_success_iff input prior outputs after
    (Nat.le_of_lt_succ prior.isLt) (Nat.le_of_lt_succ expected.isLt)
    (Nat.le_of_lt_succ left.isLt) (Nat.le_of_lt_succ right.isLt)
  unfold meaning
  split
  · next h =>
      rw [(spec _ _).mpr ⟨h.1.symm, h.2, rfl, rfl⟩]
      rfl
  · next h =>
      cases result : applyEntry.run context (inputEnvironment input) (state prior) with
      | error => rfl
      | ok pair =>
        obtain ⟨outputs, after⟩ := pair
        obtain ⟨sum, zero, _⟩ := (spec outputs after).mp result
        exact False.elim (h ⟨sum.symm, zero⟩)

#print axioms exact_declaration
#print axioms decision

section MutationControls

private def mutateEntry (edit : Entrypoint → Entrypoint) : Contract :=
  { BoundedScalars with entrypoints := BoundedScalars.entrypoints.map edit }

private def swapVisibility : Contract :=
  mutateEntry fun operation => { operation with circuit := { operation.circuit with
    inputs := operation.circuit.inputs.map fun input =>
      if input.name == "expected" then { input with visibility := .«private» }
      else if input.name == "left" then { input with visibility := .«public» }
      else input } }

private def changedGuard : Contract :=
  let requirement : Effect := .require ((Expr.cast .native (Expr.ref "old" : Expr (.uint 510))).eq (.native 1))
  mutateEntry fun operation => { operation with effects := operation.effects.set 1 requirement }

private def addedReturn : Contract :=
  mutateEntry fun operation => { operation with returns := [⟨"observed", .uint 510, .ref "result", {}⟩] }

private def guardAtZero (contract : Contract) : Option _root_.Bool := do
  let operation ← contract.entrypoints[0]?
  let .require check ← operation.effects[1]? | none
  (check.eval context [("old", .uint 510 0)]).toOption

/-- The mutations edit the imported declaration before normalization. Each
projection witnesses a semantic or ABI difference after location erasure. -/
theorem rejects_swapped_visibility : eraseLocations swapVisibility ≠ reviewed := by
  intro accepted
  have same := congrArg (fun c : Contract =>
    c.entrypoints.flatMap fun operation => operation.circuit.inputs.map fun input => (input.name, input.visibility)) accepted
  change [("expected", Visibility.«private»), ("left", Visibility.«public»), ("right", Visibility.«private»)] =
    [("expected", Visibility.«public»), ("left", Visibility.«private»), ("right", Visibility.«private»)] at same
  contradiction

theorem rejects_changed_total_guard : eraseLocations changedGuard ≠ reviewed := by
  intro accepted
  have same := congrArg guardAtZero accepted
  have before : guardAtZero (eraseLocations changedGuard) = some Bool.false := by with_unfolding_all rfl
  have after : guardAtZero reviewed = some Bool.true := by with_unfolding_all rfl
  rw [before, after] at same
  contradiction

theorem rejects_added_return : eraseLocations addedReturn ≠ reviewed := by
  intro accepted
  have same := congrArg (fun c : Contract =>
    c.entrypoints.flatMap fun operation => operation.returns.map fun result => result.name) accepted
  change ["observed"] = [] at same
  contradiction

end MutationControls

end Noctium.BoundedScalarsElaboration
