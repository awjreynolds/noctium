import Noctium.Frontend
import Noctium.Semantics

/-!
The migration of `tests/layout-migration` keeps the contract's total.

Each statement runs the entrypoints of the three compiled sources in Noctium's source
evaluator on the two raw slot values that the ledger stores. The circuits, the host and the
ledger are outside these theorems.
-/

open Lean Elab Command in
/-- Elaborate a compiled source in the current namespace. The three versions share one
contract name, so they cannot be imported together. -/
elab "include_source " path:str : command => do
  let file := path.getString
  let input := Parser.mkInputContext (← IO.FS.readFile file) file
  let (_, start, reported) ← Parser.parseHeader input
  let mut parser := start
  let mut messages := reported
  repeat
    let scope := (← get).scopes.head!
    let context : Parser.ParserModuleContext := {
      env := ← getEnv
      options := scope.opts
      currNamespace := scope.currNamespace
      openDecls := scope.openDecls }
    let (command, next, found) := Parser.parseCommand input context parser messages
    if found.hasErrors then throwError "{file} does not parse"
    if Parser.isTerminalCommand command then break
    elabCommand command
    parser := next
    messages := found

namespace ByteTotalMigration

namespace Prior
include_source "tests/layout-migration/prior/ByteTotal.lean"
end Prior
namespace Step
include_source "tests/layout-migration/migration/ByteTotal.lean"
end Step
namespace Next
include_source "tests/layout-migration/next/ByteTotal.lean"
end Next

open Noctium

/-- The pinned field, with every cryptographic oracle left unavailable. -/
def context : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

/-- The two raw slot values at the contract's address. -/
abbrev Slots := Nat × Nat

/-- Read the slots in declaration order through one version's declared cell types. -/
def view (contract : Contract) (slots : Slots) : Option LedgerState :=
  match contract.state with
  | [⟨first, .«cell» (.uint firstMaximum), _, _, none⟩,
     ⟨second, .«cell» (.uint secondMaximum), _, _, none⟩] =>
    if slots.1 ≤ firstMaximum ∧ slots.2 ≤ secondMaximum then
      some {cells := [(first, .uint firstMaximum slots.1), (second, .uint secondMaximum slots.2)]}
    else none
  | _ => none

/-- The slots that a later state stores under the contract's declared names. -/
def slots (contract : Contract) (state : LedgerState) : Option Slots :=
  match contract.state.map (fun declared => state.cells.lookup declared.name) with
  | [some (.uint _ first), some (.uint _ second)] => some (first, second)
  | _ => none

/-- Run one entrypoint without arguments on the raw slots. -/
def run (contract : Contract) (name : String) (before : Slots) : Option (EvalEnv × Slots) := do
  let operation ← contract.entrypoints.find? (·.name == name)
  let state ← view contract before
  let (returned, next) ← (operation.run context [] state).toOption
  return (returned, ← slots contract next)

/-- The total that a version's own `total` entrypoint returns. -/
def total (contract : Contract) (before : Slots) : Option Nat :=
  match run contract "total" before with
  | some ([("value", .uint 65535 value)], _) => some value
  | _ => none

/-- The slots after a successful migration call. -/
def migrate (before : Slots) : Option Slots := (run Step.ByteTotal "migrate" before).map (·.2)

theorem small (value : Nat) (bound : value ≤ 65535) : value < Field.modulus :=
  Nat.lt_of_le_of_lt bound (by decide)

def priorTotal : Entrypoint := Prior.ByteTotal.entrypoints[1]
def nextTotal : Entrypoint := Next.ByteTotal.entrypoints[1]
def migration : Entrypoint := Step.ByteTotal.entrypoints[0]

theorem run_without_inputs (operation : Entrypoint) (state : LedgerState)
    (disclosed : (Disclosure.entrypoint operation).isOk = Bool.true)
    (circuit : operation.circuit.run context [] = .ok [])
    (paged : operation.pagedBindings = []) (pagedV2 : operation.pagedBindingsV2 = []) :
    operation.run context [] state = (do
      let (env, next) ← runEffectsWithGuardsAndEnv context operation.effects
        operation.effectGuards []
        {state with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}
      let returned ← operation.evalReturns context env
      pure (returned, next)) := by
  unfold Entrypoint.run
  cases result : Disclosure.entrypoint operation with
  | error => simp [result, Except.isOk, Except.toBool] at disclosed
  | ok =>
    simp only [circuit, paged, pagedV2]
    rfl

@[simp] theorem context_paged : context.pagedBindings = [] := rfl
@[simp] theorem context_pagedV2 : context.pagedBindingsV2 = [] := rfl

theorem effect_step (effect : Effect) (rest : List Effect) (env : EvalEnv) (state : LedgerState) :
    runEffectsWithEnv context (effect :: rest) env state =
      (runEffectWithEnv context effect env state >>= fun frame =>
        runEffectsWithEnv context rest frame.1 frame.2) := by
  unfold runEffectsWithEnv
  rw [List.foldlM_cons]
  cases effect <;> rfl

theorem read_step (name destination : String) (maximum value : Nat) (env : EvalEnv)
    (state : LedgerState) (published : state.pagedPublished = [])
    (stored : state.cells.lookup name = some (.uint maximum value))
    (bound : value ≤ maximum) (narrow : maximum ≤ 65535) :
    runEffectWithEnv context (.readCell name destination (.uint maximum)) env state =
      .ok ((destination, .uint maximum value) :: env, state) := by
  have a : value < context.modulus := small _ (by omega)
  have b : maximum ≤ ScalarPolicy.maxUint := Nat.le_trans narrow (by decide)
  simp [runEffectWithEnv, published, stored, Value.as, canonical_eq, Value.pack, bound, b, a]
  try rfl

theorem write_step (name : String) (maximum old value : Nat) (expression : Expr (.uint maximum))
    (env : EvalEnv) (state : LedgerState)
    (stored : state.cells.lookup name = some (.uint maximum old))
    (evaluated : expression.eval context env = .ok value) :
    runEffectWithEnv context (.writeCell name (.uint maximum) expression) env state =
      .ok (env, {state with cells := updateAssoc name (.uint maximum value) state.cells}) := by
  simp [runEffectWithEnv, stored, Value.as, Value.pack, evaluated]
  rfl

theorem write_error (name : String) (maximum old : Nat) (expression : Expr (.uint maximum))
    (message : String) (env : EvalEnv) (state : LedgerState)
    (stored : state.cells.lookup name = some (.uint maximum old))
    (evaluated : expression.eval context env = .error message) :
    runEffectWithEnv context (.writeCell name (.uint maximum) expression) env state =
      .error message := by
  simp [runEffectWithEnv, stored, Value.as, evaluated]
  rfl

theorem ref_eval (name : String) (maximum value : Nat) (env : EvalEnv)
    (stored : env.lookup name = some (.uint maximum value))
    (bound : value ≤ maximum) (narrow : maximum ≤ 65535) :
    (Expr.ref name : Expr (.uint maximum)).eval context env = .ok value := by
  have a : value < context.modulus := small _ (by omega)
  have b : maximum ≤ ScalarPolicy.maxUint := Nat.le_trans narrow (by decide)
  simp [Expr.eval, stored, Value.as, canonical_eq, bound, b, a]
  try rfl

theorem constant_eval (value : Nat) (env : EvalEnv) (narrow : value ≤ 65535) :
    (Expr.uint value value).eval context env = .ok value := by
  have a : value < context.modulus := small _ narrow
  have b : value ≤ ScalarPolicy.maxUint := Nat.le_trans narrow (by decide)
  simp [Expr.eval, canonical_eq, a, b]
  rfl

theorem cast_eval (source target value : Nat) (expression : Expr (.uint source)) (env : EvalEnv)
    (evaluated : expression.eval context env = .ok value)
    (small_ : value ≤ 65535) (narrow : target ≤ 65535) :
    (Expr.cast (.uint target) expression).eval context env =
      if value ≤ target then .ok value
      else .error "scalar conversion exceeds unsigned bound" := by
  have a : value < context.modulus := small _ small_
  have b : target ≤ ScalarPolicy.maxUint := Nat.le_trans narrow (by decide)
  simp only [Expr.eval, evaluated]
  change (if (decide (target ≤ ScalarPolicy.maxUint) && decide (value ≤ target) &&
      decide (value < Field.modulus)) = Bool.true then Except.ok value else _) = _
  have c : value < Field.modulus := a
  simp [b, c]

theorem sum_eval (m n left right : Nat) (first : Expr (.uint m)) (second : Expr (.uint n))
    (env : EvalEnv) (l : first.eval context env = .ok left)
    (r : second.eval context env = .ok right)
    (bound : left + right ≤ m + n) (narrow : m + n ≤ 65535) :
    (Expr.uadd first second).eval context env = .ok (left + right) := by
  have a : left + right < Field.modulus := small _ (by omega)
  have b : m + n ≤ ScalarPolicy.maxUint := Nat.le_trans narrow (by decide)
  simp only [Expr.eval, l, r]
  change (if (decide (m + n ≤ ScalarPolicy.maxUint) && decide (left + right ≤ m + n) &&
      decide (left + right < Field.modulus)) = Bool.true then Except.ok (left + right) else _) = _
  simp [a, b, bound]

theorem product_eval (m n left right : Nat) (first : Expr (.uint m)) (second : Expr (.uint n))
    (env : EvalEnv) (l : first.eval context env = .ok left)
    (r : second.eval context env = .ok right)
    (bound : left * right ≤ m * n) (narrow : m * n ≤ 65535) :
    (Expr.umul first second).eval context env = .ok (left * right) := by
  have a : left * right < Field.modulus := small _ (by omega)
  have b : m * n ≤ ScalarPolicy.maxUint := Nat.le_trans narrow (by decide)
  simp only [Expr.eval, l, r]
  change (if (decide (m * n ≤ ScalarPolicy.maxUint) && decide (left * right ≤ m * n) &&
      decide (left * right < Field.modulus)) = Bool.true then Except.ok (left * right) else _) = _
  simp [a, b, bound]

theorem prior_guards (state : LedgerState) :
    runEffectsWithGuardsAndEnv context priorTotal.effects priorTotal.effectGuards [] state =
      runEffectsWithEnv context priorTotal.effects [] state := rfl
theorem next_guards (state : LedgerState) :
    runEffectsWithGuardsAndEnv context nextTotal.effects nextTotal.effectGuards [] state =
      runEffectsWithEnv context nextTotal.effects [] state := rfl
theorem migration_guards (state : LedgerState) :
    runEffectsWithGuardsAndEnv context migration.effects migration.effectGuards [] state =
      runEffectsWithEnv context migration.effects [] state := rfl

theorem require_step (condition : Expr .bool) (holds : _root_.Bool) (env : EvalEnv)
    (state : LedgerState)
    (evaluated : condition.eval context env = .ok holds) :
    runEffectWithEnv context (.require condition) env state =
      if holds then .ok (env, state) else .error "state transition guard failed" := by
  simp [runEffectWithEnv, evaluated]
  cases holds <;> rfl

theorem eq_eval (maximum left right : Nat) (first second : Expr (.uint maximum)) (env : EvalEnv)
    (l : first.eval context env = .ok left) (r : second.eval context env = .ok right) :
    (Expr.eq first second).eval context env = .ok (left == right) := by
  simp only [Expr.eval, l, r]
  rfl

theorem ok_bind {α β : Type} (value : α) (next : α → Except String β) :
    (Except.ok value >>= next) = next value := rfl
theorem error_bind {α β : Type} (message : String) (next : α → Except String β) :
    ((Except.error message : Except String α) >>= next) = .error message := rfl
theorem no_effects (env : EvalEnv) (state : LedgerState) :
    runEffectsWithEnv context [] env state = .ok (env, state) := rfl

/-- The state that a version's declared names give two raw slot values. -/
abbrev cells (first : String) (firstMaximum : Nat) (second : String) (secondMaximum : Nat)
    (values : Slots) : LedgerState :=
  {cells := [(first, .uint firstMaximum values.1), (second, .uint secondMaximum values.2)]}

theorem cast_error (source target : Nat) (expression : Expr (.uint source)) (message : String)
    (env : EvalEnv) (evaluated : expression.eval context env = .error message) :
    (Expr.cast (.uint target) expression).eval context env = .error message := by
  simp only [Expr.eval, evaluated]
  rfl

theorem sum_error_left (m n : Nat) (first : Expr (.uint m)) (message : String)
    (second : Expr (.uint n)) (env : EvalEnv)
    (evaluated : first.eval context env = .error message) :
    (Expr.uadd first second).eval context env = .error message := by
  simp only [Expr.eval, evaluated]
  rfl

theorem sum_error (m n left : Nat) (first : Expr (.uint m)) (second : Expr (.uint n))
    (message : String) (env : EvalEnv) (l : first.eval context env = .ok left)
    (evaluated : second.eval context env = .error message) :
    (Expr.uadd first second).eval context env = .error message := by
  simp only [Expr.eval, l, evaluated]
  rfl

theorem product_error (m n : Nat) (first : Expr (.uint m)) (message : String)
    (second : Expr (.uint n)) (env : EvalEnv)
    (evaluated : first.eval context env = .error message) :
    (Expr.umul first second).eval context env = .error message := by
  simp only [Expr.eval, evaluated]
  rfl

theorem migration_effects (first second : Nat) (h1 : first ≤ 65535) (h2 : second ≤ 65535) :
    runEffectsWithEnv context migration.effects []
      (cells "sum" 65535 "layout" 65535 (first, second)) =
    if first ≤ 255 ∧ second ≤ 255 then
      .ok ([("oldHigh", .uint 65535 second), ("oldLow", .uint 65535 first)],
        cells "layout" 65535 "sum" 65535 (512, first + second * 256))
    else .error "scalar conversion exceeds unsigned bound" := by
  let env : EvalEnv := [("oldHigh", .uint 65535 second), ("oldLow", .uint 65535 first)]
  have low := ref_eval "oldLow" 65535 first env rfl h1 (by decide)
  have high := ref_eval "oldHigh" 65535 second env rfl h2 (by decide)
  have lowByte := cast_eval 65535 255 first _ env low h1 (by decide)
  have highByte := cast_eval 65535 255 second _ env high h2 (by decide)
  change runEffectsWithEnv context [_, _, _, _] _ _ = _
  rw [effect_step, read_step _ _ _ first _ _ rfl rfl h1 (by decide), ok_bind,
    effect_step, read_step _ _ _ second _ _ rfl rfl h2 (by decide), ok_bind, effect_step]
  by_cases a : first ≤ 255
  · by_cases b : second ≤ 255
    · rw [ite_eq_left a] at lowByte
      rw [ite_eq_left b] at highByte
      have product := product_eval 255 256 second 256 _ _ env highByte
        (constant_eval 256 env (by decide)) (by omega) (by decide)
      have sum := sum_eval 255 (255 * 256) first (second * 256) _ _ env lowByte product
        (by omega) (by decide)
      have stored := cast_eval _ 65535 _ _ env sum (by omega) (by decide)
      rw [ite_eq_left (by omega)] at stored
      have number := cast_eval _ 65535 _ _ env (constant_eval 512 env (by decide))
        (by decide) (by decide)
      rw [ite_eq_left (by decide)] at number
      rw [write_step "sum" 65535 first _ _ _ _ rfl stored, ok_bind, effect_step,
        write_step "layout" 65535 second _ _ _ _ rfl number, ok_bind, no_effects,
        ite_eq_left ⟨a, b⟩]
      simp [updateAssoc, env]
    · rw [ite_eq_left a] at lowByte
      rw [ite_eq_right b] at highByte
      have stored := cast_error _ 65535 _ _ env (sum_error 255 (255 * 256) first _ _ _ env
        lowByte (product_error 255 256 _ _ (.uint 256 256) env highByte))
      rw [write_error "sum" 65535 first _ _ _ _ rfl stored, error_bind,
        ite_eq_right (fun both => b both.2)]
  · rw [ite_eq_right a] at lowByte
    have stored := cast_error _ 65535 _ _ env (sum_error_left 255 (255 * 256) _ _
      (.umul (.cast (.uint 255) (.ref "oldHigh" : Expr (.uint 65535))) (.uint 256 256))
      env lowByte)
    rw [write_error "sum" 65535 first _ _ _ _ rfl stored, error_bind,
      ite_eq_right (fun both => a both.1)]

theorem returned_number (operation : Entrypoint) (name : String) (maximum value : Nat)
    (expression : Expr (.uint maximum)) (span : SourceSpan) (env : EvalEnv)
    (returns : operation.returns = [⟨name, .uint maximum, expression, span⟩])
    (evaluated : expression.eval context env = .ok value)
    (bound : value ≤ maximum) (narrow : maximum ≤ 65535) :
    operation.evalReturns context env = .ok [(name, .uint maximum value)] := by
  have a : value < context.modulus := small _ (by omega)
  have b : maximum ≤ ScalarPolicy.maxUint := Nat.le_trans narrow (by decide)
  simp [Entrypoint.evalReturns, returns, evaluated, canonical_eq, b, Value.pack]
  rw [ok_bind, ite_eq_right (fun outside => absurd a (Nat.not_lt.mpr (outside bound)))]
  rfl

theorem prior_total_run (first second : Nat) (h1 : first ≤ 255) (h2 : second ≤ 255) :
    priorTotal.run context [] (cells "low" 255 "high" 255 (first, second)) =
      .ok ([("value", .uint 65535 (first + second * 256))],
        cells "low" 255 "high" 255 (first, second)) := by
  let env : EvalEnv := [("highByte", .uint 255 second), ("lowByte", .uint 255 first)]
  have low := ref_eval "lowByte" 255 first env rfl h1 (by decide)
  have high := ref_eval "highByte" 255 second env rfl h2 (by decide)
  have product := product_eval 255 256 second 256 _ _ env high
    (constant_eval 256 env (by decide)) (by omega) (by decide)
  have sum := sum_eval 255 (255 * 256) first (second * 256) _ _ env low product
    (by omega) (by decide)
  have value := cast_eval _ 65535 _ _ env sum (by omega) (by decide)
  rw [ite_eq_left (by omega)] at value
  rw [run_without_inputs priorTotal _ (by decide +kernel) rfl rfl rfl, prior_guards]
  change (runEffectsWithEnv context [_, _] _ _ >>= _) = _
  rw [effect_step, read_step _ _ _ first _ _ rfl rfl h1 (by decide), ok_bind,
    effect_step, read_step _ _ _ second _ _ rfl rfl h2 (by decide), ok_bind, no_effects, ok_bind]
  change (Entrypoint.evalReturns context priorTotal env >>= _) = _
  rw [returned_number priorTotal "value" 65535 _ _ _ env rfl value (by omega) (by decide)]
  rfl

theorem next_total_run (first second : Nat) (h1 : first ≤ 65535) (h2 : second ≤ 65535) :
    nextTotal.run context [] (cells "sum" 65535 "layout" 65535 (first, second)) =
      if second = 512 then .ok ([("value", .uint 65535 first)],
        cells "sum" 65535 "layout" 65535 (first, second))
      else .error "state transition guard failed" := by
  let env : EvalEnv := [("version", .uint 65535 second)]
  have version := ref_eval "version" 65535 second env rfl h2 (by decide)
  have number := cast_eval _ 65535 _ _ env (constant_eval 512 env (by decide))
    (by decide) (by decide)
  rw [ite_eq_left (by decide)] at number
  have equal := eq_eval 65535 _ _ _ _ env version number
  rw [run_without_inputs nextTotal _ (by decide +kernel) rfl rfl rfl, next_guards]
  change (runEffectsWithEnv context [_, _, _] _ _ >>= _) = _
  rw [effect_step, read_step _ _ _ second _ _ rfl rfl h2 (by decide), ok_bind,
    effect_step, require_step _ _ _ _ equal]
  by_cases same : second = 512
  · subst same
    have value := ref_eval "current" 65535 first
      [("current", .uint 65535 first), ("version", .uint 65535 512)] rfl h1 (by decide)
    simp only [BEq.rfl, ite_true, ok_bind]
    rw [effect_step, read_step _ _ _ first _ _ rfl rfl h1 (by decide), ok_bind,
      no_effects, ok_bind]
    change (Entrypoint.evalReturns context nextTotal _ >>= _) = _
    rw [returned_number nextTotal "value" 65535 _ _ _ _ rfl value h1 (by decide)]
    rfl
  · simp [same, error_bind]

theorem run_found (contract : Contract) (name : String) (operation : Entrypoint) (before : Slots)
    (found : contract.entrypoints.find? (·.name == name) = some operation) :
    run contract name before = (do
      let state ← view contract before
      let (returned, next) ← (operation.run context [] state).toOption
      return (returned, ← slots contract next)) := by
  simp [run, found]

theorem prior_view (before : Slots) : view Prior.ByteTotal before =
    if before.1 ≤ 255 ∧ before.2 ≤ 255 then some (cells "low" 255 "high" 255 before)
    else none := rfl
theorem next_view (before : Slots) : view Next.ByteTotal before =
    if before.1 ≤ 65535 ∧ before.2 ≤ 65535 then some (cells "sum" 65535 "layout" 65535 before)
    else none := rfl
theorem step_view (before : Slots) : view Step.ByteTotal before =
    if before.1 ≤ 65535 ∧ before.2 ≤ 65535 then some (cells "sum" 65535 "layout" 65535 before)
    else none := rfl

/-- Version 1's `total` on any two raw slots. -/
theorem prior_total (first second : Nat) : total Prior.ByteTotal (first, second) =
    if first ≤ 255 ∧ second ≤ 255 then some (first + second * 256) else none := by
  rw [total, run_found _ _ priorTotal _ rfl, prior_view]
  by_cases fits : first ≤ 255 ∧ second ≤ 255
  · simp only [fits, and_self, ite_true]
    rw [Option.bind_eq_bind, Option.bind_some, prior_total_run first second fits.1 fits.2]
    rfl
  · rw [ite_eq_right fits, ite_eq_right fits]
    rfl

/-- Version 2's `total` on any two raw slots. -/
theorem next_total (first second : Nat) : total Next.ByteTotal (first, second) =
    if first ≤ 65535 ∧ second = 512 then some first else none := by
  rw [total, run_found _ _ nextTotal _ rfl, next_view]
  by_cases fits : first ≤ 65535 ∧ second ≤ 65535
  · rw [ite_eq_left fits, Option.bind_eq_bind, Option.bind_some,
      next_total_run first second fits.1 fits.2]
    by_cases same : second = 512
    · rw [ite_eq_left same, ite_eq_left ⟨fits.1, same⟩]
      rfl
    · rw [ite_eq_right same, ite_eq_right (fun both => same both.2)]
      rfl
  · rw [ite_eq_right fits, ite_eq_right (fun both => fits ⟨both.1, by omega⟩)]
    rfl

/-- The migration on any two raw slots. It succeeds exactly on a version 1 state. -/
theorem migrate_exact (first second : Nat) : migrate (first, second) =
    if first ≤ 255 ∧ second ≤ 255 then some (first + second * 256, 512) else none := by
  rw [migrate, run_found _ _ migration _ rfl, step_view]
  by_cases fits : first ≤ 65535 ∧ second ≤ 65535
  · rw [ite_eq_left fits, Option.bind_eq_bind, Option.bind_some,
      run_without_inputs migration _ (by decide +kernel) rfl rfl rfl, migration_guards]
    change Option.map _ (Option.bind (Except.toOption
      (runEffectsWithEnv context migration.effects [] _ >>= _)) _) = _
    rw [migration_effects first second fits.1 fits.2]
    by_cases bytes : first ≤ 255 ∧ second ≤ 255
    · rw [ite_eq_left bytes, ite_eq_left bytes]
      rfl
    · rw [ite_eq_right bytes, ite_eq_right bytes]
      rfl
  · rw [ite_eq_right fits, ite_eq_right (fun both => fits ⟨by omega, by omega⟩)]
    rfl

/-- Every version 1 state migrates, and version 2 then returns version 1's total. -/
theorem migration_preserves_total (before : Slots) (value : Nat)
    (decoded : total Prior.ByteTotal before = some value) :
    ∃ after, migrate before = some after ∧ total Next.ByteTotal after = some value := by
  obtain ⟨first, second⟩ := before
  rw [prior_total] at decoded
  split at decoded
  · rename_i bytes
    refine ⟨(first + second * 256, 512), by rw [migrate_exact, ite_eq_left bytes], ?_⟩
    rw [next_total, ite_eq_left ⟨by omega, rfl⟩]
    exact decoded
  · contradiction

/-- A successful migration started from a version 1 state, whatever the slots held. -/
theorem migration_requires_prior (before after : Slots) (done : migrate before = some after) :
    ∃ value, total Prior.ByteTotal before = some value ∧
      total Next.ByteTotal after = some value := by
  obtain ⟨first, second⟩ := before
  rw [migrate_exact] at done
  split at done
  · rename_i bytes
    refine ⟨first + second * 256, by rw [prior_total, ite_eq_left bytes], ?_⟩
    rw [← Option.some.inj done, next_total, ite_eq_left ⟨by omega, rfl⟩]
  · contradiction

/-- No raw slots are readable by both versions, so neither version can misread the other. -/
theorem versions_disjoint (raw : Slots) :
    total Prior.ByteTotal raw = none ∨ total Next.ByteTotal raw = none := by
  obtain ⟨first, second⟩ := raw
  rw [prior_total, next_total]
  by_cases marked : second = 512
  · exact .inl (ite_eq_right (by omega))
  · exact .inr (ite_eq_right (fun both => marked both.2))

/-- The migration cannot run on any state that version 2 can read. -/
theorem migration_runs_once (raw : Slots) (value : Nat)
    (migrated : total Next.ByteTotal raw = some value) : migrate raw = none := by
  obtain ⟨first, second⟩ := raw
  rw [next_total] at migrated
  split at migrated
  · rw [migrate_exact, ite_eq_right (by omega)]
  · contradiction

/-- Different version 1 states stay different. -/
theorem migration_injective (left right after : Slots) (first : migrate left = some after)
    (second : migrate right = some after) : left = right := by
  obtain ⟨a, b⟩ := left
  obtain ⟨c, d⟩ := right
  rw [migrate_exact] at first second
  split at first <;> split at second <;> try contradiction
  have equal := congrArg Prod.fst (Option.some.inj (first.trans second.symm))
  simp only at equal
  exact Prod.ext (by omega) (by omega)

#print axioms migration_preserves_total
#print axioms migration_requires_prior
#print axioms versions_disjoint
#print axioms migration_runs_once
#print axioms migration_injective

end ByteTotalMigration
