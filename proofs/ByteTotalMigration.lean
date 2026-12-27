import Noctium.Backend.Migration
import Noctium.Frontend
import Noctium.Verification.Migration

/-!
The migration of `tests/layout-migration` keeps the contract's total.

Each statement runs the three compiled sources in Noctium's source evaluator on two raw slots. A
raw slot is what the ledger stores: a number and its alignment. A version reads it only through a
type of the same alignment. The circuits, the host and the ledger are outside these theorems.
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

/-- One stored number. Its width is the byte width of the alignment, or none for a Field. -/
structure Slot where
  width : Option Nat
  number : Nat
  deriving DecidableEq

/-- The value of the widest type with this alignment. The ledger stores no atom without bytes. -/
def Slot.held? : Slot → Option Value
  | ⟨none, number⟩ => some (.native number)
  | ⟨some 0, _⟩ => none
  | ⟨some width, number⟩ => some (.uint (256 ^ width - 1) number)

/-- The two raw slots at the contract's address. -/
abbrev Slots := Slot × Slot

/-- What the ledger stores for a UInt. -/
def Slot.stored? : Value → Option Slot
  | .uint maximum number => some ⟨(Ty.uint maximum).storedWidth, number⟩
  | _ => none

def declared (contract : Contract) : List Migration.PriorCell :=
  contract.state.filterMap fun state => match state.kind with
    | .«cell» ty => some {name := state.name, ty}
    | _ => none

/-- Read the slots in declaration order through one version's cell types. -/
def view (contract : Contract) (slots : Slots) : Option LedgerState := do
  let held := [← slots.1.held?, ← slots.2.held?]
  let cells ← (Migration.readSlots context (declared contract) held).toOption
  return {cells}

/-- The total that a version's own `total` entrypoint returns. -/
def total (contract : Contract) (slots : Slots) : Option Nat := do
  let operation ← contract.entrypoints.find? (·.name == "total")
  let state ← view contract slots
  match (operation.run context [] state).toOption with
  | some ([("value", .uint 65535 value)], _) => some value
  | _ => none

def storedPair : List Value → Option Slots
  | [first, second] => do return (← Slot.stored? first, ← Slot.stored? second)
  | _ => none

/-- The slots after a successful migration call. -/
def migrate (slots : Slots) : Option Slots := do
  let held := [← slots.1.held?, ← slots.2.held?]
  let after ← (Step.ByteTotal.run context held).toOption
  storedPair after

theorem small (value : Nat) (bound : value ≤ 65535) : value < Field.modulus :=
  Nat.lt_of_le_of_lt bound (by decide)

def priorTotal : Entrypoint := Prior.ByteTotal.entrypoints[1]
def nextTotal : Entrypoint := Next.ByteTotal.entrypoints[1]

theorem run_without_inputs (operation : Entrypoint) (state : LedgerState)
    (disclosed : (Disclosure.entrypoint operation).isOk = Bool.true)
    (circuit : operation.circuit.run context [] = .ok []) :
    operation.run context [] state = (do
      let (env, next) ← runEffectsWithGuardsAndEnv context operation.effects
        operation.effectGuards []
        state.resetCallEffects
      let returned ← operation.evalReturns context env
      pure (returned, next)) := by
  unfold Entrypoint.run
  cases result : Disclosure.entrypoint operation with
  | error => simp [result, Except.isOk, Except.toBool] at disclosed
  | ok =>
    simp only [circuit]
    rfl

theorem effect_step (effect : Effect) (rest : List Effect) (env : EvalEnv) (state : LedgerState) :
    runEffectsWithEnv context (effect :: rest) env state =
      (runEffectWithEnv context effect env state >>= fun frame =>
        runEffectsWithEnv context rest frame.1 frame.2) := by
  unfold runEffectsWithEnv
  rw [List.foldlM_cons]

theorem read_step (name destination : String) (maximum value : Nat) (env : EvalEnv)
    (state : LedgerState)
    (stored : state.cells.lookup name = some (.uint maximum value))
    (bound : value ≤ maximum) (narrow : maximum ≤ 65535) :
    runEffectWithEnv context (.readCell name destination (.uint maximum)) env state =
      .ok ((destination, .uint maximum value) :: env, state) := by
  have a : value < context.modulus := small _ (by omega)
  have b : maximum ≤ ScalarPolicy.maxUint := Nat.le_trans narrow (by decide)
  simp [runEffectWithEnv, stored, Value.as, canonical_eq, Value.pack, bound, b, a]
  try rfl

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

theorem widen_eval (source target value : Nat) (expression : Expr (.uint source)) (env : EvalEnv)
    (evaluated : expression.eval context env = .ok value) (bound : value ≤ target)
    (narrow : target ≤ 65535) :
    (Expr.cast (.uint target) expression).eval context env = .ok value := by
  have a : value < Field.modulus := small _ (by omega)
  have b : target ≤ ScalarPolicy.maxUint := Nat.le_trans narrow (by decide)
  simp only [Expr.eval, evaluated]
  change (if (decide (target ≤ ScalarPolicy.maxUint) && decide (value ≤ target) &&
      decide (value < Field.modulus)) = Bool.true then Except.ok value else _) = _
  simp [a, b, bound]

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

/-- The value of two stored bytes, lower byte first. -/
theorem bytes_eval (low high : String) (first second : Nat) (env : EvalEnv)
    (l : env.lookup low = some (.uint 255 first)) (h : env.lookup high = some (.uint 255 second))
    (h1 : first ≤ 255) (h2 : second ≤ 255) :
    (Expr.cast (.uint 65535) (.uadd (.ref low : Expr (.uint 255))
      (.umul (.ref high : Expr (.uint 255)) (.uint 256 256)))).eval context env =
        .ok (first + second * 256) := by
  have product := product_eval 255 256 second 256 _ _ env
    (ref_eval high 255 second env h h2 (by decide)) (constant_eval 256 env (by decide))
    (by omega) (by decide)
  exact widen_eval _ 65535 _ _ env
    (sum_eval 255 (255 * 256) first (second * 256) _ _ env
      (ref_eval low 255 first env l h1 (by decide)) product (by omega) (by decide))
    (by omega) (by decide)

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

/-- The number that a slot gives to a UInt read. -/
def Slot.read (maximum : Nat) (slot : Slot) : Option Nat :=
  if slot.width = (Ty.uint maximum).storedWidth ∧ slot.number ≤ maximum then some slot.number
  else none

theorem widest_width (width : Nat) :
    unsignedByteWidth (256 ^ (width + 1) - 1) = width + 1 := by
  have power : 256 ^ (width + 1) = 2 ^ (8 * width + 8) := by
    rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]
    congr 1
  have positive : 0 < 2 ^ (8 * width + 7) := Nat.two_pow_pos _
  have double : 2 ^ (8 * width + 8) = 2 * 2 ^ (8 * width + 7) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have log : Nat.log2 (2 ^ (8 * width + 8) - 1) = 8 * width + 7 :=
    (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, by omega⟩
  rw [unsignedByteWidth, power, log]
  omega

/-- The runtime read of one slot agrees with `Slot.read`. -/
theorem slot_read (name : String) (maximum : Nat) (narrow : maximum ≤ 65535) (slot : Slot)
    (held : Value) (stored : slot.held? = some held) :
    (do
      let value ← held.readStored (.uint maximum)
      (Expr.ref name : Expr (.uint maximum)).eval context [(name, value)]).toOption =
      slot.read maximum := by
  have canonical (number : Nat) :
      ((Expr.ref name : Expr (.uint maximum)).eval context [(name, .uint maximum number)]).toOption
        = if number ≤ maximum then some number else none := by
    by_cases bound : number ≤ maximum
    · rw [ref_eval name maximum number _ (by simp) bound narrow, ite_eq_left bound]
      rfl
    · simp [Expr.eval, Value.as, canonical_eq, bound]
      rfl
  obtain ⟨width, number⟩ := slot
  match width with
  | none =>
    cases Option.some.inj stored
    simp [Value.readStored, Value.ty?, Ty.storedAtoms, Slot.read, Ty.storedWidth]
    rfl
  | some (width + 1) =>
    cases Option.some.inj stored
    have aligned := widest_width width
    generalize 256 ^ (width + 1) - 1 = widest at aligned
    by_cases same : widest = maximum
    · subst same
      have direct : (Value.uint widest number).readStored (.uint widest) =
          .ok (.uint widest number) := by simp [Value.readStored, Value.ty?]; rfl
      rw [direct, ok_bind, canonical]
      simp [Slot.read, Ty.storedWidth, aligned]
    · by_cases widths : unsignedByteWidth widest = unsignedByteWidth maximum
      · have fits : some (width + 1) = (Ty.uint maximum).storedWidth := by
          rw [← aligned, widths]
          rfl
        by_cases bound : number ≤ maximum
        · have direct : (Value.uint widest number).readStored (.uint maximum) =
              .ok (.uint maximum number) := by
            simp [Value.readStored, Value.ty?, same, Ty.storedAtoms, widths,
              Value.storedNumber?, Value.ofStoredNumber?, bound]
            rfl
          rw [direct, ok_bind, canonical]
          simp [Slot.read, fits]
        · simp [Value.readStored, Value.ty?, same, Ty.storedAtoms, widths,
            Value.storedNumber?, Value.ofStoredNumber?, bound, Slot.read]
          rfl
      · have different : some (width + 1) ≠ (Ty.uint maximum).storedWidth := by
          rw [← aligned]
          exact fun equal => widths (Option.some.inj equal)
        simp [Value.readStored, Value.ty?, same, Ty.storedAtoms, widths, Slot.read, different]
        rfl

theorem unheld_read (maximum : Nat) (slot : Slot) (missing : slot.held? = none) :
    slot.read maximum = none := by
  obtain ⟨width, number⟩ := slot
  match width with
  | none => contradiction
  | some 0 => simp [Slot.read, Ty.storedWidth, unsignedByteWidth]
  | some (_ + 1) => contradiction

theorem toOption_bind {α β : Type} (first : Except String α) (next : α → Except String β) :
    (first >>= next).toOption = first.toOption.bind fun value => (next value).toOption := by
  cases first <;> rfl

/-- Reading two slots as cells gives both numbers or fails. -/
theorem slots_read (first second : String) (maximum : Nat) (narrow : maximum ≤ 65535)
    (slots : Slots) {α : Type} (next : EvalEnv → Option α) :
    (do
      let held := [← slots.1.held?, ← slots.2.held?]
      let cells ← (Migration.readSlots context
        [{name := first, ty := .uint maximum}, {name := second, ty := .uint maximum}]
        held).toOption
      next cells) = (do
      let left ← slots.1.read maximum
      let right ← slots.2.read maximum
      next [(first, .uint maximum left), (second, .uint maximum right)]) := by
  obtain ⟨left, right⟩ := slots
  cases l : left.held? with
  | none => simp [unheld_read maximum left l]
  | some leftHeld =>
    cases r : right.held? with
    | none => simp [unheld_read maximum right r]
    | some rightHeld =>
      have a := slot_read first maximum narrow left leftHeld l
      have b := slot_read second maximum narrow right rightHeld r
      simp only [toOption_bind] at a b
      simp only [Option.bind_eq_bind, Option.bind_some, Migration.readSlots, toOption_bind]
      rw [← a, ← b]
      simp only [Option.bind_assoc]
      rfl

theorem prior_total_run (first second : Nat) (h1 : first ≤ 255) (h2 : second ≤ 255) :
    priorTotal.run context []
      {cells := [("low", .uint 255 first), ("high", .uint 255 second)]} =
      .ok ([("value", .uint 65535 (first + second * 256))],
        {cells := [("low", .uint 255 first), ("high", .uint 255 second)]}) := by
  rw [run_without_inputs priorTotal _ (by decide +kernel) rfl, prior_guards]
  change (runEffectsWithEnv context [_, _] _ _ >>= _) = _
  rw [effect_step, read_step _ _ _ first _ _ rfl h1 (by decide), ok_bind,
    effect_step, read_step _ _ _ second _ _ rfl h2 (by decide), ok_bind, no_effects, ok_bind]
  change (Entrypoint.evalReturns context priorTotal _ >>= _) = _
  rw [returned_number priorTotal "value" 65535 _ _ _ _ rfl
    (bytes_eval "lowByte" "highByte" first second _ rfl rfl h1 h2) (by omega) (by decide)]
  rfl

theorem next_total_run (first second : Nat) (h1 : first ≤ 65535) (h2 : second ≤ 65535) :
    nextTotal.run context []
      {cells := [("sum", .uint 65535 first), ("layout", .uint 65535 second)]} =
      if second = 512 then .ok ([("value", .uint 65535 first)],
        {cells := [("sum", .uint 65535 first), ("layout", .uint 65535 second)]})
      else .error "state transition guard failed" := by
  let env : EvalEnv := [("version", .uint 65535 second)]
  have equal := eq_eval 65535 _ _ _ _ env (ref_eval "version" 65535 second env rfl h2 (by decide))
    (widen_eval _ 65535 _ _ env (constant_eval 512 env (by decide)) (by decide) (by decide))
  rw [run_without_inputs nextTotal _ (by decide +kernel) rfl, next_guards]
  change (runEffectsWithEnv context [_, _, _] _ _ >>= _) = _
  rw [effect_step, read_step _ _ _ second _ _ rfl h2 (by decide), ok_bind,
    effect_step, require_step _ _ _ _ equal]
  by_cases same : second = 512
  · subst same
    have value := ref_eval "current" 65535 first
      [("current", .uint 65535 first), ("version", .uint 65535 512)] rfl h1 (by decide)
    simp only [BEq.rfl, ite_true, ok_bind]
    rw [effect_step, read_step _ _ _ first _ _ rfl h1 (by decide), ok_bind,
      no_effects, ok_bind]
    change (Entrypoint.evalReturns context nextTotal _ >>= _) = _
    rw [returned_number nextTotal "value" 65535 _ _ _ _ rfl value h1 (by decide)]
    rfl
  · simp [same, error_bind]

theorem read_bound {maximum number : Nat} {slot : Slot} (found : slot.read maximum = some number) :
    slot = ⟨(Ty.uint maximum).storedWidth, number⟩ ∧ number ≤ maximum := by
  obtain ⟨width, held⟩ := slot
  unfold Slot.read at found
  split at found
  · rename_i fits
    cases Option.some.inj found
    exact ⟨congrArg (Slot.mk · held) fits.1, fits.2⟩
  · contradiction

/-- Version 1's `total` on any two raw slots. -/
theorem prior_total (slots : Slots) : total Prior.ByteTotal slots = (do
    let low ← slots.1.read 255
    let high ← slots.2.read 255
    some (low + high * 256)) := by
  change (view Prior.ByteTotal slots >>= fun state =>
    match (priorTotal.run context [] state).toOption with
    | some ([("value", .uint 65535 value)], _) => some value
    | _ => none) = _
  simp only [view, Option.bind_eq_bind, Option.bind_assoc]
  refine (slots_read "low" "high" 255 (by decide) slots _).trans ?_
  cases l : slots.1.read 255 with
  | none => rfl
  | some low =>
    cases h : slots.2.read 255 with
    | none => rfl
    | some high =>
      change (match (priorTotal.run context [] _).toOption with
        | some ([("value", .uint 65535 value)], _) => some value
        | _ => none) = _
      rw [prior_total_run low high (read_bound l).2 (read_bound h).2]
      rfl

/-- Version 2's `total` on any two raw slots. -/
theorem next_total (slots : Slots) : total Next.ByteTotal slots = (do
    let sum ← slots.1.read 65535
    let layout ← slots.2.read 65535
    if layout = 512 then some sum else none) := by
  change (view Next.ByteTotal slots >>= fun state =>
    match (nextTotal.run context [] state).toOption with
    | some ([("value", .uint 65535 value)], _) => some value
    | _ => none) = _
  simp only [view, Option.bind_eq_bind, Option.bind_assoc]
  refine (slots_read "sum" "layout" 65535 (by decide) slots _).trans ?_
  cases l : slots.1.read 65535 with
  | none => rfl
  | some sum =>
    cases h : slots.2.read 65535 with
    | none => rfl
    | some layout =>
      change (match (nextTotal.run context [] _).toOption with
        | some ([("value", .uint 65535 value)], _) => some value
        | _ => none) = _
      rw [next_total_run sum layout (read_bound l).2 (read_bound h).2]
      by_cases same : layout = 512 <;> simp [same, Except.toOption]

/-- The slots that version 2 stores for a total. -/
def migrated (total : Nat) : Slots := (⟨some 2, total⟩, ⟨some 2, 512⟩)

/-- The migration on any two raw slots. It succeeds exactly where version 1 reads both. -/
theorem migrate_exact (slots : Slots) : migrate slots = (do
    let low ← slots.1.read 255
    let high ← slots.2.read 255
    some (migrated (low + high * 256))) := by
  simp only [migrate, Migration.run, toOption_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine (slots_read "low" "high" 255 (by decide) slots _).trans ?_
  cases l : slots.1.read 255 with
  | none => rfl
  | some low =>
    cases h : slots.2.read 255 with
    | none => rfl
    | some high =>
      let env : EvalEnv := [("low", .uint 255 low), ("high", .uint 255 high)]
      have sum := bytes_eval "low" "high" low high env rfl rfl (read_bound l).2 (read_bound h).2
      have layout := widen_eval _ 65535 _ _ env (constant_eval 512 env (by decide)) (by decide)
        (by decide)
      change (List.mapM (fun slot : Migration.NextCell => do
        pure (Value.pack slot.ty (← slot.value.eval context env)))
          Step.ByteTotal.next).toOption.bind storedPair = _
      simp only [Step.ByteTotal, List.mapM_cons, List.mapM_nil]
      rw [sum, layout]
      rfl

/-- Every version 1 state migrates, and version 2 then returns version 1's total. -/
theorem migration_preserves_total (before : Slots) (value : Nat)
    (decoded : total Prior.ByteTotal before = some value) :
    ∃ after, migrate before = some after ∧ total Next.ByteTotal after = some value := by
  rw [prior_total] at decoded
  rw [migrate_exact]
  cases l : before.1.read 255 with
  | none => simp [l] at decoded
  | some low =>
    cases h : before.2.read 255 with
    | none => simp [l, h] at decoded
    | some high =>
      simp only [l, h, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at decoded ⊢
      have a := (read_bound l).2
      have b := (read_bound h).2
      refine ⟨_, rfl, ?_⟩
      rw [next_total, decoded]
      have width : (Ty.uint 65535).storedWidth = some 2 := by decide
      have fits : value ≤ 65535 := by omega
      simp [migrated, Slot.read, width, fits]

/-- A successful migration started from a version 1 state, whatever the slots held. -/
theorem migration_requires_prior (before after : Slots) (done : migrate before = some after) :
    ∃ value, total Prior.ByteTotal before = some value ∧
      total Next.ByteTotal after = some value := by
  rw [migrate_exact] at done
  cases l : before.1.read 255 with
  | none => simp [l] at done
  | some low =>
    cases h : before.2.read 255 with
    | none => simp [l, h] at done
    | some high =>
      have decoded : total Prior.ByteTotal before = some (low + high * 256) := by
        rw [prior_total, l, h]
        rfl
      obtain ⟨result, ran, kept⟩ := migration_preserves_total before _ decoded
      rw [migrate_exact, done] at ran
      cases ran
      exact ⟨_, decoded, kept⟩

/-- A slot that version 1 reads has one byte, and a slot that version 2 reads has two. -/
theorem read_excludes (slot : Slot) (number : Nat) (found : slot.read 255 = some number) :
    slot.read 65535 = none := by
  rw [(read_bound found).1]
  have widths : (Ty.uint 255).storedWidth ≠ (Ty.uint 65535).storedWidth := by decide
  simp [Slot.read, widths]

/-- No raw slots are readable by both versions, so neither version can misread the other. -/
theorem versions_disjoint (raw : Slots) :
    total Prior.ByteTotal raw = none ∨ total Next.ByteTotal raw = none := by
  cases first : raw.1.read 255 with
  | none => exact .inl (by rw [prior_total, first]; rfl)
  | some number => exact .inr (by rw [next_total, read_excludes _ number first]; rfl)

/-- The migration cannot run on any state that version 2 can read. -/
theorem migration_runs_once (raw : Slots) (value : Nat)
    (current : total Next.ByteTotal raw = some value) : migrate raw = none := by
  cases ran : migrate raw with
  | none => rfl
  | some after =>
    obtain ⟨_, prior, _⟩ := migration_requires_prior raw after ran
    rcases versions_disjoint raw with unread | unread <;> simp_all

/-- Different version 1 states stay different. -/
theorem migration_injective (left right after : Slots) (first : migrate left = some after)
    (second : migrate right = some after) : left = right := by
  rw [migrate_exact] at first second
  cases a : left.1.read 255 with
  | none => simp [a] at first
  | some lowLeft =>
  cases b : left.2.read 255 with
  | none => simp [a, b] at first
  | some highLeft =>
  cases c : right.1.read 255 with
  | none => simp [c] at second
  | some lowRight =>
  cases d : right.2.read 255 with
  | none => simp [c, d] at second
  | some highRight =>
    simp only [a, b, c, d, Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
      at first second
    have equal : lowLeft + highLeft * 256 = lowRight + highRight * 256 :=
      congrArg (fun slots : Slots => slots.1.number) (first.trans second.symm)
    have h1 := read_bound a
    have h2 := read_bound b
    have h3 := read_bound c
    have h4 := read_bound d
    have low : lowLeft = lowRight := by omega
    have high : highLeft = highRight := by omega
    exact Prod.ext (by rw [h1.1, h3.1, low]) (by rw [h2.1, h4.1, high])

private def sumValue : Expr (.uint 65535) :=
  .cast (.uint 65535) (.uadd (.ref "low" : Expr (.uint 255))
    (.umul (.ref "high" : Expr (.uint 255)) (.uint 256 256)))

private def layoutValue : Expr (.uint 65535) :=
  .cast (.uint 65535) (.uint 512 512)

theorem entrypoint_effects :
    Step.ByteTotal.entrypoint.effects =
      [.readCell "low" "low" (.uint 255), .readCell "high" "high" (.uint 255),
       .writeCell "sum" (.uint 65535) sumValue, .writeCell "layout" (.uint 65535) layoutValue] := by
  with_unfolding_all rfl

set_option maxRecDepth 8192 in
theorem impact_operations :
    Step.ByteTotal.lowerPlan.toOption.map Backend.Impact.Plan.operations = some [
      .dup, .index 0, .popeq (.sized 1 (.cast .native (.ref "low" : Expr (.uint 255)))),
      .dup, .index 1, .popeq (.sized 1 (.cast .native (.ref "high" : Expr (.uint 255)))),
      .push (.sized 1 (.native 0)), .push (.sized 2 (.cast .native sumValue)) Bool.true, .insert 1,
      .push (.sized 1 (.native 1)), .push (.sized 2 (.cast .native layoutValue)) Bool.true, .insert 1] := by
  with_unfolding_all rfl

#print axioms entrypoint_effects
#print axioms impact_operations
#print axioms migration_preserves_total
#print axioms migration_requires_prior
#print axioms versions_disjoint
#print axioms migration_runs_once
#print axioms migration_injective

end ByteTotalMigration
