import proofs.CellExact

namespace CellTrace

open Noctium (Effect Entrypoint EvalContext EvalEnv Expr LedgerState StateDecl)
open Noctium.Verification
open Noctium.Verification.NativeRelation (Hash)
open Noctium.EffectCall
open EitherKeyRules (Run View)
open OpenZeppelinPort.ConfidentialTokenNative (Coordinates)

def constantBool : Expr .bool → Option Bool
  | .bool b => some b
  | .disclose _ (.bool b) => some b
  | _ => none

def constantStep : Effect → Bool
  | .writeCell _ .bool value => (constantBool value).isSome
  | _ => false

def chosen (b : Bool) : Expr .bool := .select (.bool true) (.bool b) (.bool b)

def restate : Effect → Effect
  | .writeCell name .bool value => match constantBool value with
    | some b => .writeCell name .bool (chosen b)
    | none => .writeCell name .bool value
  | effect => effect

def restated (call : Entrypoint) : Entrypoint := {call with effects := call.effects.map restate}

theorem chosen_value {ctx : EvalContext} {env : EvalEnv} (b : Bool) :
    (chosen b).eval ctx env = .ok b := by
  unfold chosen
  simp only [Expr.eval]
  rfl

theorem constant_value {ctx : EvalContext} {env : EvalEnv} {value : Expr .bool} {b : Bool}
    (found : constantBool value = some b) : value.eval ctx env = (chosen b).eval ctx env := by
  rw [chosen_value]
  unfold constantBool at found
  split at found <;> cases found <;> simp only [Expr.eval]

theorem restate_advance {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {effect : Effect} :
    advance ctx env state (restate effect, none) = advance ctx env state (effect, none) := by
  rw [advance_none, advance_none]
  change Noctium.runEffectWithEnv ctx _ env state = Noctium.runEffectWithEnv ctx _ env state
  unfold restate
  split
  · split
    · rename_i found
      simp only [Noctium.runEffectWithEnv, constant_value found]
    · rfl
  · rfl

theorem restate_reads (effect : Effect) : reads (restate effect) = reads effect := by
  unfold restate
  split
  · split <;> rfl
  · rfl

theorem restate_noted (count : Nat) (effect : Effect) (active : Bool) (after : EvalEnv) :
    noted count (restate effect) active after = noted count effect active after := by
  unfold restate
  split
  · split <;> rfl
  · rfl

theorem restate_observe {ctx : EvalContext} {items : List Conditional} {count : Nat}
    {env : EvalEnv} {state : LedgerState}
    (unguarded : items.all (·.2.isNone) = true) :
    observeFrom ctx count (items.map fun item => (restate item.1, item.2)) env state =
      observeFrom ctx count items env state := by
  induction items generalizing count env state with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨effect, guard⟩ := item
    simp only [List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at unguarded
    obtain ⟨rfl, unguarded⟩ := unguarded
    simp only [List.map_cons, observeFrom, restate_advance, restate_reads, restate_noted,
      ih unguarded]

theorem restated_run {ctx : EvalContext} {call : Entrypoint} {env results : EvalEnv}
    {state next : LedgerState} (plain : observable call = true)
    (other : observable (restated call) = true)
    (unguarded : (conditional call).all (·.2.isNone) = true) :
    (restated call).run ctx env state = .ok (results, next) ↔
      call.run ctx env state = .ok (results, next) := by
  have items : conditional (restated call) =
      (conditional call).map fun item => (restate item.1, item.2) := by
    simp only [conditional, conditions, restated, List.length_map, List.zip_map_left]
    rfl
  rw [run_iff other, run_iff plain, items]
  simp only [observe, restate_observe unguarded]
  rfl

theorem exact_restated {decls : List StateDecl} {call : Entrypoint} {bytes : ArtifactBytes.Bytes}
    {ctx : EvalContext} {hash : Hash} {state : LedgerState} {xs : List Node}
    {view : List Node → View} {run : Run}
    (checked : check decls (restated call) bytes = true) (seen : observable call = true)
    (other : observable (restated call) = true)
    (unguarded : (conditional call).all (·.2.isNone) = true) (plain : call.circuit.outputs = [])
    (modulus : ctx.modulus = Noctium.Field.modulus) (law : Coordinates ctx)
    (empty : state.events = []) (encoded : encodeState decls state = some xs)
    (layout : Layout bytes xs view) :
    Runs bytes ctx hash xs run ↔
      ∃ env results next ys, call.run ctx env state = .ok (results, next) ∧
        encodeState decls next = some ys ∧
        run = ⟨argumentTape .private call.circuit.inputs env, holds ys,
          results.flatMap (fun r => valueFields r.2), view ys⟩ := by
  rw [exact_call checked plain modulus law empty encoded layout]
  simp only [restated_run seen other unguarded]
  rfl

def constant (call : Entrypoint) : Bool := call.effects.any constantStep

end CellTrace
