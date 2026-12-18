import tests.modules.ConcreteLedger
import tests.modules.Native

open Noctium Noctium.Verification
namespace ModuleLedgerFixture

-- Repr covers the whole declaration but elides implicit expression indices.
-- Compare the hidden let binder and equality operand types independently.
private def implicitTypes (c : Contract) : List (List Ty × List Ty) :=
  c.entrypoints.map fun e =>
    (e.circuit.outputs.filterMap fun o =>
      match o.value with
      | .letE (source := ty) .. => some ty
      | _ => none,
     e.effects.filterMap fun effect =>
      match effect with
      | .require (.eq (ty := ty) ..) => some ty
      | _ => none)

#guard reprStr ModuleLedger == reprStr concrete
#guard implicitTypes ModuleLedger == implicitTypes concrete
#guard implicitTypes concrete == [([.native], [.native]), ([.native], []),
  ([.uint 255], []), ([.native], [])]

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def context : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

-- updateAssoc moves the written cell to the head. Accept both reachable orders.
def ledger (reverse : _root_.Bool) (a b : Nat) : LedgerState :=
  let pair := [(shared, Value.native a), (other, Value.uint 255 b)]
  {cells := if reverse then pair.reverse else pair}

inductive Op where
  | inspect | again | bounded | first
  deriving DecidableEq

def index : Op → Fin concrete.entrypoints.length
  | .inspect => ⟨0, by decide⟩
  | .again => ⟨1, by decide⟩
  | .bounded => ⟨2, by decide⟩
  | .first => ⟨3, by decide⟩

def scalar (op : Op) (x : Nat) : Value :=
  if op = .bounded then .uint 255 x else .native x

def successor (op : Op) (r : _root_.Bool) (a b x : Nat) : LedgerState :=
  match op with
  | .inspect => ledger r a b
  | .again | .first => ledger .false x b
  | .bounded => ledger .true a x

def wellFormed (s : LedgerState) : Prop :=
  ∃ r a b, a < Field.modulus ∧ b ≤ 255 ∧ s = ledger r a b

def allowed (op : Op) (x : Nat) : Prop := x < Field.modulus ∧ (op = .bounded → x ≤ 255)

def policy (op : Op) : AuditPolicy := {
  subject := {
    contract := concrete
    entrypoint := index op
    specification := {
      initial := fun s => s = ledger .false 0 0
      invariant := wellFormed
      precondition := fun ctx inputs _ => ctx = context ∧
        ∃ x, allowed op x ∧ inputs = [("value", scalar op x)]
      enabled := fun _ inputs before => op = .inspect → before.cells.lookup shared = inputs.lookup "value"
      postcondition := fun _ inputs before outputs after =>
        ∃ r a b x, before = ledger r a b ∧ inputs = [("value", scalar op x)] ∧
          (op = .inspect → a = x) ∧ outputs = [("result", scalar op x)] ∧
          after = successor op r a b x } }
  privacy := {scope := .successfulOnly}
  functionalGuarantee := match op with
    | .inspect => "Require equality with the Native cell, return its value and preserve both cells."
    | .again | .first => "Return the public Native input and replace only the shared Native cell."
    | .bounded => "Return the public UInt input and replace only the distinct UInt cell."
  privacyGuarantee := "Successful outcomes agree on equal context, state and public value. No releases."
}

def Semantics (op : Op) : Prop :=
  ∀ r a b x, a < Field.modulus → allowed op x →
    (policy op).subject.entry.run context [("value", scalar op x)] (ledger r a b) =
      if op = .inspect ∧ a ≠ x then .error "state transition guard failed"
      else .ok ([("result", scalar op x)], successor op r a b x)

theorem functional_for (op : Op) (runs : Semantics op) : FunctionalObligation (policy op) := by
  constructor
  · intro s initial
    exact ⟨.false, 0, 0, by decide, by decide, initial⟩
  · rintro ctx inputs before outputs after ⟨r, a, b, ha, hb, rfl⟩ ⟨rfl, x, hx, rfl⟩ ok
    rw [runs r a b x ha hx] at ok
    split at ok
    · contradiction
    next condition =>
      cases ok
      have same : op = .inspect → a = x := by
        intro h
        exact Classical.byContradiction (fun ne => condition ⟨h, ne⟩)
      refine ⟨⟨r, a, b, x, rfl, rfl, same, rfl, rfl⟩, ?_⟩
      change wellFormed (successor op r a b x)
      cases op with
      | inspect => exact ⟨r, a, b, ha, hb, rfl⟩
      | bounded => exact ⟨.true, a, x, ha, hx.2 rfl, rfl⟩
      | again | first => exact ⟨.false, x, b, hx.1, hb, rfl⟩
  · rintro ctx inputs before ⟨r, a, b, ha, _, rfl⟩ ⟨rfl, x, hx, rfl⟩ enabled
    rw [runs r a b x ha hx]
    split
    next guard =>
      obtain ⟨rfl, ne⟩ := guard
      have pair := enabled rfl
      exfalso
      apply ne
      change (ledger r a b).cells.lookup shared = some (Value.native x) at pair
      cases r <;> change some (Value.native a) = some (Value.native x) at pair <;> simpa using pair
    · exact ⟨_, _, rfl⟩
  · refine ⟨context, [("value", scalar op 0)], ledger .false 0 0, rfl,
      ⟨rfl, 0, ⟨by decide, fun _ => by decide⟩, rfl⟩, ?_⟩
    intro eq
    subst op
    rfl

theorem privacy_for (op : Op) : PrivacyObligation (policy op) := by
  rintro left right ⟨_, _, x, _, hx⟩ ⟨_, _, y, _, hy⟩ ⟨ctx, state, publicEq⟩ _ _
  rw [hx, hy] at publicEq
  have inputEq : scalar op x = scalar op y := by
    cases op <;>
      change [("value", some (scalar _ x))] = [("value", some (scalar _ y))] at publicEq <;>
      simpa using publicEq
  unfold Subject.execute
  rw [ctx, state, hx, hy, inputEq]

theorem circuit_ok (name : String) (x : Nat) (hx : x < Field.modulus) :
    (identityCircuit name .native).run context [("value", .native x)] =
      .ok [("result", .native x)] := by
  have valid : (identityCircuit name .native).validate (evaluationCapabilities context) = .ok () := by with_unfolding_all rfl
  unfold Circuit.run
  rw [valid]
  have unique : uniqueNames ["value"] = _root_.Bool.true := by decide
  simp [identityCircuit, context, unique, Expr.eval, List.lookup, Value.as, Value.pack,
    canonical_eq, hx, Except.bind, Bind.bind, Pure.pure, Except.pure]
  <;> rfl

theorem run_update (name : String) (r : _root_.Bool) (a b x : Nat) (hx : x < Field.modulus) :
    (update name).run context [("value", .native x)] (ledger r a b) =
      .ok ([("result", .native x)], ledger .false x b) := by
  unfold Entrypoint.run
  have circuit : (update name).circuit.run context [("value", .native x)] = .ok [("result", .native x)] :=
    circuit_ok _ x hx
  rw [circuit]
  have disclosure : Disclosure.entrypoint (update name) = .ok () := by with_unfolding_all rfl
  rw [disclosure]
  let env : EvalEnv := [("result", .native x), ("value", .native x)]
  have ev : (Expr.ref (ty := .native) "result").eval context env = .ok x := by
    simp [Expr.eval, env, List.lookup, Value.as, canonical_eq, context, hx]
    <;> rfl
  have effect : runEffectWithEnv context (.writeCell shared .native (.ref "result")) env (ledger r a b) =
      .ok (env, ledger .false x b) := by
    cases r <;> simp only [runEffectWithEnv, ev] <;> with_unfolding_all rfl
  have steps : runEffectsWithGuardsAndEnv context (update name).effects [] env (ledger r a b) =
      .ok (env, ledger .false x b) := by
    change runEffectsWithEnv context [.writeCell shared .native (.ref "result")] env (ledger r a b) = _
    change (runEffectWithEnv context (.writeCell shared .native (.ref "result")) env (ledger r a b) >>= pure) = _
    rw [effect]
    rfl
  change (do
    let (finalEnv, next) ← runEffectsWithGuardsAndEnv context (update name).effects [] env (ledger r a b)
    let returned ← Entrypoint.evalReturns context (update name) finalEnv
    pure ([("result", Value.native x)] ++ returned, next)) = _
  rw [steps]
  rfl

theorem different_circuit (x : Nat) (hx : x < Field.modulus) (hu : x ≤ 255) :
    different.circuit.run context [("value", .uint 255 x)] =
      .ok [("result", .uint 255 x)] := by
  have valid : different.circuit.validate (evaluationCapabilities context) = .ok () := by with_unfolding_all rfl
  unfold Circuit.run
  rw [valid]
  have unique : uniqueNames ["value"] = _root_.Bool.true := by decide
  simp [different, identityCircuit, context, unique, Expr.eval, List.lookup, Value.as, Value.pack,
    canonical_eq, hu, hx, show 255 ≤ ScalarPolicy.maxUint by decide, Except.bind, Bind.bind, Pure.pure, Except.pure]
  <;> rfl

theorem run_different (r : _root_.Bool) (a b x : Nat) (hx : x < Field.modulus) (hu : x ≤ 255) :
    different.run context [("value", .uint 255 x)] (ledger r a b) =
      .ok ([("result", .uint 255 x)], ledger .true a x) := by
  unfold Entrypoint.run
  rw [different_circuit x hx hu]
  have disclosure : Disclosure.entrypoint different = .ok () := by with_unfolding_all rfl
  rw [disclosure]
  let env : EvalEnv := [("result", .uint 255 x), ("value", .uint 255 x)]
  have ev : (Expr.ref (ty := .uint 255) "result").eval context env = .ok x := by
    simp [Expr.eval, env, List.lookup, Value.as, canonical_eq, context, hu, hx, show 255 ≤ ScalarPolicy.maxUint by decide]
    <;> rfl
  have effect : runEffectWithEnv context (.writeCell other (.uint 255) (.ref "result")) env (ledger r a b) =
      .ok (env, ledger .true a x) := by
    cases r <;> simp only [runEffectWithEnv, ev] <;> with_unfolding_all rfl
  have steps : runEffectsWithGuardsAndEnv context different.effects [] env (ledger r a b) =
      .ok (env, ledger .true a x) := by
    change runEffectsWithEnv context [.writeCell other (.uint 255) (.ref "result")] env (ledger r a b) = _
    change (runEffectWithEnv context (.writeCell other (.uint 255) (.ref "result")) env (ledger r a b) >>= pure) = _
    rw [effect]
    rfl
  change (do
    let (finalEnv, next) ← runEffectsWithGuardsAndEnv context different.effects [] env (ledger r a b)
    let returned ← Entrypoint.evalReturns context different finalEnv
    pure ([("result", Value.uint 255 x)] ++ returned, next)) = _
  rw [steps]
  rfl

def againPolicy := policy .again

theorem againFunctional : FunctionalObligation againPolicy := by
  apply functional_for .again
  intro r a b x _ hx
  rw [ite_eq_right (by simp)]
  exact run_update "againUpdate" r a b x hx.1

theorem againPrivacy : PrivacyObligation againPolicy := privacy_for .again

#noctium_register_functional againFunctional for againPolicy
#noctium_register_privacy againPrivacy for againPolicy

def boundedPolicy := policy .bounded

theorem boundedFunctional : FunctionalObligation boundedPolicy := by
  apply functional_for .bounded
  intro r a b x _ hx
  rw [ite_eq_right (by simp)]
  exact run_different r a b x hx.1 (hx.2 rfl)

theorem boundedPrivacy : PrivacyObligation boundedPolicy := privacy_for .bounded

#noctium_register_functional boundedFunctional for boundedPolicy
#noctium_register_privacy boundedPrivacy for boundedPolicy

def firstPolicy := policy .first

theorem firstFunctional : FunctionalObligation firstPolicy := by
  apply functional_for .first
  intro r a b x _ hx
  rw [ite_eq_right (by simp)]
  exact run_update "firstUpdate" r a b x hx.1

theorem firstPrivacy : PrivacyObligation firstPolicy := privacy_for .first

#noctium_register_functional firstFunctional for firstPolicy
#noctium_register_privacy firstPrivacy for firstPolicy

end ModuleLedgerFixture

#noctium_source_proof_coverage ModuleLedgerFixture.concrete
