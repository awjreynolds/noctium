```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit repriceInputs where
  public seen : UInt 32
  public next : UInt 32
end

noctium_contract SharedPrice where
  cell price : UInt 32
  entry reprice uses repriceInputs where
    read price as current
    assert eq(current, seen), "counter changed"
    write price := next
  end
end
```

```lean proof
import examples.SharedPrice
import Noctium.Verification
import Noctium.Verification.SourceEffects

namespace SharedPriceProof
open Noctium Verification

def reprice : Entrypoint := SharedPrice.entrypoints[0]'(by decide)

local notation "largest" => 4294967295

def inputs (seen next : Nat) : EvalEnv :=
  [("seen", .uint largest seen), ("next", .uint largest next)]

def state (price : Nat) : LedgerState := { cells := [("price", .uint largest price)] }


def valid (before : LedgerState) : Prop :=
  ∃ price ≤ largest, before = state price

def precondition (ctx : EvalContext) (supplied : EvalEnv) (_before : LedgerState) : Prop :=
  ctx.modulus = Field.modulus ∧
    ∃ seen ≤ largest, ∃ next ≤ largest, supplied = inputs seen next

def enabled (_ctx : EvalContext) (supplied : EvalEnv) (before : LedgerState) : Prop :=
  supplied.lookup "seen" = before.cells.lookup "price"

def postcondition (_ctx : EvalContext) (supplied : EvalEnv) (before : LedgerState)
    (outputs : EvalEnv) (after : LedgerState) : Prop :=
  ∃ seen next, supplied = inputs seen next ∧ before = state seen ∧
    after = state next ∧ outputs = []


def policy : AuditPolicy := {
  subject := {
    contract := SharedPrice
    entrypoint := ⟨0, by decide⟩
    specification := {
      initial := valid, invariant := valid, precondition, enabled, postcondition }
  }
  privacy := { releases := .none, scope := .successfulOnly }
  functionalGuarantee := "A price changes only if the caller named the stored price."
  privacyGuarantee := "Not claimed. This contract has no private input."
}


def testContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "this contract does not hash"
}

example : reprice.run testContext (inputs 5 8) (state 5) = .ok ([], state 8) := by
  with_unfolding_all rfl

example : (reprice.run testContext (inputs 4 8) (state 5)).isOk = Bool.false := by
  with_unfolding_all rfl

example : ¬ postcondition testContext (inputs 5 8) (state 5) [] (state 5) := by
  rintro ⟨seen, next, supplied, _, stored, _⟩
  simp [inputs, state] at supplied stored
  omega


theorem fits {ctx : EvalContext} (field : ctx.modulus = Field.modulus)
    (bound : value ≤ largest) : ¬ ctx.modulus ≤ value := by
  rw [field]
  exact Nat.not_le.mpr (Nat.lt_of_le_of_lt bound (by decide))

theorem disclosed : Disclosure.entrypoint reprice = .ok () := by with_unfolding_all rfl

theorem circuit_accepts (field : ctx.modulus = Field.modulus)
    (seenOk : seen ≤ largest) (nextOk : next ≤ largest) :
    reprice.circuit.run ctx (inputs seen next) = .ok [] := by
  have validated : reprice.circuit.validate (evaluationCapabilities ctx) = .ok () := by
    unfold evaluationCapabilities
    rw [field]
    with_unfolding_all rfl
  unfold Circuit.run
  rw [validated]
  simp! [reprice, SharedPrice, repriceInputs, inputs, uniqueNames, canonical_eq, runConstraints,
    Nat.not_lt.mpr seenOk, Nat.not_lt.mpr nextOk, fits field seenOk, fits field nextOk,
    show largest ≤ ScalarPolicy.maxUint by decide,
    show ["seen", "next"].eraseDups.length = 2 by decide,
    Except.bind, Bind.bind, Except.pure, Pure.pure]

theorem effects_result (field : ctx.modulus = Field.modulus)
    (seenOk : seen ≤ largest) (nextOk : next ≤ largest) (priceOk : price ≤ largest) :
    (runEffectsWithEnv ctx reprice.effects (inputs seen next) (state price)).bind
        (fun frame => .ok (([] : EvalEnv), frame.2)) =
      if price = seen then .ok ([], state next) else .error "state transition guard failed" := by
  have finished (env ledger) : runEffectsWithEnv ctx [] env ledger = .ok (env, ledger) := rfl
  by_cases same : price = seen <;>
    simp! [reprice, SharedPrice, inputs, state, finished,
      SourceEffects.runEffectsWithEnv_cons_step ctx,
      runEffectWithEnv, Expr.eval, Value.as, Value.pack, canonical_eq, updateAssoc, same,
      Nat.not_lt.mpr seenOk, Nat.not_lt.mpr nextOk, Nat.not_lt.mpr priceOk,
      fits field seenOk, fits field nextOk, fits field priceOk,
      show largest ≤ ScalarPolicy.maxUint by decide,
      Except.bind, Bind.bind, Except.pure, Pure.pure]
  rfl

theorem reprice_iff (field : ctx.modulus = Field.modulus)
    (seenOk : seen ≤ largest) (nextOk : next ≤ largest) (priceOk : price ≤ largest) :
    reprice.run ctx (inputs seen next) (state price) = .ok (outputs, after) ↔
      price = seen ∧ outputs = [] ∧ after = state next := by
  unfold Entrypoint.run
  rw [disclosed, circuit_accepts field seenOk nextOk]
  change (runEffectsWithEnv ctx reprice.effects (inputs seen next) (state price)).bind
    (fun frame => .ok ([], frame.2)) = _ ↔ _
  rw [effects_result field seenOk nextOk priceOk]
  split <;> simp_all [eq_comm]

theorem functional : FunctionalObligation policy where
  initialization _ holds := holds
  preservation := by
    rintro ctx _ _ outputs after ⟨price, priceOk, rfl⟩
      ⟨field, seen, seenOk, next, nextOk, rfl⟩ run
    obtain ⟨rfl, rfl, rfl⟩ := (reprice_iff field seenOk nextOk priceOk).mp run
    exact ⟨⟨price, next, rfl, rfl, rfl, rfl⟩, next, nextOk, rfl⟩
  progress := by
    rintro ctx _ _ ⟨price, priceOk, rfl⟩ ⟨field, seen, seenOk, next, nextOk, rfl⟩ named
    injection named with named
    injection named with _ same
    exact ⟨[], state next, (reprice_iff field seenOk nextOk priceOk).mpr ⟨same.symm, rfl, rfl⟩⟩
  nonvacuity := ⟨testContext, inputs 5 8, state 5, ⟨5, by decide, rfl⟩,
    ⟨rfl, 5, by decide, 8, by decide, rfl⟩, rfl⟩

end SharedPriceProof
```

```sh
lake build noctium Noctium.Verification Noctium.Verification.SourceEffects
lake exe noctium check examples/SharedPrice.lean
work=build/shared-price
mkdir -p "$work/examples" "$work/proofs"
export LEAN_PATH="$PWD/$work:$(lake env printenv LEAN_PATH)"
for module in examples/SharedPrice proofs/SharedPriceProof; do
  lean -o "$work/$module.olean" "$module.lean"
done
.lake/build/bin/noctium proof check proofs.SharedPriceProof \
  SharedPrice.reprice SharedPriceProof.policy functional \
  SharedPriceProof.functional
```
