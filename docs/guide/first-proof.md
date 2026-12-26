# Prove a property of your own contract

This page takes a new contract from an empty file to a checked functional
proof. Copy the two files, then change them for your own operation. The
[guide test](../../tests/test_guide_examples.py) writes both files and runs
every command below. Some practice with Lean proofs helps. The page does not
teach Lean.

## Choose the file locations

Keep your files inside the clone and run every command from the repository root.
The compiler reads the target manifest from there, and Lean derives each module
name from the path under it.

| File | Module name | Holds |
| --- | --- | --- |
| `examples/SharedPrice.lean` | `examples.SharedPrice` | The contract |
| `proofs/SharedPriceProof.lean` | `proofs.SharedPriceProof` | The specification, policy and proof |

## Write the contract

Several people can change one stored price. A caller must name the price they
last saw, so nobody overwrites a change they have not seen. Save this as
`examples/SharedPrice.lean`:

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
    require eq(current, seen)
    write price := next
  end
end
```

## Write the specification, policy and proof

Decide what the operation must do before proving anything:

| Clause | Here |
| --- | --- |
| `initial`, `invariant` | The ledger holds one 32-bit price |
| `precondition` | The request is well-formed. It may still name the wrong price |
| `enabled` | The named price is the stored price, so the call must succeed |
| `postcondition` | The caller named the stored price, and the new price replaced it |

Put a rule that callers might break in `postcondition`, not in `precondition`.
A precondition only assumes the rule. The postcondition makes you prove that
the contract enforces it. The [exact obligation](../development/proof-registration.md#typed-obligations)
uses all of the clauses.

Save this as `proofs/SharedPriceProof.lean`:

```lean proof
import examples.SharedPrice
import Noctium.Verification
import Noctium.Verification.SourceEffects

namespace SharedPriceProof
open Noctium Verification

def reprice : Entrypoint := SharedPrice.entrypoints[0]'(by decide)

/-- The largest `UInt 32`. -/
local notation "largest" => 4294967295

def inputs (seen next : Nat) : EvalEnv :=
  [("seen", .uint largest seen), ("next", .uint largest next)]

def state (price : Nat) : LedgerState := { cells := [("price", .uint largest price)] }

/- The specification. -/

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

/- The policy. -/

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

/- Two examples, run before proving anything. -/

def testContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "this contract does not hash"
}

example : reprice.run testContext (inputs 5 8) (state 5) = .ok ([], state 8) := by
  with_unfolding_all rfl

example : (reprice.run testContext (inputs 4 8) (state 5)).isOk = Bool.false := by
  with_unfolding_all rfl

/- A wrong result must break the property: here the price stayed at 5. -/
example : ¬ postcondition testContext (inputs 5 8) (state 5) [] (state 5) := by
  rintro ⟨seen, next, supplied, _, stored, _⟩
  simp [inputs, state] at supplied stored
  omega

/- The proof: each stage of a call, then the whole call, then the obligation. -/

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

/-- A call succeeds exactly when it names the stored price. It then stores the new one. -/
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

The proof follows one call through the source model. `circuit_accepts` covers
the inputs, `effects_result` covers the ledger effects and `reprice_iff` joins
them. `functional` then reads each part of the obligation from `reprice_iff`.

## Build and check

Build the compiler and the verification library, then compile your files in
import order: the contract first, then each proof file after the files it
imports.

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

`lean` prints nothing when a file compiles. The last command exits 0 and starts
with `Checked source functional proof SharedPriceProof.functional`. After an
edit, compile that file and every file after it again.

To start from an unfinished theorem, compile a file which stops after `policy`
and run [`proof scaffold`](proofs.md#print-the-obligation). It prints the
statement to prove.

## Break it on purpose

Delete the `require` line from the contract and compile both files again. The
second example and `effects_result` now fail, because a caller with an old price
succeeds. A proof which still passes after you remove the rule does not cover
the rule.

## What this proof covers

The theorem is about the Lean source of one operation. It says nothing about
the emitted circuit, other contracts or deployment, and `privacyGuarantee`
claims nothing. See [what a checked proof covers](proofs.md#what-a-checked-proof-covers).

## Practise

The [proof exercises](exercises/README.md) start from files with missing proofs
and check your answers. [A property of the private claim](exercises/claim-property.md)
is a single property of an existing contract. In
[the voucher exercise](exercises/voucher-operation.md) you write the operation,
its specification and its proof.
