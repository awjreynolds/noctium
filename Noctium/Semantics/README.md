# What a typed contract means

These files say what a contract does, as Lean functions that a proof can use. They are the source side of the theorems. The compiler output is the other side.

- Values and expressions: `Values.lean`, `Expression.lean` and `ValueExpressions.lean`.
- Contract state: `Storage.lean`.
- One effect after another, with its guard: `EffectStep.lean`.
- Calls that wait for the ledger: `PendingLedger.lean`. It does not say whether the ledger accepts them.

## Where to start

[Semantics.lean](../Semantics.lean) beside this folder runs a whole circuit and a whole entry. Then read `runGuardedEffectStep` in [EffectStep.lean](EffectStep.lean). The imports go from values to expressions, storage and effects.

## What must not change alone

- The meaning of an operation and its compiled form: [Effect.lean](../IR/Effect.lean), [AppendEffect.lean](../Backend/Impact/AppendEffect.lean), [OperationJson.lean](../Backend/OperationJson.lean) and [plan.rs](../../runtime/src/plan.rs). [Add a ledger read](../../docs/add-an-operation.md) lists every place.
- What an operation makes public: [Disclosure.lean](../Disclosure.lean).
- A definition below a published theorem. Run `python3 -B scripts/proofs/published-statements.py` after the change.
- A failed step returns an error and no new state. Proofs depend on that.
