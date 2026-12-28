# Ledger backend

Paths below are relative to this folder. Each citation names a declaration.

## Interface

- Compiler.lean calls `Zkir.lean#lowerPrunedEntrypoint` for an already pruned ordinary entry. The result pairs a logical plan with a checked ledger relation. For an unpruned entry use `Zkir.lean#lowerEntrypoint` to get the relation alone.
- The files in `Zkir/` are internal. Their shared helpers have names in `Zkir.Internal`, and [a rule](../../docs/development/code-rules.md#internal-names-of-a-divided-module) lists who may use them.
- For the VM operations in the physical root use `Impact.lean#lowerLedger`. For logical operation boundaries before nesting use `Impact.lean#lowerWithEffectBoundaries`. Each end is exclusive and includes the public input prefix.
- A migration reads the prior layout and writes the next through `Migration.lean#lowerPlan`. [The standalone inner proof test](../../tests/InnerProofs.lean) defines its own `lowerEntrypoint` for nested proof checks.
- Check instruction support in `Native.lean#requireInstruction` and known key generation refusals in `KeyGeneration.lean#refusalReason?`. An empty refusal result gives no key generation guarantee.

## Invariants

- Change record map value writes in `Impact.lean#compositeWritePathOps`. The selected record type and ordered field types must match. For a keyed write `Impact.lean#pathWriteCompositeOps` adds one level to the key count and rejects depths of 16 or more. Physical nesting in `Impact.lean#nestPlan` needs a separate depth check.
- One activity position belongs to each native opcode. Split compound operations in `Impact.lean#Op.fieldGroups`. Ordinary opcodes use `Impact.lean#Op.fields`. A missing group shifts subsequent transcript positions. `Zkir/Ledger.lean#lowerLedgerOperations` calls `Zkir/Circuit.lean#bindPublicGuarded` once per group to emit an impact instruction. An absent guard defaults to true.
- `NativeExpected.lean#expectedEntrypoint` calls `Impact.lean#lowerLedger` again. A shared slot error might agree on both sides. `NativeProducer.lean#validate` checks the supplied expectation, including communication policy and final output shape. Review normalization in `NativeMeaning.lean#normalize` against the default lowering.

## Side Effects

- `Zkir/Ledger.lean#lowerEntrypointBody` changes the in-memory lowering state and ends with public returns. `Zkir.lean#lowerPrunedEntrypoint` writes no files and runs no ledger. The caller in Compiler.lean serializes the logical plan. Rust applies root depth when preparing the call.
- `AggregateFixture.lean#main` is a separate fixture command with IO. Keep fixture output outside the ordinary compilation path.
- At the Rust boundary, `../../runtime/src/lib.rs#execute_next` turns an insert of depth n into Op::Ins at n + root_depth − 1. Zero n and adjusted depths above fifteen fail.
