# Source proofs for generated module contracts

Run `bash tests/modules/positive-coverage.sh` for the focused check.
`bash tests/modules/check.sh` also checks
[module origins, import aliases and disclosure](proof-profiles.md#module-export-identity).
Both commands use temporary files under `build/experiments`.

## How the compiler exposes the checked contract

The [frontend](../../Noctium/Frontend/Core.lean) rebuilds the registered
module request and validates the resulting contract. For supported
modules the frontend defines the named contract as a closed Lean term.
The kernel reduces the entrypoint list without evaluating the partial
module specializer. The [compiler](../../Noctium/Compiler.lean) still rebuilds
the request from its registered sources before emitting artifacts.

The [quoter](../../Noctium/Authoring/QuoteModule.lean) accepts a nonempty
set of ordinary, unsealed Native or UInt cells with default alignment.
All generated circuits must use circuit exports. Supported effects are
cell reads, cell writes and `require` conditions. Witness exports,
constructors, explicit call inputs, returns, effect guards and paged
bindings retain the previous elaboration path.

`Noctium.Authoring.QuoteModule.restored` proves reconstruction preserves
the entire contract for every successful projection. The
[fixture](../../tests/modules/QuotedLedger.lean) checks the generated
entrypoint count by reflexivity. Controls exclude empty state, a Jubjub
point cell, a sealed cell, a constructor, call inputs and a cross-contract
effect from quotation.

## Proof registration and identity

The [source fixture](../../tests/modules/Native.lean) registers no proofs.
The [updates](../../tests/modules/UpdatePolicies.lean) register six roles
directly against `ModuleLedger`. The [reader](../../tests/modules/ReaderPolicy.lean)
adds the last two. All four operations have functional and successful
public observation proofs. The policies assume a fixed evaluation context,
one canonical public input and either ordering of two well-formed cells.
The reader rejects a value unequal to the shared cell. Each update
replaces only its own cell.

The kernel checks `ModuleLedger = ModuleLedgerFixture.concrete` by
reflexivity against an [independent model](../../tests/modules/ConcreteLedger.lean).
The [coverage test](../../tests/modules/QuotedCoverage.lean) checks the
reconstruction, equality and policy proofs for unapproved axioms.
A second declaration built from the same request has identical
entrypoints and a different contract name. The second declaration
receives zero roles after all eight proofs load.

The [checker](../../tests/modules/check-positive-coverage.py) rejects
a proof from the other alias, a Boolean index, a crossed policy and an
elevated native verification claim for each covered declaration.
The runner independently compiles the generated contract and the model,
then compares the manifest, four Impact plans and four ZKIR files byte
for byte. The source proofs leave specializer correctness, native execution
and deployment outside their scope.
