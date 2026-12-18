# Checking a quoted module contract

Run `bash tests/modules/positive-coverage.sh` for the focused check.
`bash tests/modules/check.sh` also runs the
[module export controls](proof-profiles.md#module-export-identity).
Both commands use temporary files under `build/experiments`.

## Which declaration has proofs?

The [production fixture](../../tests/modules/Native.lean) defines
`ModuleLedger` through a partial module specializer. Lean evaluates the
declaration during compilation, but the kernel cannot reduce the length
of its entrypoint list to justify the four finite indices by reflexivity.
The fixture keeps all eight source roles missing.

The [test quoter](../../tests/modules/QuotedLedger.lean) rebuilds the
registered request from source before the companion model enters the
import tree. The quoter uses the typed circuit quotation instances and
adds a closed, safe definition named `ModuleLedgerQuote.quoted`.
The definition contains the checked values and a total reconstruction
function. Kernel reduction gives four entrypoints.

The quoter accepts ordinary unsealed cells with default alignment,
read and write effects, and `require` conditions. The projection preserves
each circuit, expression type, operation name, source span and effect order.
The theorem `ModuleLedgerQuote.restored` proves reconstruction returns
the whole original contract for every successful projection. Four
controls reject a constructor, sealed cell, call inputs and a
cross-contract effect.

The [coverage test](../../tests/modules/QuotedCoverage.lean) proves
`ModuleLedgerQuote.quoted = ModuleLedgerFixture.concrete` by reflexivity.
The kernel checks the complete contract against the
[independently written model](../../tests/modules/ConcreteLedger.lean).
The test audits the reconstruction, equality and policy theorems for
unapproved axioms.

## Evidence and limits

The [checker](../../tests/modules/check-positive-coverage.py) requires
six roles after registering three updates, then eight after registering
the reader. The quote has the same eight roles. The policies cover
functionality and successful public observations for a fixed evaluation
context, one canonical public input and either ordering of the two
well-formed cells. The reader rejects a value unequal to the shared cell.
Each update replaces only its own cell.

For each covered declaration the checker rejects a proof from the other
alias, a Boolean index, a crossed policy and an elevated native verification
claim. The original fixture still reports zero roles after both imports.
The runner independently compiles the original fixture and the concrete
model and compares the manifest, four Impact plans and four ZKIR files
byte for byte.

The [transfer theorem](../../tests/modules/ReaderPolicy.lean) for the
original declaration still requires `ModuleLedger = ModuleLedgerFixture.concrete`.
Matching compiler output supplies no proof of this premise. The test
leaves production elaboration unchanged and makes no claim about
specializer correctness, native verification or deployment.
