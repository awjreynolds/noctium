# Typed named helpers

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.
Steps that run a ZKIR 3.2 tool or checker do not accept current output.

Issue 41 uses structured Lean source declarations, without a Compact dependency.
`Noctium.Helpers.Program` contains lexical scopes, typed named declarations and
monomorphic exports. `noctium_helper_circuit name from program entry "export"`
checks and registers an export in the existing frontend. Existing
`noctium_contract` entries then use the resulting circuit normally.

See [the complete source example](../../tests/HelperSource.lean). Its `relation`
helper calls a forward-declared `square`, checks the result against a public
parameter and returns the public parameter. `helperComposed` and `helperDirect`
express the same scalar relation. `HelperContract` uses the composed relation
with a native state-cell write.

```lean
import Noctium.Frontend
open Noctium.Helpers

def arithmeticHelpers : Program := {
  declarations := [{
    id := ⟨0, 0⟩
    name := "double"
    parameters := [⟨"x", .native⟩]
    result := .scalar .native
    declaredPure := true
    body := [.return (some (.binary .add (.ref "x") (.ref "x")))]
  }]
  exports := [{
    name := "double"
    target := ⟨0, 0⟩
    inputs := [{name := "x", ty := .native, visibility := .public}]
  }]
}

open scoped Noctium
noctium_helper_circuit doubleRelation from arithmeticHelpers entry "double"
```

Declare structured programs before opening the Noctium syntax scope, or use
`Bool.true` and `Bool.false` for Lean Boolean fields. The scope reserves source
keywords such as `true`, `false` and `output`.

## Call a helper in a readable witness circuit

```lean
noctium_witness_circuit rewrite using readingWire with readingHelpers where
  public seed : Native
  let changed := invoke(raiseReading, [witness loadBase(seed), true])
  output result := disclose(changed)
end
```

The `with` clause links one Lean `Helpers.Program`. It keeps the original lexical
scopes and declarations. Generated codec helpers and the entry use free
declaration IDs. `invoke` evaluates arguments once in source order, then uses
ordinary helper overload and disclosure checks.

The paired Compact and native fixture calls one aggregate helper from two
entries. One returns the changed record and one projects its reading.
[Lean fixture](../../tests/ReadableRecordConstruction.lean) · [Compact comparison](../../tests/compact/readable-record-construction.mjs)

## Checking and execution

A declaration has a lexical identity `(scope, ordinal)`. Names identify overload
sets, not declarations. A scope has an optional parent. Calls search compatible
signatures within one scope before visiting its parent. An inner compatible
candidate wins even when an outer declaration also matches. Multiple compatible
candidates in the first matching scope fail, without choosing the narrowest
signature. A value binding blocks lookup through its scope. Argument types use
scalar widening rules. Explicit casts perform checked narrowing.

Every declaration signature and statement receives static checks. Reachable
call-graph cycles fail before lowering. Unreachable recursive declarations are
excluded from recursion and purity analysis. Bodies retain checks after an
explicit return. This is a deliberate diagnostic difference from pruning all
unused syntax before type checking.

The focused mutual-recursion comparison is in
[`tests/mutual-helper-recursion-diagnostics.json`](../../tests/mutual-helper-recursion-diagnostics.json).
It records the pinned compiler commands, source and emitted artifact hashes,
the acyclic result 3, and the raw diagnostics before and after moving the
second declaration one line. Compact reports both helper declaration lines.
Noctium reports the enclosing `noctium_helper_circuit` source line and the
default `:1:1` helper span. Both reject the reachable cycle before emitting a
relation or JavaScript contract. Noctium also reports the failed entrypoint
registration and absence of a circuit after the recursion error. The test
does not claim equivalent diagnostic location granularity.

Replay with the pinned Compact 0.38.0 compiler and runtime 0.23.0 paths:

```sh
lake build noctium Noctium:shared
node tests/compact/mutual-helper-recursion.mjs "$COMPACTC" "$COMPACT_RUNTIME"
```

Each replay creates and removes its own directory under `build/experiments/`.
The runner reads the tracked receipt and compares the six source digests,
the accepted Impact and ZKIR digests, and both compilers' exit statuses and
diagnostics. Diagnostic comparisons ignore the fixture directory prefix and
retain the reported line, column, and message.

Parameters and results have declared types. Statements support typed local
bindings, discarded expressions, assertions and returns. Falling through, or
returning without a value, produces unit. A scalar result therefore requires a
compatible explicit return. Unit is separate from scalar `Ty` and never becomes a
public result slot.

Calls lower to ordered scalar `Expr.letE` bindings with fresh names. Actual
arguments evaluate left to right once, then the body evaluates. Unused arguments
still evaluate. The same rule retains unused failing casts and assertions.
`Expr.assertE` preserves assertion order inside the body. The Lean evaluator,
native producer, Rust runtime and emitted native-plan expression format share
these sequencing rules. Locals preserve Boolean and bounded-unsigned types.
Bindings restore the enclosing environment on exit.

## Effects and disclosure

Transitive summaries distinguish witness access, private-state access, ledger
reads, ledger writes, assertions, fallible casts, events and cross-contract
calls. Assertions and fallible scalar casts are permitted in pure helpers.
Witness/private-state access, ledger access, events and cross-contract calls
make a helper impure, including through another helper. Declared purity checks
reachable helper bodies, including literal-false branches and empty finite
ranges. An ordinary helper with an empty range emits no callbacks from its
body. Eager `select` checks and evaluates both operands.
[Compact empty-range comparison](../../tests/compact/empty-range-purity.mjs)

Ledger-mode helper lowering supports cell and map reads and writes, events, and
contract-call claims. For example, `tests/ContractCaller.lean` checks a guarded
claim inside a helper body. `Helpers.trace` separately evaluates explicit
labelled effect fixtures to test ordering. Those trace fixtures supply results
and record labels, and invoke no witness callbacks or external effects.

Compilation invokes mandatory DF-00 after call lowering. A parameter receives
the actual argument's private origins through its local binding. Arithmetic,
casts, hashing and further calls retain those origins. Explicit `disclose`
clears only the wrapped value's origins. Assertion arguments are checked for
valid origins, but assertion success/failure is outside DF-00's current
successful-execution disclosure claim. Helpers add no disclosure exemption.

The package supports scalar and checked composite parameters/results, component
disclosure, generics and unit. [Native helper branches](native-helper-branches.md)
cover witness-free structured control, including unit and aggregate results.
Anonymous operators have an implementation in `Noctium.Helpers.Iteration`.
General structured witness/state effects retain their separate feature scope.

## Compiler resource policy

`Helpers.Limits` defines local implementation caps. These are not Compact
language limits. Existing `compile`, `analyze`, `infer`, `resolve`,
`checkDeclaration` and `trace` APIs apply the defaults. Their `WithLimits`
variants accept stricter budgets for embedding and small-budget tests.
Every supplied field must stay at or below the immutable implementation policy.
Raised budgets fail before any program traversal.

The defaults allow 256 declarations, scopes and exports, 64 parameters,
arguments, exported inputs or value bindings per scope, and 16,384 total source
statement/term nodes. Source term nesting is limited to 128. A bounded work-list
preflight checks source size and depth before recursive type analysis.

Reachable call depth is limited to 64. Memoized call-graph analysis allows
65,536 visits, including cache hits. Summaries retain repeated call sites when
counting expansion. Each declaration contributes a conservative node allowance
of three times its statement count, term count, parameter count and two wrapper
nodes. Each call site adds its callee's allowance, including repeated calls to
the same declaration. Addition saturates at the configured cap plus one.
The corresponding conservative depth bound adds each declaration's allowance
for statements, maximum term depth, parameters and wrappers along the longest
callee path. Defaults cap expanded nodes at 65,536 and depth at 256.
These checks run before constructing inlined expressions. They include syntax
after a return and therefore sometimes reject more than a runtime-only count.

Metadata also receives fixed preflight caps: names, labels and span filenames
use at most 1,024 UTF-8 bytes, scope/ordinal identities fit unsigned 64-bit
integers, and source line/column numbers stay at or below 1,000,000,000. The
checks precede repeated string conversion or diagnostic formatting. Rejected
metadata is not echoed. These are local implementation caps.

Lowering and trace evaluation each receive a separate shared budget of 131,072
steps. Every term, body continuation, call and parameter consumes fuel before
execution or construction. Call-resolution and public raw-program entrypoints
also receive source preflight checks. Resource failures return diagnostics.
They do not discard arguments, skip checks or weaken disclosure.

The regression fixture with 13 declarations and two calls per non-leaf
function fails before its exponential expression tree is built. A two-function
fixture exercises exact boundaries of 30 conservative expanded nodes, depth 21,
three memoized graph visits and ten execution steps. Its next smaller limits
fail. A ten-level DAG requires 21 graph visits, demonstrating cache reuse.

## Evidence

Run `lake env lean tests/Helpers.lean` and
`lake env lean tests/HelperSource.lean`. The cases cover `FN-ARGS-ORDER`,
`FN-RETURN-UNIT`, the three overload cases, direct and mutual recursion,
`FN-PURE-INDIRECT` and scalar `DISC-HELPER`. Extra cases cover hidden function
bindings, unreachable recursion, source-wide purity, capability errors, fresh
binding capture avoidance, unused failing arguments, unique export/declaration
identities and missing nested native assertions.

`runtime/tests/helpers.rs` checks native local binding scope, scalar type
preservation, assertion order and unused argument failure. Native checker/prover
qualification for the composed/direct source pair lives in
[the helper qualification runner](../../tests/helpers/qualify.mjs). Its output
records acceptance and rejection evidence separately from Lean unit checks.


With ZKIR 4.0.0-rc.2 the helper and direct relations are identical and use k=9, the
smallest size of that release. For each relation the official checker accepted valid and
zero cases and rejected wrong secrets, public inputs and public outputs. Proof server
10.0.0-rc.2 generated and verified a 2,609-byte proof for each, and refused the same
request with the verifier key of another circuit. These are scalar
fixture results, separate from general compiler preservation or ledger correspondence
proofs. The [output of that run](../../tests/helpers/helper-prove-evidence.json), made on
2026-12-25 with `qualify.mjs DIRECTORY prove OTHER.verifier`, names the circuits,
cases and proofs by SHA-256. A new run also names its commit, and `prove` refuses
uncommitted changes outside `docs`.

Regenerate source artifacts through the matching target:

```sh
lake exe noctium compile tests/HelperSource.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --output /private/tmp/noctium-helper-source
```

Generate the relation keys with the ZKIR 4.0.0-rc.2 tool and `MIDNIGHT_PP` set to a folder
with Midnight's `bls_midnight_2p9`. Run `node tests/helpers/qualify.mjs DIRECTORY check`
for checker cases, or replace `check` with `prove OTHER.verifier` after key generation.
`OTHER.verifier` is the verifier key of any other circuit. The program fails unless the
service refuses it.
Proof mode uses the local proof service at `http://127.0.0.1:26300` by default.
`NOCTIUM_PROOF_SERVER` selects another loopback service.
