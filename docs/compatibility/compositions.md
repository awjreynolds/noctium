# Composition inventory

The [inventory](zkir-compositions.json) lists operation, type and control-flow combinations that the compiler admits or refuses. An admitted combination has a proof status for each direction. A refused one has its exact diagnostic and an owning issue, or a reason for having none.

It supports [#97](https://github.com/awjreynolds/noctium/issues/97), [#96](https://github.com/awjreynolds/noctium/issues/96) and [#35](https://github.com/awjreynolds/noctium/issues/35). The set admitted for launch is undecided, so the file records `launchAdmitted` as `undecided` and selects nothing.

## Check and update

```sh
source scripts/noctium-dev-env.sh
lake build $(sed -n 's/^import //p' tests/CompositionInventory.lean)
python3 scripts/check-compositions.py
python3 scripts/query-capability.py composition effect.writeCell --full
```

The check runs the [producer](../../tests/CompositionInventory.lean) and takes about 90 seconds on three threads. It fails on a missing, extra or duplicate row, a changed diagnostic or proof scope, and a changed theorem premise. Add `--emit` to regenerate the file. Each new diagnostic then needs a `kind` and an `issue` or `reason`, which later runs keep.

## Read a row

`{T}` in a combination stands for each type in its list. `contexts` names every position with the same outcome.

- `reverse`: a satisfying native assignment implies the source run.
- `forward`: a source run has a native witness.
- `conditional`: the theorem has an open premise that the check does not discharge.
- `unproved`: no cited theorem covers the emitted artifact.

The producer decides every premise that depends only on the program. The `claims` table lists all premises. Hash agreement, canonical inputs and the ledger run remain assumptions about an execution.

The entrypoint and circuit theorems cover artifacts lowered with rewrites off. Default 3.2.1 builds remove repeated range checks and assertions. `shippedUnchanged` is true where that gives the same artifact. Where it is false, the `rewrites` row gives the array theorems. For ledger entrypoints with scalar circuits, returns and guards, and effects on cells or plain maps, `checked_bytes_accepted_iff` covers the shipped artifact in both directions: the [unguarded](../../Noctium/Verification/ShippedCertificate.lean) and [guarded](../../Noctium/Verification/ShippedGuardedCertificate.lean) versions apply to bytes that pass their executable checks. They also assume an admitted initial state and canonical inputs. No state is admitted if any contract declaration is something other than a scalar cell or a plain scalar map, even one the entrypoint does not touch. No input is canonical if the circuit has a byte, opaque or curve input. The executable checks do not test for either case yet, so for such a contract the check can pass while the theorem says nothing. No single theorem covers other shipped artifacts, and the inventory rows do not yet cite these two. The [optimization readiness record](../development/zkir-optimization-readiness.md) covers each rewrite.

Helper rows are unproved because no theorem relates helper lowering to the typed IR.

## Derived and chosen dimensions

The producer reads constructors of expressions, effects, state kinds, ledger values, helper terms, statements, operations and rewrite modes from the Lean environment. A new constructor is probed automatically. A new argument type stops elaboration until it has probe values.

These dimensions are chosen by hand:

- Types: every `Ty` constructor and foreign kind, with UInt64, UInt128 and Bytes32 as representatives.
- Lengths, bounds, literals, one plain record and the shielded coin record.
- Type pairs in effects and ledger state: beside Native, or both equal. The producer tests every pair for a Map write and stops if key and value admission interact.
- State paths: root, one key of each type, or two Bytes32 keys.
- Contexts: output, return, plain and guarded store, a plain, guarded or repeated effect, and four helper shapes.
- Compiler passes other than rewrite modes.

## Not covered

- Two different effects in one entrypoint, or paths deeper than two keys.
- Constructor actions, circuit constraints and private circuit inputs.
- Values at size limits.
- Helper terms inside a loop are evaluated and discarded, so pruning can remove their native rows.
- The local 3.3 target, except where its verdict differs from 3.2.1.
