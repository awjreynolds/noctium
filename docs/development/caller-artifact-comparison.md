# Guarded top-level caller artifact comparison

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

This page compares Compact 0.38.0 and Noctium artifacts for Ledger 10.1.0.0-rc.2.
The retained Compact compiler metadata and finalized receipt are under
`tests/fixtures/caller-artifact/`.

`Caller.lookup` and `NativeCaller.lookup` read a public `enabled` flag. When
enabled, each reads the immediate caller and writes its presence to `recorded`.
The funded test selects the absent top-level caller. It starts with
`recorded = true`, executes the enabled branch, and requires `recorded = false`
after finality.

Compact 0.38.0 at `d542da7d7b9ea109ecf73f44eca43e7bdeedcc56` and Noctium both
emit ZKIR 4 for Ledger 10.1.0.0-rc.2. The two relations agree on ordered public
caller roles, not on their byte encoding.

| Role | Compact | Noctium |
| --- | --- | --- |
| Input | `enabled: Boolean` | public `enabled: Bool` |
| Caller | guarded `Maybe<PublicAddress>` with `is_some`, `is_left`, contract bytes, user bytes | guarded `present`, `isContract`, contract bytes, user bytes |
| Result | six physical fields in Maybe order | six physical fields returned as four logical names |
| Effect | guarded caller read and `recorded` write | guarded `readCaller` and Cell write |
| Communication | commitment enabled | commitment enabled |

## State of the evidence

The [Ledger 10 receipt](../../tests/fixtures/caller-artifact/finalized-receipt.json)
records a finalized call of `NativeCaller.lookup`. The deployed verifier matches
the verifier in the Noctium bundle.

These parts run without a node:

- The Compact runtime check covers absent, contract and user callers with both
  guard values.
- `caller_presence_kind_address_and_guard_bind_to_native_context` checks the
  same six cases on the emitted circuit and plan.

The funded test `caller_bundle_binds_absent_context_and_finalized_state` binds
the absent caller to a bundle, its installed verifier, a checked statement and
one finalized call. It refuses another caller at program replay, an altered
circuit at bundle authentication, and a changed communication commitment at
proof verification.

## Rebuild and compare

Set `COMPACTC` to the Compact 0.38.0 compiler and `COMPACT_MODULES` to the
absolute `node_modules` directory with its Runtime 0.23.0.

```sh
work=build/experiments/caller-artifact
mkdir -p "$work"
"$COMPACTC" --feature-ledger-10 --skip-zk tests/compact/Caller.compact "$work/compact"
cmp "$work/compact/zkir/lookup.zkir" tests/fixtures/caller-artifact/compact-lookup.zkir
cmp "$work/compact/compiler/contract-info.json" \
  tests/fixtures/caller-artifact/compact-contract-info.json
ln -s "$COMPACT_MODULES" "$work/node_modules"
NOCTIUM_COMPACT_RUNTIME_DIR="$COMPACT_MODULES/@midnightntwrk/compact-runtime-v2" \
  node tests/compact/caller.mjs "$work/compact"

lake exe noctium compile tests/NativeCaller.lean --emit ledger --output "$work/native"
NOCTIUM_CALLER_DIR="$PWD/$work/native" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
    --test native_caller -- --ignored
```

The Compact source SHA-256 is
`1a0135ad2acd518ed61c1b52b9f54ff1c041faa788e6027dda9fb9f4d2bd7724`;
its ZKIR is
`3847d724640afe83f8e9645cca4dc00091675ac66f0db5a2f05bd4f522e83312`.

## Record the finalized call

One command compiles the contract, makes the keys and runs the funded test on a
disposable node. `PARAMETERS` is a directory with the verified public proof
parameters.

```sh
python3 -B scripts/replay-live-receipts.py --cache PARAMETERS \
  tests/fixtures/caller-artifact/finalized-receipt.json
node tests/compact/caller-artifact.mjs "$work/native" \
  tests/fixtures/caller-artifact/finalized-receipt.json
```

The comparison checks both circuits and the plan, then requires that the record
names this Ledger 10 profile, source, circuit and plan, and an applied
deployment and call that changed the state. The record does not establish
byte-for-byte equivalence of the Compact and Noctium artifacts or other caller
offers.

## Distinct caller and self addresses

A separate checked A to B call pins A to 32 bytes of `11` and B to 32 bytes
of `22`. B returns its own address followed by the immediate contract caller,
so Compact and the selected native replay both return `[B, A]`. The native
assembly contains exactly two calls, with A as parent and B as child. A
parent commitment to `[A, B]` rejects. An alternate caller context fails
the call forest check even when the parent commits to its altered result.
An alternate child target address also rejects against A's claim.
[Source pair](../../tests/DistinctCallerSelf.lean) ·
[Compact comparator](../../tests/compact/distinct-caller-self.mjs) ·
[Native replay](../../runtime/tests/distinct_caller_self.rs)
