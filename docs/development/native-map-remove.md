# Native map deletion

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

`remove escrow[disclose(owner)][disclose(spender)]` removes one entry from
an existing nested map. An absent final key is a no-op. An absent parent map
rejects, matching the pinned ledger VM. Removing a key preserves its siblings
and the other outer-map entries.

Removal accepts scalar and checked composite map values. It does not read the
removed value or require a caller-supplied replacement. Map keys and activity
guards follow the same disclosure checks as insertion and replacement.

The typed `removePath` effect lowers to a `mapRemove` plan operation. For N map
keys, the runtime emits four native VM operations:

1. Index the parent map with the path retained on the stack.
2. Push the final key using its declared alignment.
3. Remove the key with uncached `Rem`.
4. Reinsert the changed parent through the retained path with uncached `Ins(N)`.

Each operation has a separate Impact activity group. A false source guard skips
all four and avoids evaluating the removal path. No ZKIR instruction name is
added. This extends native ledger-state lowering.

The pinned Compact oracle and native checker agree on deleting a present
child, repeating an absent-child deletion, preserving sibling records,
rejecting an absent parent, and skipping an inactive path. [Lean source](../../tests/NativeMapRemove.lean) · [Compact oracle](../../tests/compact/native-map-remove.mjs) · [Native checker](../../runtime/tests/native_map_remove.rs)

Ledger 10 finalized leaf removal and whole-map entry
removal. The leaf removal preserved both sibling records. The
whole-map removal deleted the first owner's nested map and retained the
second owner's exact record. Repeated and inactive removals preserved the
finalized state bytes. An active removal with a missing parent rejected
during preparation and retained the admitted state token. This qualifies
the circuit method on supported typed paths. [Funded receipt](nested-map-remove-localnet-receipt.json)

Compile the fixture with `--emit ledger`. Assemble
authenticated bundles for `seed`, `remove`, and `removeOwner` in separate
subdirectories of one folder. Supply their manifest digests as a JSON object
keyed by entrypoint name and run the test on isolated funded localnet.
[Bundle assembly](portable-artifacts.md)

```sh
NOCTIUM_MAP_REMOVE_BUNDLES=PATH_TO_BUNDLES \
NOCTIUM_MAP_REMOVE_MANIFESTS=JSON_OF_MANIFEST_DIGESTS \
NOCTIUM_MAP_REMOVE_PARAMETER_CACHE=PATH_TO_TRUSTED_PARAMETER_CACHE \
NOCTIUM_MAP_REMOVE_NODE=http://127.0.0.1:29944 \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --lib \
  --features localnet \
  nested_map_remove_finalizes_and_preserves_siblings -- --ignored --nocapture
```

The confidential-token port needs this primitive when refunding and replacing
an owner's prior escrow approval.
