# Native Map reset

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

`reset values` replaces a typed Map with an empty Map. The two-entry fixture
seeds `1 → 19` and `2 → 23`. Compact 0.38.0 returns false for membership and
zero for size after reset. Its final Map contains neither key. [Lean source](../../tests/NativeMapReset.lean) · [Compact oracle](../../tests/compact/native-map-reset.mjs)

Ledger 10 finalized the two inserts and then accepted the exact empty
Map state. The funded case uses a
root `Map<Field, Field>`. [Finalized receipt](native-map-reset-localnet-receipt.json)

Compile the fixture and assemble authenticated
`seed` and `clearMap` bundles. Supply the manifest digests as a JSON object
keyed by entrypoint name. Run the test on the funded development node.
[Bundle assembly](portable-artifacts.md)

```sh
NOCTIUM_MAP_RESET_BUNDLES=PATH_TO_BUNDLES \
NOCTIUM_MAP_RESET_MANIFESTS=JSON_OF_TWO_MANIFEST_DIGESTS \
NOCTIUM_MAP_RESET_PARAMETER_CACHE=PATH_TO_TRUSTED_PARAMETER_CACHE \
NOCTIUM_MAP_RESET_NODE=http://127.0.0.1:29944 \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --lib \
  --features localnet \
  native_map_reset_finalizes_an_exact_empty_state -- --ignored --nocapture
```

## Nested Map reset

`reset nestedValues[disclose(owner)]` replaces the selected inner Map with
an empty Map and keeps the outer entry. Compact 0.38.0 and Ledger 10
both initialized empty owner 30 on an active reset. The inactive reset kept
the state unchanged. Clearing owner 10 left owner 20’s `3 → 31` untouched.
All three calls finalized. [Finalized receipt](nested-map-reset-localnet-receipt.json)

Use the same source and profile. Assemble the `seedNested` and `clearInner`
bundles and pass their manifest digests to the funded test.

```sh
NOCTIUM_NESTED_MAP_RESET_BUNDLES=PATH_TO_BUNDLES \
NOCTIUM_NESTED_MAP_RESET_MANIFESTS=JSON_OF_TWO_MANIFEST_DIGESTS \
NOCTIUM_NESTED_MAP_RESET_PARAMETER_CACHE=PATH_TO_TRUSTED_PARAMETER_CACHE \
NOCTIUM_NESTED_MAP_RESET_NODE=http://127.0.0.1:29944 \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --lib \
  --features localnet \
  nested_map_reset_retains_initialized_empty_parent_and_sibling -- --ignored --nocapture
```
