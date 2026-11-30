# Root Map emptiness comparison

This record covers the root Field/Bool Map in issue #1374. Compact reports
`true`, `false`, `false`, `true` for the empty, inserted, overwritten
and removed states. The Rust test compares the same four observations
with the native ABI, checks the stored false value after overwrite, and
rejects the truncated tagged snapshot.

`compact.json` contains the original oracle output. `native.json` retains
the Rust harness result, the toolchain, and the digest of the exact
Compact output passed to that run. `record.json` binds these outputs and
the listed inputs to the tested Noctium commit.

Verify the two retained records from a clone with full Git history.

```sh
python3 scripts/check-compact-comparison-record.py
python3 tests/test_compact_comparison_record.py
```

To regenerate the Map observations, use the checkout pinned in the record
and follow the [native ABI reproduction](../../../docs/development/native-client-abi.md#observe-root-map-emptiness).
The recorded run used the Compact 0.36.1 macOS ARM64 release, Runtime
0.21.0, Rust 1.100.0, Ledger 9.1.0.1 and ZKIR 3.2.1.
