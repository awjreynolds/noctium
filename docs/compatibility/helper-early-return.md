# Typed helper early return

The pinned Compact 0.38.0 compiler (`d542da7d7`) and Noctium on the earlier Ledger 9.1.0.1 / ZKIR 3.2.1 target agree on the selected pure helper call. The helper returns 17 for `early=true, amount=8` before checking the continuation. It returns 7 for `early=false, amount=7`. Both source paths reject `early=false, amount=8` at the continuation assertion.

The native test checks the emitted relation for both accepted inputs, checks the exact returns and unchanged state, and rejects a replacement return expression of 18. It also rejects the failing continuation during preparation. This covers the selected `C-LANG-CONTROL` and `C-LANG-FUNCTION` cases, not all helper control flow.

Run the oracle and native checks from the repository root:

```sh
node tests/compact/helper-early-return.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210"
LAKE_CACHE_DIR="$MAIN_CHECKOUT/.lake/artifact-cache" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true lake build noctium Noctium:shared
lake env lean tests/HelperEarlyReturn.lean
lake exe noctium compile tests/HelperEarlyReturn.lean --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json --emit ledger --output "$SCRATCH/artifacts"
CARGO_HOME="$MAIN_CHECKOUT/build/toolchains/cargo" CARGO_TARGET_DIR="$PWD/runtime/target" cargo test --offline --manifest-path runtime/Cargo.toml --test helper_early_return
```

The committed native fixture comes from the compile command above. SHA-256 identities:

Artifact digests from this historical run are omitted.


The evidence uses a local native checker. It does not add a proof, key, deployment or ledger receipt.
