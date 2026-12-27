# Typed helper early return

The example compares a pure helper call with Compact 0.38.0 (`d542da7d7`). The helper returns 17 for `early=true, amount=8` before checking the continuation. It returns 7 for `early=false, amount=7`. Both source paths reject `early=false, amount=8` at the continuation assertion.

The native test checks the emitted relation for both accepted inputs, checks the exact returns and unchanged state, and rejects a replacement return expression of 18. It also rejects the failing continuation during preparation. This covers the selected `C-LANG-CONTROL` and `C-LANG-FUNCTION` cases, not all helper control flow.

Set `COMPACTC` to the Compact 0.38.0 executable and `COMPACT_RUNTIME` to the installed `@midnightntwrk/compact-runtime-v2` 0.23.0 package directory. Run the checks from the repository root.

```sh
node tests/compact/helper-early-return.mjs "$COMPACTC" "$COMPACT_RUNTIME"
LAKE_CACHE_DIR="$MAIN_CHECKOUT/.lake/artifact-cache" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true lake build noctium Noctium:shared
lake env lean tests/HelperEarlyReturn.lean
lake exe noctium compile tests/HelperEarlyReturn.lean --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json --emit ledger --output "$SCRATCH/artifacts"
CARGO_HOME="$MAIN_CHECKOUT/build/toolchains/cargo" CARGO_TARGET_DIR="$PWD/runtime/target" cargo test --offline --manifest-path runtime/Cargo.toml --test helper_early_return
```

The committed native fixture comes from the compile command above. SHA-256 identities:

Artifact digests from this historical run are omitted.


The evidence uses a local native checker. It does not add a proof, key, deployment or ledger receipt.
