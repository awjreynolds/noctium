# Typed helper early return

The pinned Compact 0.36.1 compiler (`7fa3a117c`) and Noctium's Ledger 9.1.0.1 / ZKIR 3.2.1 target agree on the selected pure helper call. The helper returns 17 for `early=true, amount=8` before checking the continuation. It returns 7 for `early=false, amount=7`. Both source paths reject `early=false, amount=8` at the continuation assertion.

The native test checks the emitted relation for both accepted inputs, checks the exact returns and unchanged state, and rejects a replacement return expression of 18. It also rejects the failing continuation during preparation. This covers the selected `C-LANG-CONTROL` and `C-LANG-FUNCTION` cases, not all helper control flow.

Run the oracle and native checks from the repository root:

```sh
node tests/compact/helper-early-return.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210"
LAKE_CACHE_DIR="$MAIN_CHECKOUT/.lake/artifact-cache" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true lake build noctium Noctium:shared
lake env lean tests/HelperEarlyReturn.lean
lake exe noctium compile tests/HelperEarlyReturn.lean --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger --output "$SCRATCH/artifacts"
CARGO_HOME="$MAIN_CHECKOUT/build/toolchains/cargo" CARGO_TARGET_DIR="$MAIN_CHECKOUT/runtime/target" cargo test --offline --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 --test helper_early_return
```

The committed native fixture comes from the compile command above. SHA-256 identities:

| Artifact | SHA-256 |
| --- | --- |
| `tests/HelperEarlyReturn.lean` | `a7d35d1296bd78c35fdbd28fd5694ddb42b72d62e9d2a413dbde3d1a02e1cb37` |
| `tests/compact/HelperEarlyReturn.compact` | `0a630ede065a1ad20389eed6b4da028c5ec648d2c57d958a9d37c6d054084bb5` |
| `HelperEarlyReturn.evaluate.impact.json` | `1cb0f18dda6c92548896d93346cb8fbc74f446ff89bdbc8fcd1ec8409ae86098` |
| `HelperEarlyReturn.evaluate.zkir` | `e9fdea32e753964c40e3350f72753834c66a59e7dab296f61a3975e8f3b0faec` |

The evidence uses a local native checker. It does not add a proof, key, deployment or ledger receipt.
