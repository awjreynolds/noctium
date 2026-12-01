# Second signed authority rotation

One synthetic two-entrypoint contract finalized two signed authority handoffs on the isolated Ledger 9.1.0.1 development chain. Its `updateValue` and `readValue` verifier keys were installed before rotation. The authority changed from A at counter 1 to B at counter 2, then to C at counter 3. Both finalizations retained the verifier map, contract data and balance.

The Rust fixture uses public development Schnorr seeds `[29; 32]`, `[30; 32]` and `[31; 32]`. It reuses the authenticated `replacement` and `sibling` bundles from the first rotation fixture. Their manifest SHA-256 pins are `c025a235e11891977a51e71e7005e99360affe936c6d9bef32d54ca4fbcee5e4` and `03612c8dae507f1673bed24d896b524718f7614ed1b5d0007aa169b9ee118310`.

The pinned Ledger 9 WASM package version 1.0.2 rebuilt both `ReplaceAuthority` data-to-sign values byte for byte. Each value has 139 bytes. Their SHA-256 hashes are `cd833ef7dd797127905d4804166085baff2feb682b3d99ff57ab9a26205f139d` for A→B and `1c0d27cd80d83f1a67fa3335500e037527ab5788285b2be617fc73110f05c15f` for B→C. WASM verified each current authority signature and rejected the successor as its signer. The runtime rejected A and B as retired after the second rotation. Ledger admission rejected the old B-signed transaction; this check does not isolate signature failure from its stale counter. A separate C-signed update with the stale counter 2 failed `ReplayCounterMismatch` in a local application, leaving the contract state unchanged.

The funded Rust test passed once on the loopback node. The WASM comparator passed against its retained raw public states. Both rotations have exact finalized receipts:

| Step | Transaction ID | Finalized block | Height | Contract state SHA-256 |
| --- | --- | --- | ---: | --- |
| A→B | `940a91c75b2bc22da696ab80f2f1c79b390405c769055f502e0074a485cb5905` | `6f98d37bc96839f376fcae1badf22b93e5d1dbc35ea05738ab1e869ba7bb4f11` | 59494 | `42526b842f80c1f09900fcf9cc16345ad7137c657d8afd646a4715914969720d` |
| B→C | `2a2fb3715c7a9966ba4fc0c7987914e0164c46c8f2b43458453231cd1f0b4ba5` | `823209691bed6cac62cfbcdf69dd29e5a6a7b28e82b265cd5998b430674413fe` | 59497 | `6620a8dfaa1d7f05812719a3ce5716d2421e01e49ca04f03a874f4d88caff776` |

The exact source and fixture SHA-256 values are:

| File | SHA-256 |
| --- | --- |
| `runtime/src/localnet/verifier_key_maintenance_test.rs` | `59ee6a0c8bd6deb6cbeff4cce060cff4077d707f07aac2e7acb40fb6da62527d` |
| `scripts/zkir/check-second-authority-rotation.mjs` | `2e195bc20b07aa4bf42329c9b5f106e62ce71afb73ba3a0203bf2b65a7c1e506` |
| `tests/native-second-authority-rotation-state-fixture.json` | `5262f607a8d4eac8b7525ede429193c6cc30d67f420097e48e1abccf4e522aa0` |

Compile the runtime test with Rust 1.100.0, `--no-default-features --features zkir-321,localnet`, and the shared Cargo cache. Set `NOCTIUM_AUTHORITY_STATE_NODE=http://127.0.0.1:19944`, `NOCTIUM_AUTHORITY_STATE_BUNDLES` to the pinned bundle directory, `NOCTIUM_AUTHORITY_STATE_PINS` to the two manifest hashes, and `NOCTIUM_AUTHORITY_STATE_PARAMETER_CACHE` to the verified public parameter cache. Run:

```sh
cargo test --locked --offline --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321,localnet --lib localnet::tests::verifier_key_maintenance::finalizes_authority_rotation_with_verifier_map -- --ignored --exact --nocapture
node scripts/zkir/check-second-authority-rotation.mjs tests/native-second-authority-rotation-state-fixture.json
python3 scripts/check-compact-capability-register.py
```

The retained JSON fixture contains the public receipt and serialized contract state at deployment, installation and both rotations. This is one development contract with a single-key Schnorr committee. General maintenance and full Compact SDK equivalence remain open.
