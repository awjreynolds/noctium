# Second signed authority rotation

One synthetic two-entrypoint contract finalized two signed authority handoffs on the isolated Ledger 9.1.0.1 development chain. Its `updateValue` and `readValue` verifier keys were installed before rotation. The authority changed from A at counter 1 to B at counter 2, then to C at counter 3. Both finalizations retained the verifier map, contract data and balance.

The Rust fixture uses public development Schnorr seeds `[29; 32]`, `[30; 32]` and `[31; 32]`. It reuses the authenticated `replacement` and `sibling` bundles from the first rotation fixture. Their manifest SHA-256 pins are `c025a235e11891977a51e71e7005e99360affe936c6d9bef32d54ca4fbcee5e4` and `03612c8dae507f1673bed24d896b524718f7614ed1b5d0007aa169b9ee118310`.

The pinned Ledger 9 WASM package version 1.0.2 rebuilt both `ReplaceAuthority` data-to-sign values byte for byte. Each value has 139 bytes. Their SHA-256 hashes are `061189ec24f39b216bec4fe8c3571d0333b83a5ec60a16898f9497141176dd9f` for A→B and `5203357553d49198eab5fe068b2526f83ccdf5a39bc82484be22694d8d440339` for B→C. WASM verified each current authority signature and rejected the successor as its signer. The runtime rejected A and B as retired after the second rotation. Ledger admission rejected the retired B signature. A separate C-signed update with the stale counter 2 failed `ReplayCounterMismatch` in a local application, leaving the contract state unchanged.

The funded Rust test passed once on the loopback node. The WASM comparator passed against its retained raw public states. Both rotations have exact finalized receipts:

| Step | Transaction ID | Finalized block | Height | Contract state SHA-256 |
| --- | --- | --- | ---: | --- |
| A→B | `f6d81cdbc0a8dda3e13093f67937f127753658ae47da554a4fdc463d2e65641e` | `9f90c35622488ce53ea184ba55c2b9d3f8ea50dbd6f90f7149fce215296f5908` | 59383 | `42526b842f80c1f09900fcf9cc16345ad7137c657d8afd646a4715914969720d` |
| B→C | `88806ee5ba64ec0fb668c172d6456f5542c120041734b68a2610335bb6dd0e07` | `52d5b9a7ac7790e1e7d6a7b7e9078535b0a7dd7fad8da1fa255bd5c7456e5c3a` | 59386 | `6620a8dfaa1d7f05812719a3ce5716d2421e01e49ca04f03a874f4d88caff776` |

The exact source and fixture SHA-256 values are:

| File | SHA-256 |
| --- | --- |
| `runtime/src/localnet/verifier_key_maintenance_test.rs` | `d5ba0612636b3cee2e7790642367efc03b86bd4efb7949266915bcd54333fa8e` |
| `scripts/zkir/check-second-authority-rotation.mjs` | `0dacc8081db6069c5b0ff9672c9701827f0ad9bb22466186f5f5239a5eafc3b2` |
| `tests/native-second-authority-rotation-state-fixture.json` | `2c6e83baeb5199d284d5b4410b8d0b45d8c2d25f12408273b8a823fc6cedad3f` |

Compile the runtime test with Rust 1.100.0, `--no-default-features --features zkir-321,localnet`, and the shared Cargo cache. Set `NOCTIUM_AUTHORITY_STATE_NODE=http://127.0.0.1:19944`, `NOCTIUM_AUTHORITY_STATE_BUNDLES` to the pinned bundle directory, `NOCTIUM_AUTHORITY_STATE_PINS` to the two manifest hashes, and `NOCTIUM_AUTHORITY_STATE_PARAMETER_CACHE` to the verified public parameter cache. Run:

```sh
cargo test --locked --offline --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321,localnet --lib localnet::tests::verifier_key_maintenance::finalizes_authority_rotation_with_verifier_map -- --ignored --exact --nocapture
node scripts/zkir/check-second-authority-rotation.mjs tests/native-second-authority-rotation-state-fixture.json
python3 scripts/check-compact-capability-register.py
```

The retained JSON fixture contains the public receipt and serialized contract state at deployment, installation and both rotations. This is one development contract with a single-key Schnorr committee. General maintenance and full Compact SDK equivalence remain open.
