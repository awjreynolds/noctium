# PrivateClaim K9 offline SDK proofs

The [Swift and Android report](private-claim-hosts-2026-12-18.json) records an offline development proof run for `PrivateClaim.claim` at K9 with `midnight-ledger-9-zkir-3.2.1`. Its SHA-256 is `9e50276f9a2820b986b5c8e4c39f5ff25ac40db8394d30689da2c472b51f7b10`. The run covers macOS arm64 Swift and an AOSP Android 35 ARM64 emulator. Each SDK proves against a fresh local deployment and self-verifies. No account is funded and no transaction is submitted.

The [four-host run](private-claim-hosts-all-2026-12-18.json) added Rust and
C++ on macOS arm64. All four SDKs used the same K9 manifest and proving
parameters. Each created a fresh deployment and returned a distinct public
intent digest. Each rejected the wrong secret. The altered plan and verifier
tests failed bundle identity checks before proof generation.

## Reproduce the report check

Run the following command from the repository root.

```sh
python3 tests/check-private-claim-hosts.py docs/development/private-claim-hosts-2026-12-18.json --mode both --android-aar-sha256 63b111f12e5fd68c33a92304f567ac063bcc4f88d71cec06f7ea361d600d0169 --sha256 9e50276f9a2820b986b5c8e4c39f5ff25ac40db8394d30689da2c472b51f7b10
python3 -B tests/check-private-claim-hosts.py docs/development/private-claim-hosts-all-2026-12-18.json --mode all --android-aar-sha256 63b111f12e5fd68c33a92304f567ac063bcc4f88d71cec06f7ea361d600d0169 --cpp-library-sha256 ef1cfa71713313f3fa25fc4d4df5852ce0c10d6eafe89a7450254f4a35e2d2c3 --sha256 6fcebf5e64fd12e75855998c9c132c8deca5a6d995f31f879af3aad9bd819fe0
```

The checker matches the reviewed record and artifact identities, checks the public report fields and exact host set, and pins the complete report bytes. It does not rerun the SDK proofs. For a fresh replay, the audited public raw evidence must be supplied with `--raw` to `scripts/proofs/replay-private-claim-hosts.py`. That command requires the existing offline dependency caches, macOS Swift toolchain, and Android ARM64 emulator setup. It stages only reviewed public bundle entries and synthetic inputs, verifies their hashes, then runs both native proof paths and the Rust state replay.

## Checks and limits

The Rust replay reproduces the retained deployment and predicted states from the audited receipt data. It checks 21 operations, five private inputs, 75 public transcript inputs and six outputs. It rejects altered secret, path, direction, root and nullifier inputs, refuses trailing state bytes, confirms state remains unchanged after rejection, and runs without invoking Node for the runtime checks. Altered bundle payloads are rejected by digest before proving.

Neither run compares statements across hosts, independently revalidates proofs, establishes new finality or approves a release. Each SDK verifies its own proof. The overall workflow also uses Node for fixture checks.

The reports above remain offline proof evidence. A separate [K9 receipt replay](private-claim-receipt-replay.md) checks fresh funded deployments and claims on disposable networks. The live Rust auditor checked the Swift and Android receipts in [the mobile report](private-claim-receipts-2026-12-18.json), and the Rust and C++ receipts in [the desktop report](private-claim-desktop-receipts-2026-12-18.json). A [fifth ledger](private-claim-rust-recovery-2026-12-18.json) exercised replacement of the Rust client after a lost submission reply. Four more [recovery runs](private-claim-receipt-replay.md#retained-development-evidence) verified one lost call reply per host. The auditor checked all 77 fields in each proof and matched the 75 public operation fields against the archived digest. These runs establish development-network inclusions and proofs under the pinned node assumptions. Cross-host statement equivalence and release approval remain open.

## Public K9 archive replay

The [Rust auditor](../../runtime/examples/sdk_private_claim_receipt_audit.rs)
checked the original public deployment and claim. The archive test pins
the deployment JSON by length and SHA-256, matches the receipts to the
native transactions, checks both state digests and verifies the K9 proof.
The original ledger supplied the finality records. This test submits no
new transaction.

Set `NOCTIUM_PUBLIC_PRIVATE_CLAIM_RAW` to the absolute path of the reviewed
public audit directory before running the archive test.

```sh
cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked --offline \
  --no-default-features --features localnet,zkir-321 \
  --example sdk_private_claim_receipt_audit archived_k9_proof_and_pinned_states -- --ignored
```

## Check the build inputs

Run `python3 -B scripts/proofs/private-claim-host-conformance.py` to check
the four-host report against the target and dependency locks. The source
and tree IDs in the audited fixture identify the original deployment.
They do not attest to the build of each SDK binary.

The checkout comparison lists each file separately. The Rust manifest
changed after the four-host run to declare additional examples, including
the two K9 examples and the PairWitness receipt auditor. The report keeps the original manifest digest. The
selected Ledger and ZKIR revisions in the lockfile are unchanged.
