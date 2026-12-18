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
