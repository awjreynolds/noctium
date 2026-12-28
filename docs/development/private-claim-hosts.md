# PrivateClaim K9 offline SDK proofs

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

[SDK host conformance](host-conformance.md) covers a different operation.

`PrivateClaim.claim` proves offline on each SDK host. Each SDK proves against a fresh local deployment and self-verifies. No account is funded and no transaction is submitted.

The [four-host run](private-claim-hosts-all-2026-12-26.json) covers Rust, C++
and Swift on macOS arm64 and an Android 35 ARM64 emulator. All four SDKs used the same K9 manifest and proving
parameters. Each created a fresh deployment and returned a distinct public
intent digest. Each rejected the wrong secret. The altered plan and verifier
tests failed bundle identity checks before proof generation.

## Reproduce the report check

Run the following command from the repository root.

```sh
python3 -B tests/check-private-claim-hosts.py docs/development/private-claim-hosts-all-2026-12-26.json --mode all --android-aar-sha256 e720e76c29650821ccd8d7c669edcd95aefda6f52ed6bd34450b060daf0018e5 --cpp-library-sha256 d2edd21b90236f30ed8ea42d5f2aab086c75cb82341f578822e45fa6069f93ce --sha256 1acb184d2a938ee383b9c5a7829dd00248c3e7932ccf5567bf4af4cdbb3da895
```

The checker matches the reviewed record and artifact identities, checks the public report fields and exact host set, and pins the complete report bytes. It does not rerun the SDK proofs. For a fresh replay, the audited public raw evidence must be supplied with `--raw` to `scripts/proofs/replay-private-claim-hosts.py`. That command requires the existing offline dependency caches, macOS Swift toolchain, and Android ARM64 emulator setup. It stages only reviewed public bundle entries and synthetic inputs, verifies their hashes, then runs both native proof paths and the Rust state replay.

## Checks and limits

The Rust replay reproduces the retained deployment and predicted states from the audited receipt data. It checks 21 operations, five private inputs, 75 public transcript inputs and six outputs. It rejects altered secret, path, direction, root and nullifier inputs, refuses trailing state bytes, confirms state remains unchanged after rejection, and runs without invoking Node for the runtime checks. Altered bundle payloads are rejected by digest before proving.

Neither run compares statements across hosts, independently revalidates proofs, establishes new finality or approves a release. Each SDK verifies its own proof. The overall workflow also uses Node for fixture checks.

The reports above remain offline proof evidence. A separate [K9 receipt replay](private-claim-receipt-replay.md) checks fresh funded deployments and claims on disposable networks. The live Rust auditor checked the Swift and Android receipts in [the mobile report](private-claim-receipts-2026-12-26.json), and the Rust and C++ receipts in [the desktop report](private-claim-desktop-receipts-2026-12-26.json). A [fifth ledger](private-claim-rust-recovery-2026-12-26.json) exercised replacement of the Rust client after a lost submission reply. Four more [recovery runs](private-claim-receipt-replay.md#retained-development-evidence) verified one lost call reply per host. The auditor checked all 77 fields in each proof and matched the 75 public operation fields against the archived digest. These runs establish development-network inclusions and proofs under the pinned node assumptions. They need evidence on Ledger 10. Cross-host statement equivalence and release approval remain open.

## Public K9 archive replay

The [Rust auditor](../../runtime/examples/sdk_private_claim_receipt_audit.rs)
checked the original public deployment and claim. The archive test pins
the deployment JSON by length and SHA-256, matches the receipts to the
native transactions, checks both state digests and verifies the K9 proof.
The original ledger supplied the finality records. This test submits no
new transaction.

The archive test reproduced the Ledger 10 deployment and claim.

## Check the build inputs

Run `python3 -B scripts/proofs/private-claim-host-conformance.py` to check
the four-host report against the target and dependency locks. The source
and tree IDs in the audited fixture identify the original deployment.
They do not attest to the build of each SDK binary.

The checkout comparison lists each file separately. The target profile and Node lockfile match the four-host run's pins. The current Rust manifest and Cargo lockfile differ from its recorded pins, so this checkout comparison does not confirm those two inputs for the historical run. The report does not attest to the build of each SDK binary.
