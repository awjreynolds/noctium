# Eligibility escrow pilot

The [source contract](../../examples/EligibilityEscrow.lean) holds one grant in four cells. A private credential must hash with the public beneficiary under domain 17 to the stored eligibility tag. A successful `release` moves the entire locked UInt64 amount to one public credit and records the payee. A second release fails because the locked cell becomes zero.

The [Lean proof](../../proofs/EligibilityEscrow.lean) covers the actual source entrypoint. `release_iff` characterizes successful execution for any canonical input and any supplied Poseidon oracle, including oracle failure. `release_once` proves the credit, frame and replay property. The kernel checks wrong credential, wrong registration and insufficient funding examples. These statements assume the supplied hash oracle and a canonical four-cell initial state. They do not assert collision resistance or transfer funds outside this contract.

Run the source and native checks from the repository root with the pinned Lean and Rust toolchains.

```sh
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Semantics
mkdir -p .lake/build/lib/lean/examples .lake/build/lib/lean/proofs build/experiments
lake env lean -o .lake/build/lib/lean/examples/EligibilityEscrow.olean examples/EligibilityEscrow.lean
lake env lean -o .lake/build/lib/lean/proofs/EligibilityEscrow.olean proofs/EligibilityEscrow.lean
artifacts=$(mktemp -d "$PWD/build/experiments/eligibility-escrow.XXXXXX")
lake env lean --run NoctiumMain.lean compile examples/EligibilityEscrow.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$artifacts"
NOCTIUM_ELIGIBILITY_ESCROW_DIR="$artifacts" cargo +1.100.0 test \
  --manifest-path runtime/Cargo.toml --offline --locked --no-default-features \
  --features zkir-321 --test eligibility_escrow -- --ignored --exact
```

The [native test](../../runtime/tests/eligibility_escrow.rs) checks the emitted ZKIR and Impact state transition. It rejects a wrong credential, changed beneficiary, wrong registration, existing credit, empty escrow, replay and altered public credit.

Run `bash scripts/proofs/replay-eligibility-escrow-proof.sh` for a fresh offline K8 proof. The [proof test](../../runtime/tests/eligibility_escrow_proof.rs) pins the circuit and official SRS bytes, verifies the native proof for a credit of 42, and rejects a changed public credit and a verifier key for an altered hash domain. The operation has no deployed verifier or finalized receipt. Independent authors and reviewers are still needed for the roadmap acceptance gate.

## Two-contract composition

The [registry and vault source](../../examples/EligibilityEscrowComposition.lean) separates private eligibility authorization from the public escrow credit. `EligibilityRegistry.authorize` verifies the credential and marks its record used. `EscrowVault.release` reads the registry address and claims that authorization before it writes the credit. The [Lean proof](../../proofs/EligibilityEscrowComposition.lean) checks the actual effect order and selector, proves that the ordinary single-contract evaluator cannot execute the vault operation alone, and rejects a changed registry address at the evaluated-claim boundary.

The same proof contains a source composition pilot for two stateful attempts. `composed` runs the actual registry entrypoint, vault circuit, registry-cell read and vault effects after the claim under one explicit admission rule for the pilot request. It commits both owner states only on success. The first attempt sets `used` and credits 42; replay refuses and retains both post-states. `droppedCredit` removes the actual credited write from the source effect list. A typed observer reads the public UInt64 `credited` cell as 42 for the source operation and 0 for the mutation at the first accepted step. The one-request prefix is the reduced public counterexample. The admission rule assumes the registry operation sits at the fixed pilot address and compares the evaluated claim with that request. General claim authentication, a source-to-native sequence bridge and independent policy review remain open.

Run `bash scripts/proofs/replay-eligibility-escrow-composition.sh` for fresh compiler output and the [native assembly check](../../runtime/tests/eligibility_escrow_composition.rs). The test checks both exact first post-states and one parent-child intent. Each operation rejects a second check from its first post-state; a second pair built from those replay executions is rejected, so no second checked intent is adopted. The replay also compiles a source copy with only `write credited := funded` removed. Its separately pinned ZKIR and Impact files assemble a first pair with public credit 0. The one-request prefix distinguishes the policies in source and native checks. Changed target, committed tag, selector, opening and missing child reject. This local assembly check stops before cryptographic proof or ledger submission. The changed source copy has no funded receipt.

Run `bash scripts/proofs/replay-eligibility-escrow-proof-pair.sh` for an unfunded [two-proof check](../../runtime/tests/eligibility_escrow_proof_pair.rs). The test pins both emitted relations and official K8/K9 parameters, attaches a registry proof and a vault proof to one checked intent, and verifies each in its own slot. Swapped proof slots and a changed intent commitment reject. Both keys and proofs come from one local process.

The [funded localnet test](../../runtime/tests/eligibility_escrow_funded.rs) uses separate registry and vault proof-owner processes and one frozen draft. Run `python3 -B scripts/proofs/replay-eligibility-escrow-funded.py` with the pinned local toolchain and disposable development node images. The test deploys both operations with their pinned verifier keys, rejects crossed proof slots, finalizes one shared intent and compares both complete tagged post-states. The public [receipt report](eligibility-escrow-funded-receipt.json) records the exact operation, parameter, runtime, transaction and state digests for the 2026-12-13 synthetic run. At inclusion height 11, the registry is used and the vault has zero locked, 42 credited and payee 7. The node and relay were removed after the run. Independent builders, external authors, public-network deployment and release review remain open.

On 2026-12-14, the funded replay also sent each proof owner the actual finalized state bytes from the receipt. Each owner matched those bytes to the current finalized node state, then prepared the same operation and inputs against its post-state. The native checker rejected both replays before another proof or submission. The test re-read both finalized contract states afterward and confirmed the bytes were unchanged. The existing crossed-proof-slot control rejected the reversed proof order before finalization. The call finalized at height 17 on the synthetic development network. The focused funded test and independent receipt audit each passed. The sanitized local record is `build/experiments/105-replay/summary.json`, SHA-256 `ec1e0af8370a1e346de07cbbcbb66898734e133d9f9dc9c557309a8fd87ad44d`. This closes the local funded replay rejection check, while independent builders and external reviewers remain open for #105.
