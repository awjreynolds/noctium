# Big Bang 12 staged upgrade recovery

Local work starts from Big Bang 11 at `6a3918eb`. The branch has no
hosted qualification or production deployment.

The [funded development run](sdk-staged-upgrade-recovery.json) records
deployment, the original call, verifier replacement, the successor call
and locking at one address. The state reader from
`@midnight-ntwrk/ledger-v9` 1.0.2 decoded all five receipts. The saved
value changed from 0 to 14, stayed at 14 through replacement, then reached
15 and stayed there through locking.

## Restart boundaries

For both maintenance actions, the submitting child exited with code 42
after broadcast and before returning the acknowledgement. The parent dropped
the operation handle and deployment target before submission. After the
exit, the parent rebuilt a target from the verified bundles,
constructor and original public key. Its initial address had to differ from
the deployed address. The parent then restored the deployed address from
the committed deployment journal. Both recovery entries identify the same deployment
transaction. The parent checked the maintenance journal at `Submitted`
against the retained immutable digest and signed bytes, then observed
finality without submitting again.

The parent dropped the runtime and journal handle before the private
compare-and-swap. The public Rust method `recover_maintenance_client`
requires the attempt ID and the canonical transaction ID. The client
reloaded at `AwaitingCas` and rejected an immediate commit before any
external write. It then reobserved the original inclusion and committed revision
`r1`. A final reload at `Committed` reproduced the receipt and left the
journal bytes and revision unchanged. A separate node connection checked
all five inclusions and found exactly two maintenance actions at this address
over the scanned blocks.

The process exit covers the submitting child. Later restarts reopen durable
state within the parent process. The parent still holds the owner key,
funding context and original transaction for comparison. Full application reconstruction,
schema
migration, TypeScript maintenance and browser qualification remain open.

## Reproduce the checks

Use the [staged upgrade prerequisites](staged-verifier-upgrade.md#check-the-retained-record).
The offline commands check the pinned report and decoded contract states.
They do not repeat the process interruption or query the ledger.

```sh
python3 -B scripts/proofs/replay-staged-upgrade.py --check-recovery
python3 -B tests/test_staged_upgrade.py
node scripts/zkir/check-staged-upgrade.mjs docs/development/sdk-staged-upgrade-recovery.json
```

After [building the verifier bundles](staged-verifier-upgrade.md#reproduce-on-a-fresh-development-ledger),
run the recovery variant with the same bundle directory on a fresh ledger.

```sh
python3 -B scripts/proofs/replay-staged-upgrade.py --live-recovery "$work/bundles" > "$work/recovery.json"
node scripts/zkir/check-staged-upgrade.mjs "$work/recovery.json"
```


## Regression checks

The confidential-token example now requests a fresh observation when a
reloaded `AwaitingCas` or `Committed` status lacks a receipt. The example
stops polling at its existing deadline and preserves the attempt for recovery.

| Deliberate bug | Test detecting the change |
| --- | --- |
| Accept a call or deployment as maintenance | `maintenance_recovery_requires_a_canonical_id_and_maintenance_event` |
| Check only the ID length | `maintenance_recovery_requires_a_canonical_id_and_maintenance_event` |
| Accept the ID of a different signed update | `insert_and_remove_one_authenticated_ir` |
| Accept extra maintenance after the expected pair | `rejects_extra_maintenance_inclusion` |
| Allow a staged successor missing its sibling operation | `post_call_replacement_preserves_storage_and_accepts_successor` |
| Commit before observing after reload | `recovered_awaiting_cas_observes_before_commit` |
| Retry beyond the deadline | `missing_receipt_stops_at_the_observation_deadline` |
| Accept booleans as counts or unexpected report fields, tested separately | `test_recovery_rejects_wrong_phase_retries_and_unexpected_fields` |
| Trust the reported maintenance ID or skip the lock, tested separately | `test_maintenance_recovery_requires_both_matching_attempts` |
| Allow an out-of-range saved cell after locking | `post_call_replacement_preserves_storage_and_accepts_successor` |
| Accept the wrong deployment ID | `test_recovery_rejects_wrong_phase_retries_and_unexpected_fields` |
| Skip the digest check | `test_recovery_pin_rejects_reformatted_report` |
| Misspell the signed maintenance test filter | Smoke workflow expected eight passing tests and rejected seven |

All 15 changes failed their expected checks when introduced individually.
The restored code passed 214 Rust library tests, three selected K6
maintenance tests, three confidential-token example tests, 15 receipt
tests and five bundle tests. The library run skipped 112 opt-in tests.
The funded run and selected K6 tests ran separately.
