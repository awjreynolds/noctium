# Independent reading of the stop record

## Requirements written before opening the records

From CLAIM.md and #21, #101 and #2701:

- Bind the accepted claim, source and checked theorem files, operation stop, and the exact 13,698-byte circuit digest. Identify the target release, the node's actual ledger release, the commits and the runs separately.
- Two distinct fresh contract addresses are needed. Each should show a finalized deployment and an installed operation/key readback before the first call. The expected verifier key must be derived from the exact circuit; the installed key must match it. The installed operation list must contain only stop and the maintenance authority must have no key.
- For both deployments, show the first state with fingerprint A, fingerprint B and stopped=false. Show which of the two distinct codes was used at each address without publishing the private codes, and establish that its fingerprint matches the relevant constructor input. The same starting state is needed for the comparison.
- For each finalized stop, associate a transaction, block and ordered receipt with the same address. The end state must have the same A and B and stopped=true. A successful stop answers true. The already-prepared second call must be rejected; a state observation after refusal must match the stopped state if the record is to support a native no-change assertion. A bad-code refusal is a separate observation; the accepted claim only promises source refusal semantics.
- Compare the public reads and instructions for both codes with the model and with each other for the same starting state. Two extra public call-binding values are excluded. Distinguish the four proof observations across two start states from the two local deployments.
- Record the hostile-value count and comparison-contract count separately and identify what was not searched. Record proof-checker results and their limits separately from live observation.
- A record can report readback, proof checking and finalization, but without the raw proof/receipt, independently trusted ledger or new execution it cannot establish those events, code knowledge, key derivation, future immutability or native correctness. Distinguish agreement in the recorded fields from an independently verified run.

## Result at 77191826

The record is internally consistent with the available files. This is not a new live run. [The reader](../../scripts/proofs/read-stop-record.py) never runs Lean, Rust, the network or the original record producer.

The two supplied files were verified against the issue and Drive manifest:

- `stop-trace.json`: 8,656 bytes, SHA-256 `b9f3d73d80fc656f906c1bf5f31e85c3300262af25d5988c50e68b323b1d5321`.
- `either-key-hostile.json`: 38,238 bytes, SHA-256 `76fc9485acf7f8861b8fda2411d9279392cd13cc3d0a2ced8549c7a4d1be74b3`.

The reader reconstructs the circuit from the Lean literal parts and their actual join order. It finds the accepted 13,698 bytes and SHA-256 `7a2d931e9de573c64bdc3362810933fc3baa8334b49feab2a2e64163624e96d2`. The accepted claim hash excludes the later note and its separating newline and matches `a24d105d57f3911038865d5208e9cdce879d2d1496f0d941ecfd049a33ecfbc0`. All eleven source/proof file digests and ten hostile test file digests agree with this checkout. The theorem declaration and retained second-checker record agree. The reported axioms match the allowed list, but this is not a new axiom scan.

### Verdict by accepted rule

| Rule | Independent reading |
| --- | --- |
| 1. Three cells, running initially and fingerprints unchanged | **Cannot be known from the live record.** Both deployment hashes equal the offline expected state hash. Both final hashes match each other and differ from the initial hash. The record does not decode the three cells, give their values or prove that only stopped changed. |
| 2. One action, either code, only when running, no sender check | **Agrees in part; cannot be known for the live run.** The operation is named EitherKey.stop, and the A and B records name distinct addresses and stops. The separate hostile record's two public test codes independently hash to the two distinct fingerprints of the same running state. The wrong-code and stopped cases are refused. The live record gives neither the installed operation list nor proof that each live call used the named code. Sender independence and universal admission cannot be inferred. |
| 3. Successful stop returns true, changes only flag, refuses second stop, refusal changes nothing | **Agrees in part; cannot be known for the remaining parts.** Two changed final state hashes agree; each secondStop reports StaleState/ReadMismatch/104. The record does not include a returned true, decoded state, after-refusal readback, or a receipt proving the rejected call was already prepared. The accepted refusal-no-change rule is source-only. |
| 4. Same public reads and writes | **Cannot be known from the live record.** The record has no public read or ledger instruction fields for either call and no transcript for four proofs in two start states. Equal final state hashes do not imply equal public observations. The two call-binding public values are excluded by the claim. |
| 5. Nobody can replace the installed contract, no key | **Cannot be known from the live record.** Both expected and observed stop verifier hashes equal each other, but the maintenance committee, threshold and counter are absent. The verifier key is not the maintenance key. No offline hash comparison establishes future ledger immutability. |

There is no contradiction among the checked circuit identities, counts, reported refusal labels and recorded hash relations. There is a gap between those relations and the statements that require actual state, receipt, key derivation or transcript evidence. Specifically, the deploy readbacks are recorded at heights 5 and 14, before calls at 8 and 17. Event and readback block hashes agree, the addresses and event identities are distinct, and all four observed verifier hashes match the expected verifier. Each recorded deployment reports separate refusal of a wrong A, B, flag or verifier expectation. No raw receipt or expected-state derivation appears here. The expected verifier hash can match the reports without having been derived from the proved file. #2722 separately reconstructs the state.

For hostile values, 114 wire entries report 5,312 changed cases and there are 17 named cases: 5,329 changed cases. Add five baseline situations and 8,145 comparison-contract cases for 13,479 total. The reported differences count is zero, matching the claim. The reader independently hashes the public sample codes, compares their two fingerprint limbs with the public inputs, and derives the five recorded accept/refuse answers from the accepted rule. It does not claim to independently reproduce the constraint tests or verify each hostile wire result. The separate hostile record is a digest-bound input, not the subject of this exhaustive live-record field inventory (#2724 reads it separately).

## Which run and commit?

- Accepted text names Noctium commit `612bbf56d` and the exact circuit digest.
- The trace and its live subsection name `710bd5913aa34cdb43e100f71f5b70b4addb7e31`. The hostile record names `82510c76853310790dcf2c8d2a1a72dd01b335c5`. Both records name the same circuit; the claim's exact-file identity is still right. GitHub commit lookups returned no commit found (HTTP 422) for these two identifiers. The shallow local history does not establish their order. The claim says earlier commits; the record does not independently establish that chronology. Neither run is newly qualified at this review base.
- The accepted text says a second proof checker accepted the proof of "this commit". The retained second-checker record names `399f2a7511b6aaf10a9ba1d949feb0eefbf75dee`. GitHub's read-only compare returned this commit 361 commits ahead of the full accepted commit `612bbf56d32bf1519568d7bd6678ebec8c1a4563`, zero behind. The record is for a different later revision. If "this commit" means the accepted SHA, that wording is stale; the recorded second-checker identity and declaration count agree with the repository record, not with an independently checked export from the accepted revision.
- Added by the orchestrator on 30 December 2026: both commits are in the history of the branch `next` since this reading. In that history `612bbf56d` comes before `82510c768`, and that comes before `710bd5913`. So the claim is the oldest, then the hostile values, then the live run.
- Target Ledger 10.1.0.0-rc.2 / ZKIR 4.0.0-rc.2 and node 3.0.0-beta.1 / Ledger 10.1.0.0-rc.0 agree with the release pins and the claim's stated version difference. Matching the pinned image does not show it actually ran. An rc.2 library comparison is not an rc.2 network run. No claim for a public network follows.

## Field coverage

Run from the repository root after both records are in docs/development:

```sh
python3 -B scripts/proofs/read-stop-record.py
python3 -B -m unittest tests/test_read_stop_record.py -v
```

The reader prints both complete lists, exact JSON paths and the ground for each. It checks each container's field inventory as well as its values; the root and all containers are counted. A field appearing in neither list is an error. A checked field is not a claim that the reported event occurred. For example, equality of a readback height and an event height is checked without checking the underlying block.

**Checked (108 paths, including objects and lists):** operation, files and each of the eleven file paths, circuit file/bytes/SHA-256, theorem statement/name/axiom list and three entries, second-checker report and all five fields, hostile report/reference/commit/hash/test-file paths and counts, target and node versions, assumptions and all eight entries, live record revision/profile/image/contract and circuit digests/size, expected object, both per-address event objects, readAtHeight/readAtBlock/verifierSha256 in each event, both first-state hashes, four expectation-refusal fields for each deployment, both secondStop strings and the claim file/hash. The root, live/stops object, per-address objects and other containers are checked for exact structure. The CLI prints each path separately.

**Not checkable (21 paths):** each item has type/format and relevant relational checks where possible, but its independent value cannot be established from these records:

| Path | Why |
| --- | --- |
| /commit | Historical revision, no independent run or full history. |
| /live/planSha256 | Plan bytes not in these two records. |
| /live/manifestSha256 | Bundle manifest absent. |
| /live/expected/verifierSha256 | No key derivation or raw verifier in these two records. |
| /live/expected/stateSha256 | No initial-state bytes or independent reconstruction. |
| /live/stops/A/address | Ledger data absent. |
| /live/stops/B/address | Ledger data absent. |
| /live/stops/A/deploy/height | Absolute height needs receipt. |
| /live/stops/A/deploy/block | Block needs ledger data. |
| /live/stops/A/deploy/transaction | Transaction needs receipt. |
| /live/stops/A/stop/height | Absolute height needs receipt. |
| /live/stops/A/stop/block | Block needs ledger data. |
| /live/stops/A/stop/transaction | Transaction needs receipt. |
| /live/stops/A/stop/stateSha256 | Final bytes absent, only pair equality checked. |
| /live/stops/B/deploy/height | Absolute height needs receipt. |
| /live/stops/B/deploy/block | Block needs ledger data. |
| /live/stops/B/deploy/transaction | Transaction needs receipt. |
| /live/stops/B/stop/height | Absolute height needs receipt. |
| /live/stops/B/stop/block | Block needs ledger data. |
| /live/stops/B/stop/transaction | Transaction needs receipt. |
| /live/stops/B/stop/stateSha256 | Final bytes absent, only pair equality checked. |

All 128 non-root paths were changed, removed and added individually; both lists also received an extra appended item. Of 386 generated faults, 378 were refused and eight changed values were accepted only at not-checkable paths. Every removal and addition was refused. Duplicate JSON keys were refused separately. Both files are mandatory, not skip conditions. A new execution with independently retained receipts, raw state/keys, code-fingerprint evidence and public transcripts is needed to fill the gaps. Structural checks cannot prove that the recorded run happened.
