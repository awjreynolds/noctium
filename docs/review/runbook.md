# Reproduction runbook

Run steps in order from the repository root. "Run" means the pack's author, a coding agent, ran the step at `28361bcceb9dd8cb9e77f92d4866898a8c89cb5b` on 22 December 2026 using macOS ARM64, Python 3.15.1 and Node 24.14.1. These results are not independent. A reviewer should repeat them in a separate environment and record the results in the [review record](findings-template.md#review-record).

## Prerequisites

| Checks | Requirements |
| --- | --- |
| Offline records | Full Git history, Python 3.11 or later, Node 24 |
| Lean proofs | Lean 4.35.0 and `leanexport`, as described in [proof registration](../development/proof-registration.md) |
| Native checks | Rust 1.100.0, a C toolchain, locked Cargo dependencies and the [native ZKIR toolchain](../development/native-toolchain.md) |
| Proof generation | Public parameter files with separately trusted digests |
| Ledger runs | Docker with the pinned images from the [localnet guide](../../scripts/localnet10/README.md) |

Python uses `-B` to avoid cache files. A shallow clone fails checks that read historical commits.

Obtain expected digests from the owner through a separate authenticated channel for a release review. The digests in this repository detect accidental changes, but someone able to replace both a record and its digest can defeat that check.

## 1. Identify the source

**Run. Passed in under 2 seconds.**

```sh
git rev-parse HEAD
shasum -a 256 profiles/midnight-ledger-9-zkir-3.2.1-target.json
python3 -B scripts/check-branding.py
```

Compare the commit, profile and operation source digests with [scope](scope.md). The branding script checks tracked files for retired project names. It is not a security check.

## 2. Check private-claim records

**Run. Passed in under 1 second in total.**

```sh
python3 -B tests/check-private-claim-current.py
python3 -B tests/check-private-claim-restored.py
python3 -B tests/test_private_claim_ledger_review.py
bash tests/check-private-claim-retained-receipts.sh
```

Expected results:

- 14 changed current records and 18 changed restored records reject.
- Restored audits report heights 60, 81 and 102.
- Ten ledger-review tests pass.
- The receipt check reports nine addresses, 18 receipts and suffix digest `3def0c27b32f5ccf9273048b8a657233d938f1974fbad462063f7f2547e2cd68`. It reports `proofsReverified` as false.

## 3. Check mint records

**Run. Passed in about 2 seconds in total.**

```sh
python3 -B scripts/proofs/check-funded-mint-evidence-join.py
python3 -B scripts/proofs/check-confidential-token-mint-case.py
python3 -B scripts/proofs/check-funded-mint-settled-release.py \
  docs/development/mint-settled-release-public.txt \
  --sha256 276cdae6d008919aadb2cb57f756c76f0b338dbfbc76eba2a15ee52aac220112
```

The case checker reads 80 files. Expect status `pending_exact_head_replay`, `sameHeadConformance` false and `releaseApproved` false. Exit code 0 means the records agree with each other. It does not mean the current commit has a complete mint replay.

## 4. Check escrow records

**Run. Passed in under 1 second.**

```sh
python3 -B tests/test_linked_escrow_sequence.py
python3 -B tests/test_escrow_linked_policy_diff.py
```

These tests check the programs that read the escrow records. They verify no proof and
query no ledger.

## 5. Check SDK and maintenance records

**Run. Passed in about 2 seconds, plus package installation.**

```sh
python3 -B -m unittest discover -s tests -p test_sdk_policy_reviews.py
python3 -B tests/test_sdk_initializer_finality.py
python3 -B tests/test_sdk_inspection_finality.py
for mode in check check-recovery check-node-recovery check-installed-recovery; do
  python3 -B scripts/proofs/replay-staged-upgrade.py "--$mode"
done
python3 -B tests/test_staged_upgrade.py
npm ci --prefix scripts/zkir --ignore-scripts
for record in docs/development/sdk-staged-upgrade*.json; do
  node scripts/zkir/check-staged-upgrade.mjs "$record"
done
python3 -B scripts/proofs/replay-layout-migration.py --check
python3 -B tests/test_layout_migration.py
node scripts/zkir/check-layout-migration.mjs docs/development/sdk-layout-migration.json
```

`npm ci` downloads two locked packages. The other commands work offline.

| Record | Expected SHA-256 |
| --- | --- |
| Browser inspection | `964e0d2432d216ae3b1d8a30db2f992b9c02bdeaa57071635770420da304a9a8` |
| Node maintenance recovery | `eb849c48ed86b7bd29a03550050041b2d9c6d19a7d38b5e27d55357e50b72a92` |
| Layout migration | `67c20c718393d489b3a7e5797de8bb9d9f7a3867cf942de8e7e0478d69df8e8f` |

The policy-review test checks record consistency. Its five passing cases do not supply an independent review.

## 6. Review one operation from a bundle

**Run after the pack commit by its author. `review` took 70 seconds for the claim and 4 minutes for the mint, on macOS ARM64 without network access.**

One command reviews the public evidence for one operation. It covers the private
claim and the confidential token mint.

```sh
python3 -B scripts/proofs/review-operation.py pack claim build/claim-bundle
python3 -B scripts/proofs/review-operation.py review claim build/claim-bundle
```

The owner runs `pack`. It compiles the operation and copies three kinds of
public file: the policy record, the emitted artifacts and the deployment record.
The reviewer runs `review` in their own checkout of the same commit. `review`
needs no network after one `lake build`, and a full Git history for the mint.
On macOS, run it without network access to confirm that:

```sh
sandbox-exec -p '(version 1)(allow default)(deny network*)' \
  python3 -B scripts/proofs/review-operation.py review claim build/claim-bundle
```

For each exported theorem the report prints:

- its file, line, statement, statement digest and axioms;
- whether it covers the Lean source or the model of the compiled program;
- the ZKIR and Impact digests of the compiled operation;
- the deployment evidence, or that it is missing.

The report then lists the admitted inputs, exclusions, assumptions, open
questions and checks which it did not run.

`review` recompiles the sources and proofs, compares every digest with the policy
record, and replays the theorems in an empty Lean kernel. It fails on:

| Problem | Message starts with |
| --- | --- |
| A theorem statement or other policy field was altered | `behavioural_statement_changed` or `record_source_changed` |
| The deployment record covers other artifacts | `stale receipt` |
| The deployment record was edited | `deployment.json fails its evidence check` |
| An artifact was replaced | the file name |
| The bundle holds anything outside the public set | the number of unexpected files |

A refused file's contents are never printed. The bundle can omit
`deployment.json`, and the report then says that deployment evidence is missing.

Both policy records are unapproved candidates. The deployment records come from
a development network. A pass does not approve either operation.

## 7. Compare sequences and revisions

**Added after the pack commit. Run by its author on macOS ARM64, not by a reviewer.**

```sh
python3 -B tests/test_operation_sequences.py
python3 -B tests/operation-sequences/sequences.py
python3 -B scripts/proofs/compare-policy-revisions.py BEFORE AFTER
```

The second command runs fixed calls for the claim, the token mint and the
escrow pair through the Lean source and the native checker. It then repeats them
with edited contracts and compares each reduced failure with the retained copy.
The third lists policy, premise, observer, coverage, statement and artifact
changes between two commits, with the operations whose earlier approval no
longer applies. The [sequence guide](../../tests/operation-sequences/README.md)
explains the result classes and limits.

## Strict policy reports

**Run with cached reports. The strict policies failed as expected.**

The input reports are not in Git and were not regenerated for this pack. The owner must supply them with trusted digests, or the reviewer must generate them. The [proof profile guide](../development/proof-profiles.md#generate-reports) gives the build commands.

Set `private_report`, `bounded_report` and `sdk_report` to those directories. Start with an empty output directory in `results`.

```sh
for policy in source-v1 strict-v1; do
  python3 -B scripts/proofs/review-foundation-records.py --policy "$policy" \
    --record "PrivateClaim.claim=$private_report" \
    --record "BoundedScalars.apply=$bounded_report" \
    --private-claim-ledger-record docs/development/private-claim-ledger-review-2026-12-18.json \
    --private-claim-ledger-sha256 099c7b0d32636b918cc5c17fbdbffedcf2687bb03291555d4013c264e419e781 \
    > "$results/foundation-$policy.json"
  echo "$policy: $?"
done
for policy in sdk-development-v1 sdk-strict-v1; do
  python3 -B scripts/proofs/sdk-operation-coverage.py --policy "$policy" "$sdk_report" \
    > "$results/$policy.json"
  echo "$policy: $?"
done
```

| Policy | Expected exit | Findings |
| --- | ---: | --- |
| `source-v1` | 0 | None within its limited source policy |
| `strict-v1` | 1 | 18. For each operation: `elaboration`, `native-soundness`, `native-completeness`, `abi-witness`, `deployed-identity`, `foundation/source-elaboration`, `native-semantics`, `deployment-identity`, `independent-review` |
| `sdk-development-v1` | 0 | None within its development policy |
| `sdk-strict-v1` | 1 | 24. Policy review, processor, host and deployment for each of six operations |

A finding may remain open where a related theorem exists, because the report has not accepted that evidence for the required role.

## Checks that did not pass

| Command | Result on this commit |
| --- | --- |
| `python3 -B scripts/check-native-220.py` | **Run. Failed.** Reports "matrix or native target changed". The pinned matrix digest differs from the current [capability matrix](../compatibility/compact-feature-matrix.json). Later revisions fail with `stale evidence` instead. [Current state](../compatibility/native-220.md#scope-and-evidence). |
| `python3 -B sdk/typescript/test/test_replay_graph.py` | **Run. One error in nine tests.** The local TypeScript compiler was not installed. This gives no result on the evidence. |

## Heavier checks

None of these was run for this pack.

| Order | Check | Recorded time | Expected result |
| ---: | --- | --- | --- |
| 6 | [BoundedScalars profile](../development/proof-profiles.md#verified-boundedscalars-snapshot) | 448 s serial or 210 s parallel, on a 48 GiB Mac. Cache effects are included. | Four historical output digests are in the guide |
| 7 | [Mint proof and artifact checks](../development/mint-proof.md#offline-verification) | Not recorded there | Emitted digests in the next table. The verifier rejects changed public fields. |
| 8 | [Jubjub point controls](../development/mint-proof.md#jubjub-points) and [coordinate admission](../development/mint-proof.md#coordinate-admission), the second at `4c976bee` for ZKIR 4.0.0-rc.2 | Not recorded | Six admission tests pass and match the [coordinate table](../development/mint-proof.md#coordinate-admission) |
| 9 | [Clean ScalarWitness build](../development/sdk-clean-build.md) | See the guide's stage table | Matches the reviewed edition, using about 2 GiB |
| 10 | [Linux SDK qualification](../development/typescript-sdk-replay.md#linux-qualification-results) | Retained runs took 2 h 1 min 34 s and 1 h 29 min 28 s | `ScalarWitness.claim` only |
| 11 | [Clean mint localnet replay](../development/mint-proof.md#clean-local-network-replay) and [escrow replay](../development/eligibility-escrow.md#atomic-pair-evidence) | Not recorded as a full duration here | New finalized receipts for the frozen commit |

The [mint case record](../development/confidential-token-mint-case.json) and [native test](../../scripts/proofs/native/mint.rs) pin these emitted artifacts:

| Artifact | SHA-256 |
| --- | --- |
| Impact plan | `665f043814838dcfcbb6d2b9092c28618745745a5d45f3052252346cedf1c0b0` |
| ZKIR | `b4d9c814a7ba02e90d2ae05a8b6617f16b16be9f158e4999c4e0f3a48e2a153e` |
| Witness plan | `ff211cb8d3b674e734e0c33c64c5279181b957cbef76457ec29810136aafdddd` |
| Host control | `1368771e764e41629e54739a1d62f3f3da5eba996baef68cd9ae5370faf49052` |

Do not use a public network. Localnet identities are public test data.

## Reviewer-only checks

These need a person outside the implementation team and have not been performed:

1. Build the frozen commit on separate hardware and compare artifact digests.
2. Replay rollback, malformed interface and profile migration cases for [issue #102](https://github.com/awjreynolds/noctium/issues/102).
3. Change a policy and observer, then confirm with the [revision comparison](#7-compare-sequences-and-revisions) that the earlier approval cannot be reused for [issue #104](https://github.com/awjreynolds/noctium/issues/104).
4. Answer the [specification questions](specification-questions.md).
