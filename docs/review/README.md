# Review pack

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Start here for an outside security or specification review of Noctium. The pack supports issues [#23](https://github.com/awjreynolds/noctium/issues/23), [#102](https://github.com/awjreynolds/noctium/issues/102) and [#104](https://github.com/awjreynolds/noctium/issues/104). It prepares a review. No independent review has taken place, and nothing here approves a release or authorizes a public network deployment.

For a source walkthrough on the current tree, [follow a balance write](reading-path.md) and [inspect the measured review surface](registration-review.md). These pages do not refresh the evidence below.

The pack describes commit `28361bcceb9dd8cb9e77f92d4866898a8c89cb5b` of 20 December 2026. Some later results are also described, each marked with its own commit:

- The first [`burnFrom` equivalence](evidence-index.md#confidential-token), replayed at `5c4452d0`.
- The [later token equivalences](evidence-index.md#later-token-equivalences) for every entrypoint except `mint`: `approve` at `53627e56`, `transfer` at `ca763462`, `registerWithKey`, `sweep` and `transferFrom` at `f0cb7996`, and the other ten at `bf95fcd6`. These ten include second theorems for `burn` and `burnFrom`.
- The [Jubjub coordinate controls](specification-questions.md#1-jubjub-coordinate-admission) for ZKIR 4.0.0-rc.2.

The [bundle review command](runbook.md#6-review-one-operation-from-a-bundle) and the operation sequences and revision comparison in runbook section 7 were also added later. Other later work is not described.

| Read | To find |
| --- | --- |
| 1. [Scope](scope.md) | The commit, profiles, files, operations and claims offered, and the exclusions |
| 2. [Threat model](threat-model.md) | Assets, adversaries, trust boundaries and assumptions |
| 3. [Runbook](runbook.md) | Ordered checks, with which were run while preparing this pack |
| 4. [Specification questions](specification-questions.md) | Decisions the proofs cannot make for the reviewer |
| 5. [Evidence index](evidence-index.md) | Each claim's theorem, artifact, receipt and revision |
| 6. [Findings template](findings-template.md) | How to record findings and re-review |

[SECURITY.md](../../SECURITY.md) gives the private reporting route. Report a suspected vulnerability there, not in a public issue or in these files.

## Known gaps

- **No independent review.** The retained [SDK policy reviews](../development/sdk-policy-reviews.json) were performed by coding agents working on the project. The [scalar policy review](../development/sdk-scalar-policy-review.json) is signed for its Ledger 10 development scope. The separate scalar run review is not signed. Both records set `releaseApproved` to false.
- **24 strict SDK findings.** Policy review, processor, host and deployment are open for each of the six [SDK operations](scope.md#operations-with-evidence). The report adds one finding for each part or run of the [ScalarWitness review](../development/sdk-operation-coverage.md#the-two-parts-of-the-scalarwitness-review) that is not signed.
- **18 strict Foundation findings.** `PrivateClaim.claim` and `BoundedScalars.apply` each have nine. The [runbook](runbook.md#strict-policy-reports) lists the categories.
- **No independent second builder.** A macOS machine and a hosted Linux runner [agree on one SDK operation](../development/sdk-scalar-builders.md), after the pack commit. Both ran on Ledger 9, and Ledger 10 needs new evidence. One owner ran both. The [cold replay](../development/bounded-scalars-cold-proof-replay.md) used two operating systems on one physical host.
- **Native proofs missing at the pack commit.** `registerWithKey`, `sweep` and `transferFrom` had no Lean theorem connecting their source to the emitted circuit and ledger plan. `transfer` and `approve` had only source theorems. `_move`, `clearMemos` and every read except `totalSupply` had no operation theorem. The [later token equivalences](evidence-index.md#later-token-equivalences) list the commit that added each one. All sixteen entrypoints now have one in both directions, listed in the [entrypoint status](../development/confidential-token.md#entrypoint-status). `mint` needs more premises than the others. Zero-knowledge proofs for all sixteen entrypoints in one localnet scenario need evidence on Ledger 10.
- **The `burnFrom` operand map was written by hand.** At the pack commit the proof ran only from source to native. [`iff_source`](../../proofs/ConfidentialTokenBurnFromExact.lean), added at `9542a618` and replayed at `5c4452d0`, covers both directions. Its statement includes a hand-written map from circuit wires to plan operands. The map is checked, not derived from the artifacts. A second [`iff_source`](../../proofs/ConfidentialTokenBurnFromNative.lean), added at `bf95fcd6`, relates the same call without that map, and needs one curve coordinate law.
- **No physical-device evidence.** Mobile results come from an iOS simulator and an Android emulator. The [host table](../designs/architecture.md) records them.
- **Most ledger evidence is historical.** Retained receipts come from earlier revisions. The [evidence index](evidence-index.md) names each one.

## Refresh the pack

The commit will move. Before handing the pack to a reviewer:

1. Choose and freeze a commit. Replace the commit in this file and in [scope.md](scope.md#revision).
2. Recompute every digest in [scope.md](scope.md) with `shasum -a 256`, and compare the operation sources with `git diff <old> <new> -- <file>`.
3. Rerun the offline checks in the [runbook](runbook.md) and replace the recorded results. Mark a step "not run" if it was not rerun.
4. Open each theorem and record in the [evidence index](evidence-index.md). Update its statement and revision, and move superseded evidence to historical.
5. Update the known gaps above from the strict reports, not from memory.
6. Have the owner approve the operation set and claims before review begins.

A changed source, policy, observer, profile or emitted artifact invalidates any review conclusion tied to the earlier version.
