# Review pack

Start here for an outside security or specification review of Noctium. The pack supports issues [#23](https://github.com/awjreynolds/noctium/issues/23), [#102](https://github.com/awjreynolds/noctium/issues/102) and [#104](https://github.com/awjreynolds/noctium/issues/104). It prepares a review. No independent review has taken place, and nothing here approves a release or authorizes a public network deployment.

The pack describes commit `28361bcceb9dd8cb9e77f92d4866898a8c89cb5b` of 20 December 2026. Four later results are described and marked with their own commits: the [`burnFrom` equivalence](evidence-index.md#confidential-token) at `5c4452d0`, the [`approve` and `transfer` equivalences](evidence-index.md#confidential-token) at `e136c24b`, the [`registerWithKey`, `sweep` and `transferFrom` equivalences](evidence-index.md#confidential-token) at `f0cb7996` and the [Jubjub coordinate controls](specification-questions.md#1-jubjub-coordinate-admission) at `430913a5`. The [bundle review command](runbook.md#6-review-one-operation-from-a-bundle) was also added later. Other later work is not described.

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

- **No independent review.** The retained [SDK policy reviews](../development/sdk-policy-reviews.json) and [scalar policy review](../development/sdk-scalar-policy-review.json) were performed by coding agents working on the project. Both records set `releaseApproved` to false.
- **24 strict SDK findings.** Policy review, processor, host and deployment are open for each of the six [SDK operations](scope.md#operations-with-evidence).
- **18 strict Foundation findings.** `PrivateClaim.claim` and `BoundedScalars.apply` each have nine. The [runbook](runbook.md#strict-policy-reports) lists the categories.
- **No independent second builder.** A macOS machine and a hosted Linux runner [agree on one SDK operation](../development/sdk-scalar-builders.md), after the pack commit. One owner ran both. The [cold replay](../development/bounded-scalars-cold-proof-replay.md) used two operating systems on one physical host.
- **Native proofs missing at the pack commit.** `registerWithKey`, `sweep` and `transferFrom` had no Lean theorem connecting their source to the emitted circuit and ledger plan. `transfer` and `approve` had only source theorems. The equivalences for `transfer` and `approve` were added at `e136c24b` and the other three at `f0cb7996`. `_move` and `clearMemos` still have none. A [localnet scenario](../../tests/confidential-token-localnet-evidence.json) from November did run zero-knowledge proofs for all sixteen entrypoints. Those runs are historical examples and do not replace the theorems.
- **The `burnFrom` operand map is written by hand.** At the pack commit the proof ran only from source to native. [`iff_source`](../../proofs/ConfidentialTokenBurnFromExact.lean), added at `5c4452d0`, covers both directions. Its statement includes a hand-written map from circuit wires to plan operands. The map is checked, not derived from the artifacts.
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
