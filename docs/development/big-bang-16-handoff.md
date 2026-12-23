# Big Bang 16 token calls, layout migration and outside exercises

Building on [Big Bang 14](big-bang-14-handoff.md), this batch proves three more
token calls down to their emitted bytes and moves a deployed contract's data to a
new layout. It also records the archived Counter and BBoard applications and
prepares the exercises that outside engineers need.

## Not done

- Layout migration covers scalar cells and the Rust host only. Node, browser and
  mobile hosts do not have it. The contract is unusable between the upgrade and
  the migration. A host that lost a race with another caller resumes from the
  finalized state. An upgrade that races a version 1 call, and two callers in one
  block, ran only on an in-memory ledger.
- If someone merges an ordinary call into their own transaction, the ordinary
  single and paired callers keep reporting it as pending. They do not commit its
  private state. Only the migration host detects this case.
- Counter and BBoard ran in the Ledger 8 simulator. There was no Ledger 9
  deployment, proof or browser start. Their hosted workflow has not run when this
  text was written.
- No outside engineer has done an exercise, and no outside review has taken place.
- The exercise for calls between two contracts has no funded ledger run. It has no
  control for a changed intent order.
- `_move`, `clearMemos` and the read entrypoints other than `totalSupply` have no
  native equivalence proof.
- All 24 strict SDK findings remain open.

## What changed

| Area | Result | Details |
| --- | --- | --- |
| Token calls | `registerWithKey`, `sweep` and `transferFrom` accept exactly the successful source calls, under the same four premises as `approve` and `transfer`. | [Token call equivalence](confidential-token.md#token-call-equivalence) |
| Layout migration | One signed update installs a one-time migration and the version 2 verifiers. A proved call then converts the data. Nine finalized transactions on a local development ledger show it, including recovery by a second process. On a second contract, another wallet copied the upgrade, ran the migration first and merged the owner's call. The owner's host reported each outcome and never repeated a call that had landed. | [Layout migration](layout-migration.md) |
| Archived applications | The unchanged sources and locks pass 3 Counter and 9 BBoard tests against fresh Lean builds. | [Application replay](../../sdk/midnight/README.md) |
| Offline review | One command reviews the claim or the token mint from a redacted bundle without a network. | [Runbook](../review/runbook.md#6-review-one-operation-from-a-bundle) |
| Exercises | Four exercises have starting files, reference solutions and a results checker. | [Exercises](../guide/exercises/README.md) |

The token `check` accepts more programs than before. It now allows entrypoints
without effect guards, constant record fields, narrowing casts with their range
row, and plans up to 160 KiB. The soundness theorems cover each new case.

## Checks added to hosted workflows

| Workflow | Added checks |
| --- | --- |
| Pull-request check | The application record, the layout migration record and the session record rules |
| Compiler and contract examples | A third job with the offline claim review and all exercises |
| Foundation source evidence | The three token calls, in the existing token job |
| Archived Midnight application replay | New workflow, started by hand |

The 19 layout migration tests with real proofs need built bundles. They run
through `replay-layout-migration.py --unit` and no hosted workflow runs them.

## Mutation testing

Each bug was introduced alone and restored. All bugs left in the code are caught.

| Area | Bugs tried | First missed, now caught |
| --- | --- | --- |
| Token calls | 18 | None |
| Layout migration host | 23 | Seven, including the balance, receipt and version 1 layout checks |
| Resuming from the finalized state | 26 | An attempt on another contract |
| Attempts that were merged, copied or partly applied | 33 | A retirement that reused a known transaction ID |
| Layout migration proof and record checks | 16 | A changed state progression |
| Archived applications | 19 | None. A test found that one harness file was missing from the recorded inputs |
| Review command, results and exercise checkers | Not tallied | A macro in a submission could change the fixed statements. The independent review found this |
