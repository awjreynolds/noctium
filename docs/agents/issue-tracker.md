# Issue tracker: GitHub

The canonical issue tracker is GitHub Issues in `awjreynolds/noctium`.

The public map is [issue #1](https://github.com/awjreynolds/noctium/issues/1). Attach new work to its relevant roadmap issue or work package as a native GitHub sub-issue. Use issue dependencies for prerequisites. The [assurance roadmap](https://github.com/awjreynolds/noctium/issues/94) holds release gates and work packages.

## Wayfinding operations

- The map is a GitHub issue labelled `wayfinder:map`.
- Give each decision ticket one Wayfinder label. Use `wayfinder:research` for investigation, `wayfinder:prototype` for an experiment, `wayfinder:grilling` for a decision with a human, or `wayfinder:task` for a prerequisite to a decision.
- Use GitHub's native sub-issue and issue dependency relationships. Keep the map's Decisions so far section updated when a ticket closes.
- With `gh`, target `awjreynolds/noctium` for issue, label, and relationship operations, including from a fork.

## Review and claim implementation issues

1. Fetch the canonical `main` (`origin/main` for a direct clone, `upstream/main` for a fork). Read the issue, parent, blockers, recent comments and linked or overlapping open PRs. Update the scope with links to any acceptance evidence already on `main`.
2. Give each issue one demonstrable outcome. For compiler work, pick one source behavior and carry it through the affected lowering, runtime and verification boundaries. For SDK work, pick one host and one complete flow. State the success check, the relevant rejection or recovery check, and the environment or fixture needed to run them.
3. Keep broad work as a parent and link its implementation slices as sub-issues. Add `ready` to a reviewed slice with a bounded outcome, reproducible acceptance checks and explicit prerequisites. Link open implementation prerequisites as `Blocked by` dependencies. When an [unresolved decision](human-decisions.md) prevents starting work, link its decision issue as a blocker. The queue views find candidates. Verify open blockers with the native dependency API before claiming. Leave work waiting on a prerequisite or held by a claim label out of `ready`. Matt Pocock's `ready-for-agent` role maps to `ready`. Apply `compact-parity` to slices comparing Compact behavior or evidence.
4. Resume a supplied issue if your contributor owns it. With no issue supplied, take the first eligible result in the [Compact parity view](https://github.com/awjreynolds/noctium/issues?q=is%3Aopen+is%3Aissue+label%3Aready+label%3Acompact-parity+no%3Aassignee+-is%3Ablocked), then use the [full ready queue](https://github.com/awjreynolds/noctium/issues?q=is%3Aopen+is%3Aissue+label%3Aready+no%3Aassignee+-is%3Ablocked). [Check claim access](#check-claim-access), then refresh the issue. A new claim requires an open issue with `ready`, no assignee, no `mule-claim:` label, no open blocker, and an available delivery route. Check linked prerequisites and open PRs. For work already held by the same GitHub login, check its checkpoint and coordinate with any active session before resuming.
5. Use the approved [assignment or label claim](#confirm-ownership) and confirm ownership before editing. Start or reuse the issue worktree from the checked base. Record the branch and planned write scope on the issue when authorized, or in the local checkpoint and linked PR for label-only access. Agree on write scope or sequence overlapping work. Keep the claim through review-ready handoff and merge.

### Check claim access

Check the actual GitHub account, canonical repository, and credential or connector used for the claim. For example, with GitHub CLI:

```sh
gh api --hostname github.com user --jq .login
gh repo view awjreynolds/noctium --json nameWithOwner,viewerPermission
```

Check adding/removing an assignee and adding/removing issue labels separately. The repository role is a signal. The active credential and the contributor's approved scope determine which operations the Mule uses. With a fine-grained token or GitHub App, check the [issue-label endpoint permissions](https://docs.github.com/en/rest/issues/labels#add-labels-to-an-issue). Confirm uncertain write access on the first authorized claim, then read the issue back. A denied or ambiguous write needs a fresh read before retrying or switching paths. Read-only approval permits queue inspection. Use label-only claims when the grant covers adding and removing your claim label and withdrawing or restoring `ready`. Push access and PR publication are separate. A fork works if the contributor has an approved PR path to upstream.

### Confirm ownership

- **Assignment.** Use [add assignees](https://docs.github.com/en/rest/issues/assignees#add-assignees-to-an-issue). Proceed after a fresh read confirms your login is the sole assignee and there is no claim label. If a competing claim appears, remove only your assignment and choose another issue.
- **Label-only.** Use the repository label `mule-claim:<lowercase GitHub login>` for your verified account. Reuse the existing label. Create it only if label creation is already authorized, or ask the maintainer to provision it. Use [add labels](https://docs.github.com/en/rest/issues/labels#add-labels-to-an-issue) so other labels stay in place. Read back the issue and check for a competing label or assignment. If there is one, remove only your label and choose another issue. If the claim is sole, remove `ready` so the existing queues exclude it. Proceed only after a fresh read shows the open issue has your sole claim label, no assignee, and no `ready`. If withdrawal is denied and `ready` is still present, remove your claim label. If recovery fails, report the issue number and current labels so the Chief of Staff can reconcile the claim.
- **Resume or return.** Find your claims by assignee or exact label. If a label claim stopped before withdrawing `ready`, confirm eligibility and sole ownership before completing it. Keep the marker on the issue through PR handoff. When returning a label claim to the queue, recheck eligibility and restore `ready` before removing your label. If eligibility or ownership changed, keep `ready` withdrawn and reconcile with the Chief of Staff. When returning an assignment, remove only your own assignment. Report a failed claim with the exact missing capability or conflicting owner before editing.

List Compact parity first from either a direct clone or a fork. If this returns no eligible candidates, repeat the query without `label:compact-parity`.

```sh
gh issue list -R awjreynolds/noctium --state open \
  --search 'label:ready label:compact-parity no:assignee -is:blocked'
```

For a selected candidate, set `number` to the issue number and check its native dependencies.

```sh
gh api --paginate "repos/awjreynolds/noctium/issues/${number}/dependencies/blocked_by" \
  --jq '.[] | select(.state == "open") | .number'
```

Claim only after this command succeeds with empty output and the other eligibility checks pass. Check linked external prerequisites in the issue.

## Parallel worktree handoff

Record the issue, worktree path, branch, base revision and owned files before
dispatch. Keep the exact pending check and its expected result alongside
completed results. Put local process handles and scratch paths in an ignored
handoff note under the main checkout's `.lake/` directory. Link the note when
delegating locally. For a contributor handoff, leave the branch, head revision,
checks and next action on the issue. Include the PR link and who owns the next
action. Update the checkpoint when the head, blocker, or next action changes.
Check an existing checkpoint and open PR before starting another session under
the same GitHub identity. Transfer the assignment or claim label after the next
contributor accepts the handoff. Keep `ready` withdrawn during a label transfer.

On recovery and before requesting PR review, fetch canonical `main` again and
check the issue, current diff and any live process. Incorporate relevant upstream
changes on your own branch. Reuse a passing check while its tested inputs remain
unchanged. If upstream work satisfies the issue or changes its scope, reconcile
the ticket with the linked evidence before more edits.

Use the [shared Lean cache](../../CONTRIBUTING.md#reuse-lean-builds-across-worktrees)
and one local environment for pinned toolchain paths. Compile runtime tests in
the shared Cargo target. For a long proof or localnet run, build with
`cargo test --no-run --message-format=json` and launch the reported test
executable for that manifest and profile. Use a temporary target for a concrete
artifact mismatch and remove it after verification.

Run compilation and affected positive and rejection cases for a POC change.
Add proof, funded acceptance or an assurance audit when the ticket changes
that boundary or calls for new evidence. Acquire live parameters and prepare
key provenance while the build runs. Keep the exact finalized identifiers
with the sanitized receipt.

For changes in shared lowering or elaboration, run the existing fixture for
the closest affected caller as well as the new fixture. Use the
[interpreted fixture path](../../CONTRIBUTING.md#focused-local-fixture-generation)
when the check needs compiler outputs and has no native executable dependency.
When placing a compiler ticket in the ready queue, note the source variants
that share its implementation. For example, check sealed and unsealed state
in one constructor slice when both use the same path. Keep separate slices
when the variants need different lowering or ledger behavior.

## Pull requests

Use the issue and branch for work in progress. Once the change is ready for
review and the required local checks pass, the orchestrator opens one linked PR or
updates the existing PR for that change. Use a draft PR only when the human
contributor requests early feedback or integration on that change.

The token mule hands off the review-ready PR with the tested head, acceptance
evidence, CI state, and next action. Keep the claim and worktree checkpoint
while taking the next independent issue. The Chief of Staff owns review
comments, CI failures, and fixes after handoff. It coordinates any fixes with
the affected contributor to avoid overlapping edits and verifies each new head.
Use `Closes #123` when the PR fulfills the issue. The Chief of Staff checks
[merge authority](security-review.md#merge-authorization), merges after verification,
and confirms the issue closed. Keep the wider parent open. If a dependency,
decision, or required approval blocks the PR, record the branch, head, checks,
blocker, and next action.

Keep parallel implementation in separate worktrees. Sequence merges that touch
the same compiler path or change the same evidence. Reuse the recorded check
at integration when the diff and its relevant inputs still match. Combine
dependent proof steps in one PR when they share a ticket and only their
composed result satisfies its next checkpoint.

Let a running compiler CI check on `main` finish. GitHub keeps one pending run
for the newer changes while agents continue working. Check the failure on the
revision that ran and prioritize a shared regression over merging more changes
through the affected compiler path.
