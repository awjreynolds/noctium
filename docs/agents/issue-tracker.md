# Issue tracker: GitHub

The canonical issue tracker is GitHub Issues in `awjreynolds/noctium`.

The [roadmap](../ROADMAP.md) states the current goal. [Issue #1](https://github.com/awjreynolds/noctium/issues/1) links to it and is the parent for new work. Attach new work there, or to a more specific parent, as a native GitHub sub-issue. Use issue dependencies for prerequisites.

## Wayfinding operations

- The map is a GitHub issue labelled `wayfinder:map`.
- Give each decision ticket one Wayfinder label. Use `wayfinder:research` for investigation, `wayfinder:prototype` for an experiment, `wayfinder:grilling` for a decision with a human, or `wayfinder:task` for a prerequisite to a decision.
- Use GitHub's native sub-issue and issue dependency relationships. Record a decision on its own ticket.
- With `gh`, target `awjreynolds/noctium` for issue, label, and relationship operations, including from a fork.

## Review and claim implementation issues

1. Fetch the canonical `main` (`origin/main` for a direct clone, `upstream/main` for a fork) and the issue's [base branch](#base-branch). Read the issue, parent, blockers, recent comments and linked or overlapping open PRs. Update the scope with links to any acceptance evidence already on `main`.
2. Make each issue one delivery: one outcome that somebody can use or check, with its own PR. Name the acceptance and refusal checks, the environment they need, the prerequisites, the files it owns, where it joins existing code, its owner once known, and its [base branch](#base-branch). For compiler work, pick one source behavior and carry it through the affected lowering, runtime and verification boundaries. For SDK work, pick one host and one complete flow.
3. Keep broad work as a parent and link its implementation slices as sub-issues. The Orchestrator decides readiness and records dependencies for the factory queue. Add `ready` to a reviewed slice with a bounded outcome, reproducible acceptance checks and explicit prerequisites. Link open implementation prerequisites as `Blocked by` dependencies. When an [unresolved decision](human-decisions.md) prevents starting work, link its decision issue as a blocker. The queue view finds candidates. Verify open blockers with the native dependency API before claiming. Leave work waiting on a prerequisite or held for expired-assignment triage out of `ready`. Matt Pocock's `ready-for-agent` role maps to `ready`. For the active proof queue, require an actual Noctium theorem, certificate or exact native operation boundary. The `compact-parity` label marks retained comparison history; do not create ready work to expand Compact tests or replay tooling.
4. Resume a supplied issue when your contributor owns it. Otherwise, once you have a free slot, use the first eligible result in the [shared ready queue](https://github.com/awjreynolds/noctium/issues?q=is%3Aopen+is%3Aissue+label%3Aready+no%3Aassignee+-is%3Ablocked). Take `critical path` issues first. An issue with an `owner:` label is eligible only for the worker that it names. Refresh its state, readiness, assignees, native blockers, pending assignment requests, overlapping scopes and linked PRs. Follow the [claim route](#check-self-assignment-access). If your account already has active work on the issue, resume or coordinate before starting another session. Follow the [exhaustion check](implementer.md#queue-exhaustion) only after a successful queue read.
5. Once you confirm sole ownership, record the assignment event ID, branch and write scope on the issue. Refresh [concurrent scopes](implementer.md#concurrent-scope-checks) before editing. Use one branch and worktree from the checked base, or reuse the existing branch on resume. Keep the assignment through review. Use the approved release route if you return the work to the queue.

List ready candidates from either a direct clone or a fork. Check further results when the first page has no eligible candidate.

```sh
gh issue list -R awjreynolds/noctium --state open \
  --search 'label:ready no:assignee -is:blocked'
```

For a selected candidate, set `number` to the issue number and check its native dependencies.

```sh
gh api --paginate "repos/awjreynolds/noctium/issues/${number}/dependencies/blocked_by" \
  --jq '.[] | select(.state == "open") | .number'
```

Claim only after this command succeeds with empty output and the other eligibility checks pass. Check linked external prerequisites in the issue.

### Check self-assignment access

Verify the GitHub login using the same credential and tool that will perform the write. For scheduled work, do this in the scheduled executor. Verify the grant separately for upstream self-assignment, issue checkpoints, assignment request comments, branch pushes and PR publication. Check the upstream issue repository and the actual branch destination separately. With GitHub CLI:

```sh
gh api --hostname github.com user --jq .login
gh repo view awjreynolds/noctium --json nameWithOwner,viewerPermission
```

Use these outcomes to choose the route. A repository role is a hint about credential capability. The executor's matching grant authorizes the action.

| Observed state | Action |
| --- | --- |
| Approved self-assignment and delivery route | Claim directly with [add assignees](https://docs.github.com/en/rest/issues/assignees#add-assignees-to-an-issue), adding only your verified login. Record the attempt and its event boundary before the write. Read back the issue and verify sole ownership and the event created by the attempt. Proceed in the same pass once scope is confirmed. Use the first authorized claim to verify uncertain tool support. |
| Self-assignment unavailable or definitively denied | With an approved delivery and comment route, [request assignment](#request-an-assignment). Otherwise report the eligible issue, the missing capability and any assigned work you are authorized to resume. A successful HTTP response without the requested assignee on fresh readback does not authorize edits. Check issue history before treating it as a failed claim. |
| Claim outcome unknown after a timeout, rate limit or incomplete read | Keep the attempt checkpoint. Refresh the issue and assignment history when reads recover. Resume a confirmed assignment or retry after verifying the issue is eligible and the previous attempt did not assign it. Wait for a verified outcome before posting a fallback request or editing. |
| Competing owner or ambiguous assignment | Pause work on the issue. Remove only an assignment this pass added, after confirming its event and permission to remove it. Route unresolved conflicts to the Orchestrator. Continue with another independent eligible issue when capacity allows. |
| Missing grant or unverified identity | Report the eligible issue and the specific access gap in monitoring scope. |

Before the write, record the issue, verified login, attempt time and last observed issue event ID in the local checkpoint. Record an empty history when confirmed. After the write or on restart, read the current issue, linked PRs and all assignment and removal events since that boundary. Attribute the claim only when a single new self-assignment event by the verified login matches the attempt and remains current. A later removal or reassignment supersedes that attempt, even when the current login matches. Preserve ambiguous assignments and route them for reconciliation. Retry only when complete reads verify the earlier attempt made no assignment and the issue is still eligible. Keep the trusted policy revision and source base distinct in the work record.

When handling a request, the Orchestrator verifies the contributor's login and eligibility, refreshes readiness and ownership, adds only the agreed assignee and confirms sole ownership. Apply the same unknown and conflict checks. The contributor starts after fresh GitHub readback confirms the assignment.

### Request an assignment

If you have an approved delivery route and comment access, post one issue comment starting with `Implementer assignment request` and ask to be assigned. Keep one pending request per contributor. Renew an expired or declined request only by agreement with the Orchestrator. Recheck readiness, native blockers, ownership and pending requests before posting. The request identifies its author through GitHub. Wait for confirmed assignment before editing.

Honor only the oldest eligible, unexpired request per verified, approved contributor across the repository. Check recent issue comments before posting, claiming, or assigning. During the role cutover, honor existing unexpired `Mule assignment request` comments under the same one-hour rule. Skip an unassigned issue with an active request for up to one hour. If GitHub already shows an assignee, preserve that ownership and release the request. The Orchestrator checks new requests each pass, confirms the author and delivery route, then follows the agreed assignment process. Release the request at expiry or when the authorized Orchestrator records a decline in the issue thread. A read-only pass reports actionable requests without assigning or commenting.

## Recycle expired assignments

Check approved factory implementation leaves during queue reconciliation. An assignment expires after 24 hours if the issue is open and there is no open linked implementation PR or evidence the issue was fulfilled. Confirm factory delivery for this exact assignment through its claim or agreed handoff checkpoint. Preserve human-owned or unverified assignments. Find the current sole assignee’s last unmatched assignment in the paginated [GitHub issue history](https://docs.github.com/en/rest/issues/events#list-issue-events). Record the assignment event ID and UTC time at claim or resume. Compare the event before dispatch, ownership writes, pushes and PR publication. Treat uncertain age, ownership or PR linkage as unknown.

Use one Orchestrator recycler. Its write grant must cover posting short issue checkpoint comments, restoring or withdrawing `ready`, and removing expired assignments. On first expiry for eligible work, post one issue checkpoint comment naming the expired event and first return. Withdraw `ready` before removing the expired assignee. Re-read ownership, event, linked PRs and blockers before each write. Restore `ready` last after verifying the issue is open, eligible, unassigned, and has neither an open linked implementation PR nor completion evidence. Preserve concurrent ownership and pause on ambiguity.

On expiry after the first return, record a triage hold and release the expired assignee with `ready` withdrawn. Leave newly blocked work out of `ready` on either attempt. The Orchestrator verifies a concrete fix, narrower scope, or cleared prerequisite before restoring readiness. Record the corrected scope or cleared blocker before starting a fresh retry cycle. Use the authorized recycler’s checkpoint comment and exact assignment event to recover interrupted first returns or holds, including unassigned issues outside the ready views. Reuse the checkpoint for the same event after a restart. Read-only passes report new actionable cases without mutating the issue.

## Parallel worktree handoff

Record the issue, worktree path, branch, base revision and owned files before
dispatch. Keep the exact pending check and its expected result alongside
completed results. Put local process handles and scratch paths in an ignored
handoff note under the main checkout's `.lake/` directory. Link the note when
delegating locally. For a contributor handoff, leave the branch, head revision,
checks and next action on the issue. Include the PR link and who owns the next
action. Update the checkpoint when the head, blocker, or next action changes.
Check an existing checkpoint and open PR before starting another session under
the same GitHub identity. Change the assignee after the next contributor accepts
the handoff.

On recovery and before requesting PR review, fetch the base branch again and
check the issue, current diff and any live process. Incorporate relevant upstream
changes on your own branch. Reuse a passing check while its tested inputs remain
unchanged. If upstream work satisfies the issue or changes its scope, reconcile
the ticket with the linked evidence before more edits.

Use the [shared Lean cache](../../CONTRIBUTING.md#reuse-lean-builds-across-worktrees)
and one local environment for pinned toolchain paths. For a long proof
or localnet run, build with `cargo test --no-run --message-format=json` and
launch the reported test executable for that manifest and profile.

Add proof, funded acceptance or an assurance audit when the ticket changes an
execution boundary or calls for new evidence. Acquire live parameters and prepare
key provenance while the build runs. Keep the exact finalized identifiers
with the sanitized receipt.

For changes in shared lowering or elaboration, run the existing fixture for
the closest affected caller as well as the new fixture. Use the
[interpreted fixture path](../../CONTRIBUTING.md#focused-local-fixture-generation)
when the check needs compiler outputs and has no native executable dependency.
Source variants belong in one compiler ticket only when they share the same
lowering and ledger behavior.

## Pull requests

### Base branch

Workers that the Orchestrator leads start each delivery from `next` and open its
PR against `next`. Other contributors use the base that their issue names, or
`main` when it names none. The Orchestrator brings each finished outcome from
`next` to `main` at once with a merge commit. It waits there for no other outcome.

### Review and merge

Use the issue and branch for work in progress. Once the change is ready for
review and the required local checks pass, the Implementer opens one linked PR or
updates the existing PR with its authorized publishing tool. The parent executor
publishes for a local subagent when its grant covers it. Use a draft PR only when
the human contributor requests early feedback or integration on that change.

The Implementer hands off the PR when its description states:

- the exact head commit and the SHA-256 of each file that it speaks about
- each acceptance and refusal check with its result, and the CI state
- each planted fault and the test that caught it
- what did not run, the assumptions that remain, and the next action

Keep the assignment and worktree checkpoint
while taking the next independent issue. The Orchestrator owns review
comments, CI failures, and fixes after handoff. It coordinates any fixes with
the affected contributor to avoid overlapping edits and verifies each new head.
Use `Closes #123` only in a PR into `main` that makes each sentence of the issue's
present text true there. Closed sub-issues do not show that. The Orchestrator checks
[merge authority](security-review.md#merge-authorization), merges after verification,
and confirms the issue closed. Keep the wider parent open. If a dependency,
decision, or required approval blocks the PR, record the branch, head, checks,
blocker, and next action.

A finished delivery waits only for what it needs. Once its code is frozen for
review, add only fixes. Merge one delivery at a time. The next one then merges its
base branch again, repeats the checks that the merge touched, and names its exact
head. Dependent proof steps share one PR when only their composed result
satisfies the ticket.

Run [focused checks](../../CONTRIBUTING.md#development-checks) locally.
Automatic PR checks do not compile Lean or run native integration.
