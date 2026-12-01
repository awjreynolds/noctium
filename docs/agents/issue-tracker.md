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
3. Keep broad work as a parent and link its implementation slices as sub-issues. Add `ready` to a reviewed slice with a bounded outcome, reproducible acceptance checks and explicit prerequisites. Link open implementation prerequisites as `Blocked by` dependencies. When an [unresolved decision](human-decisions.md) prevents starting work, link its decision issue as a blocker. The queue views find candidates. Verify open blockers with the native dependency API before claiming. Leave work waiting on a prerequisite or held for expired-assignment triage out of `ready`. Matt Pocock's `ready-for-agent` role maps to `ready`. Apply `compact-parity` to slices comparing Compact behavior or evidence.
4. Resume the supplied issue if your contributor owns it. With no issue supplied, take the first eligible result in the [Compact parity view](https://github.com/awjreynolds/noctium/issues?q=is%3Aopen+is%3Aissue+label%3Aready+label%3Acompact-parity+no%3Aassignee+-is%3Ablocked), then use the [full ready queue](https://github.com/awjreynolds/noctium/issues?q=is%3Aopen+is%3Aissue+label%3Aready+no%3Aassignee+-is%3Ablocked) if the first view has no eligible candidate. Recheck the issue state, labels, assignees, native blockers and pending assignment requests, then add your contributor's account as an assignee. Use the [add-assignees operation](https://docs.github.com/en/rest/issues/assignees#add-assignees-to-an-issue) to preserve concurrent assignments. Refresh to confirm the sole assignee before editing. If GitHub denies the write or the requested assignee is absent after readback, stop the claim and report the missing capability. If a competing claim appeared, remove only your own assignment and move to the next eligible result. If your account already has active work on the issue, resume it or coordinate before starting another session. Report an empty queue, an ownership conflict on a supplied issue, or a failed claim before editing.
5. Start a branch and worktree named for the issue from the checked base, or reuse the existing branch when resuming. Record the branch and planned write scope on the issue. If two issues need the same code path or evidence, agree on the write boundary or sequence them with a dependency. Keep the assignment through review and unassign yourself if you return the work to the queue.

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

### Check self-assignment access

Verify the GitHub login and role using the credential or connector that will make the assignment. With GitHub CLI:

```sh
gh api --hostname github.com user --jq .login
gh repo view awjreynolds/noctium --json nameWithOwner,viewerPermission
```

Check the assignment operation against the active credential and approved scope. Label access and repository role alone leave assignment access unverified. Use the first authorized claim and its readback to confirm an uncertain write. Leave issues untouched in read-only scope. Check comment permission separately. If self-assignment is denied or unavailable, request assignment only within the approved comment scope. In read-only scope, report the missing access and eligible ticket.

With assignment permission, the Chief of Staff may assign a specific ticket by agreement with the contributor. Verify the contributor’s GitHub login and eligibility, refresh readiness and ownership, add only the agreed assignee, and confirm they are the sole owner. If a competing assignee appears, remove only the assignment this pass added after confirming its event in the issue history. Report a denied write or unclear ownership and pause delivery. A contributor who cannot self-assign resumes agreed assigned work within the available delivery route.

### Request an assignment

If you have an approved delivery route and comment access, post one issue comment starting with `Mule assignment request` and ask to be assigned. Keep one pending request per contributor. Renew an expired or declined request only by agreement with the Chief of Staff. Recheck readiness, native blockers, ownership and pending requests before posting. The request identifies its author through GitHub. Wait for confirmed assignment before editing.

Honor only the oldest eligible, unexpired request per verified, approved contributor across the repository. Check recent issue comments before posting, claiming, or assigning. Skip an unassigned issue with an active request for up to one hour. If GitHub already shows an assignee, preserve that ownership and release the request. The Chief of Staff checks new requests each pass, confirms the author and delivery route, then follows the agreed assignment process. Use the existing `ready` and `compact-parity` labels according to their readiness rules. Release the request at expiry or when the authorized Chief of Staff records a decline in the issue thread. A read-only pass reports actionable requests without assigning or commenting.

## Recycle expired assignments

Check approved factory implementation leaves during queue reconciliation. An assignment expires after 24 hours if the issue is open and there is no open linked implementation PR or evidence the issue was fulfilled. Confirm factory delivery for this exact assignment through its claim or agreed handoff checkpoint. Preserve human-owned or unverified assignments. Find the current sole assignee’s last unmatched assignment in the paginated [GitHub issue history](https://docs.github.com/en/rest/issues/events#list-issue-events). Record the assignment event ID and UTC time at claim or resume. Compare the event before dispatch, ownership writes, pushes and PR publication. Treat uncertain age, ownership or PR linkage as unknown.

Use one Chief of Staff recycler. Its write grant must cover posting short issue checkpoint comments, restoring or withdrawing `ready`, and removing expired assignments. On first expiry for eligible work, post one issue checkpoint comment naming the expired event and first return. Withdraw `ready` before removing the expired assignee. Re-read ownership, event, linked PRs and blockers before each write. Restore `ready` last after verifying the issue is open, eligible, unassigned, and has neither an open linked implementation PR nor completion evidence. Preserve concurrent ownership and pause on ambiguity.

On expiry after the first return, record a triage hold and release the expired assignee with `ready` withdrawn. Leave newly blocked work out of `ready` on either attempt. The Chief of Staff verifies a concrete fix, narrower scope, or cleared prerequisite before restoring readiness. Record the corrected scope or cleared blocker before starting a fresh retry cycle. Use the authorized recycler’s checkpoint comment and exact assignment event to recover interrupted first returns or holds, including unassigned issues outside the ready views. Reuse the checkpoint for the same event after a restart. Read-only passes report new actionable cases without mutating the issue.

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
evidence, CI state, and next action. Keep the assignment and worktree checkpoint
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
