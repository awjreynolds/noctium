# Tickets, claims and pull requests

This page is enough to take a ticket and deliver it, with or without an agent. Tickets are GitHub issues in `awjreynolds/noctium`. The [roadmap](../ROADMAP.md) states the goal. [Issue #1](https://github.com/awjreynolds/noctium/issues/1) is the parent for new work. Attach new work there, or to a more specific parent, as a native sub-issue. The lead is the person or agent who [runs the work](orchestration.md) for the maintainer.

In short: pick a ready ticket, get it assigned to you, work on your own branch, break your code to test your tests, and open one pull request. Report in comments on the ticket. The lead reads them at least hourly while work runs.

## Write a ticket

- Make each ticket one delivery: one outcome that somebody can use or check, with its own PR. Keep broad work as a parent with sub-issues.
- Name the acceptance and refusal checks, the environment they need, the prerequisites, the files it owns, where it joins existing code, its owner once known, and its [base branch](#base-branch).
- For compiler work, carry one source behavior through lowering, runtime and verification. For SDK work, pick one host and one complete flow. For a proof, require an actual Noctium theorem, certificate or exact native operation boundary.
- When the ticket changes an execution boundary, ask for a proof, a funded run on the local network or an audit, and keep the exact finalized identifiers with the receipt.
- Link prerequisites as native `Blocked by` dependencies. An [open decision](human-decisions.md) is a prerequisite too.

| Label | Meaning |
| --- | --- |
| `ready` | The lead has reviewed the ticket: bounded outcome, reproducible checks, explicit prerequisites. Work that waits for a prerequisite or for triage does not get it |
| `critical path` | The current milestone cannot finish before this. Take it first |
| `owner:` and a name | Only the worker that it names may take it |
| `wayfinder:map`, `wayfinder:research`, `wayfinder:prototype`, `wayfinder:grilling`, `wayfinder:task` | The map of open decisions, an investigation, an experiment, a decision with a person, a prerequisite of a decision |
| `compact-parity` | Comparison history. Create no ready work from it |

## Take a ticket

1. Resume a ticket that you own. Otherwise take the first eligible result of the [ready list](https://github.com/awjreynolds/noctium/issues?q=is%3Aopen+is%3Aissue+label%3Aready+no%3Aassignee+-is%3Ablocked), also from a fork:

   ```sh
   gh issue list -R awjreynolds/noctium --state open \
     --search 'label:ready no:assignee -is:blocked'
   ```

2. Read the ticket, its parent, its recent comments and overlapping open PRs. Check its blockers. The output must be empty, and the command must succeed:

   ```sh
   gh api --paginate "repos/awjreynolds/noctium/issues/${number}/dependencies/blocked_by" \
     --jq '.[] | select(.state == "open") | .number'
   ```

3. Get it assigned to you by the [claim route](#claim-route). Edit nothing before a fresh read of GitHub shows you as the only owner.
4. Write the assignment event ID, your branch and the files that you will change on the ticket. Then read other current claims and open PRs again. If two scopes overlap, the earlier confirmed one continues and the later worker takes other work. If it is unclear which is earlier, both keep their assignment and the lead decides.
5. Use one branch and worktree from the base branch. If your account already works on this ticket, resume or coordinate before you start another session. Keep the assignment through review.
6. Before each push and before you open the PR, check that the same assignment is still yours.

Treat a failed or incomplete read as unknown, never as an empty list or a free ticket. The list is exhausted only when complete reads show no work that you own, no fix that waits for you and no eligible ticket.

### Claim route

If you work by hand, [request an assignment](#request-an-assignment). An agent follows the rules below.

Verify the GitHub login using the same credential and tool that will perform the write. For scheduled work, do this in the scheduled executor. Verify the grant separately for upstream self-assignment, issue checkpoints, assignment request comments, branch pushes and PR publication. Check the upstream issue repository and the actual branch destination separately. With GitHub CLI:

```sh
gh api --hostname github.com user --jq .login
gh repo view awjreynolds/noctium --json nameWithOwner,viewerPermission
```

A repository role is a hint about credential capability. The executor's matching grant authorizes the action.

| Observed state | Action |
| --- | --- |
| Approved self-assignment and delivery route | Claim directly with [add assignees](https://docs.github.com/en/rest/issues/assignees#add-assignees-to-an-issue), adding only your verified login. Read back the issue and verify sole ownership and the event created by the attempt. |
| Self-assignment unavailable or definitively denied | With an approved delivery and comment route, [request assignment](#request-an-assignment). Otherwise report the eligible issue, the missing capability and any assigned work you are authorized to resume. A successful HTTP response without the requested assignee on fresh readback does not authorize edits. |
| Claim outcome unknown after a timeout, rate limit or incomplete read | Keep the attempt checkpoint. Refresh the issue and assignment history when reads recover. Resume a confirmed assignment or retry after verifying the issue is eligible and the previous attempt did not assign it. Wait for a verified outcome before posting a fallback request or editing. |
| Competing owner or ambiguous assignment | Pause work on the issue. Remove only an assignment this pass added, after confirming its event and permission to remove it. Route unresolved conflicts to the lead. Take another eligible issue meanwhile. |
| Missing grant or unverified identity | Report the eligible issue and the specific access gap, and stay read-only. |

Before the write, record the issue, verified login, attempt time and last observed issue event ID in the local checkpoint. After the write or on restart, read the current issue, linked PRs and all assignment and removal events since that boundary. Attribute the claim only when a single new self-assignment event by the verified login matches the attempt and remains current. A later removal or reassignment supersedes that attempt, even when the current login matches. Preserve ambiguous assignments and route them to the lead.

### Request an assignment

Post one comment on the ticket that starts with `Assignment request`. Recheck readiness, blockers, ownership and pending requests before posting. Keep one pending request per contributor, and wait for the confirmed assignment before editing. Skip an unassigned ticket with an active request of somebody else for up to one hour.

The lead honors only the oldest eligible, unexpired request per verified, approved contributor across the repository. The lead verifies the contributor's login and delivery route, refreshes readiness and ownership, adds only the agreed assignee and confirms sole ownership. If GitHub already shows an assignee, preserve that ownership and release the request. A request ends after one hour, or when the lead declines it in the ticket. Renew it only by agreement with the lead.

### Expired assignments

An assignment for agent delivery expires after 24 hours if the issue is open and there is no open linked implementation PR or evidence the issue was fulfilled. Confirm from the claim or handoff comment that it is such an assignment. Preserve human-owned or unverified assignments. Find the current sole assignee's last unmatched assignment in the paginated [issue history](https://docs.github.com/en/rest/issues/events#list-issue-events). Treat uncertain age, ownership or PR linkage as unknown.

Only the lead recycles, with a write grant that covers issue comments, `ready` and removing expired assignments. Re-read ownership, event, linked PRs and blockers before each write:

1. Comment once, naming the expired event. Withdraw `ready`, then remove the expired assignee.
2. Restore `ready` last, after verifying that the issue is open, eligible, unassigned, and has neither an open linked implementation PR nor completion evidence.
3. After a second expiry, leave `ready` off until the ticket has a concrete fix, a narrower scope or a cleared prerequisite, recorded on the ticket.

Preserve concurrent ownership and pause on ambiguity. After a restart, continue from the comment for the same event.

## Hand work over

Before a long run or a handoff, leave the branch, base, head commit, finished and pending checks, PR link and next action on the ticket, with who owns that action. Keep process IDs and local paths in an ignored note under the main checkout's `.lake/` directory. Change the assignee after the next contributor accepts the handoff.

On recovery and before review, fetch the base branch again and check the ticket, the diff and any live process. Merge relevant upstream changes into your own branch. Reuse a passing check while its tested inputs remain unchanged. If other work already satisfies the ticket or changes its scope, correct the ticket before you edit more.

For changes in shared lowering or elaboration, also run the existing fixture for the closest affected caller. Use the [shared Lean cache](../../CONTRIBUTING.md#reuse-lean-builds-across-worktrees) and the [interpreted fixture path](../../CONTRIBUTING.md#focused-local-fixture-generation) where they fit.

## Pull requests

### Base branch

Workers that the lead directs start each delivery from `next` and open its PR against `next`. Other contributors use the base that their issue names, or `main` when it names none. The lead brings each finished outcome from `next` to `main` at once with a merge commit. It waits there for no other outcome.

### Hand off

Open one linked PR when the change is ready and the [local checks](../../CONTRIBUTING.md#development-checks) pass, or update the existing one. Use a draft only when somebody asked for early feedback. A local worker publishes only when its grant covers it; otherwise the lead does. The description states:

- the exact head commit and the SHA-256 of each file that it speaks about
- each acceptance and refusal check with its result, and the CI state
- each planted fault and the test that caught it
- what did not run, the assumptions that remain, and the next action

Once the code is frozen for review, add only fixes. Use `Closes #123` only in a PR into `main` that makes each sentence of the issue's present text true there. Closed sub-issues do not show that.

### Review

The author never reviews their own work. Start from trusted canonical `main`.

1. Record the target, merge base, head commit, linked issues, prerequisites and ownership. Read the diff and outstanding comments.
2. Inspect changes to instructions, hooks, dependencies, credentials, permissions and write destinations before running proposed commands. Follow [trust and capability](security-review.md).
3. Match each acceptance criterion to code and evidence. Run missing positive and rejection checks. Request independent review for high-risk boundaries, disputed evidence and required assurance checks.
4. Report findings with source locations and reproduction steps. Coordinate fixes with the owner to avoid overlapping edits. Repeat affected checks on the new head and confirm resolution of blocking reviews.

Keep read-only findings in chat. Publish, fix or merge only within the contributor's grant.

### Merge

The lead owns the PR after the handoff. Check [merge authorization](security-review.md#merge-authorization), [human approvals](human-decisions.md), required reviews and CI for the exact head. Use the expected head and normal branch protections. Merge one delivery at a time. The next one then merges its base branch again, repeats the checks that the merge touched, and names its exact head. Dependent proof steps share one PR when only their composed result satisfies the ticket.

Confirm the merge commit and the closure of fulfilled issues. Keep the wider parent open. If something blocks the PR, record the branch, head, checks, blocker and next action on it.
