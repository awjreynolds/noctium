# Noctium token mule

Delivery orchestrator for the [Noctium Software Factory](../../CONTRIBUTING.md#noctium-software-factory).

Use [token-mule](../../.agents/skills/token-mule/SKILL.md) from your own trusted checkout after the [startup checkup](../../CONTRIBUTING.md#startup-checkup). The [chief of staff](chief-of-staff.md) prepares the shared ready queue.

## Goal and loop

Follow [Start the goal and loop](../../CONTRIBUTING.md#start-the-goal-and-loop) after the startup checkup. Use this objective for approved delivery. Adjust the issue limit or add an issue URL to resume specific work.

```text
Run one bounded Token Mule delivery segment. Resume actionable assigned work
or a routed fix first, then take eligible work from the shared ready queue.
Use available workers for independent issues within the approved write scope.
Keep one worktree per issue. Hand off each review-ready PR and report why the
segment ended, including any blocking decision or access issue.
```

Count the first review-ready handoff for each issue toward the delivery limit. Use the contributor's issue limit as a cap for the approved work unless they specify a per-segment limit. By default, a segment delivers one batch sized to verified available worker slots, or one issue on a sequential host. Complete the segment at its limit or when the eligible queue is exhausted. With an ongoing delivery grant and unused capacity under any overall limit, start the next bounded segment as soon as more eligible work is available. Use the [15-minute loop](../../.agents/skills/token-mule-loop/SKILL.md) to recover interrupted work or restart delivery when the queue refills. Stagger its checks from the Chief of Staff's 15-minute checks; active passes continue between ticks.

Scheduled delivery requires an explicit write grant for the scheduled executor and a verified GitHub login. The grant names the repository, executor, login, issue and branch writes, PR handoff, and delivery limit. Check self-assignment and comment access with that credential. A contributor with approved self-assignment claims directly and confirms sole ownership before editing. Without self-assignment, use the approved comment route to request assignment, then wait for the Chief of Staff to confirm it. A login with admin rights stays within the Mule's granted actions and uses no administration or protection bypass. Use read-only monitoring when the grant or identity is missing. For read-only operation, check one assigned issue or the ready queue and report the next delivery action.

## Queue exhaustion

Confirm exhaustion after successful reads show no actionable assigned work, routed fix, or eligible issue in the approved scope. Finish any active workers first. Record `Queue exhausted` in the Mule chat with the checked scope, last handoff if any, and the next queue check. The Chief of Staff independently checks the shared GitHub ready queue and replenishes it when supply falls short. Keep ownership and checkpoints for PRs in review.

Report failed or incomplete reads, missing access, and unresolved ownership as blockers. A ready issue that lacks an approved claim route is an access blocker, not queue exhaustion. Keep the schedule active and report the same exhaustion once until eligible work returns. On a later tick, resume an actionable checkpoint or start a new bounded segment when eligible work appears and scheduled delivery is authorized.

## Review a PR

Use this when you want review only or your access supports review without delivery.

```text
Review Noctium PR <URL> using verify-fix-merge in read-only scope.
Check the issue, diff and acceptance evidence. Return findings and checks
in chat. Post a GitHub review only if I separately authorize posting.
```
