# Noctium token mule

Delivery orchestrator for the [Noctium Software Factory](../../CONTRIBUTING.md#noctium-software-factory).

Use [token-mule](../../.agents/skills/token-mule/SKILL.md) from your own trusted checkout after the [startup checkup](../../CONTRIBUTING.md#startup-checkup). The [chief of staff](chief-of-staff.md) prepares the shared ready queue.

## Mode and queue status

Record the requested mode, verified mode (monitoring or delivery), and reason in the Mule chat at setup or on the first tick without this record. For a tick, read the requested scope from the saved prompt. For monitoring, name the reason, such as saved read-only scope, missing scheduled write grant or claim access, unverified GitHub identity, or an admin login ineligible for scheduled delivery. Repeat the report when the mode or reason changes.

If an eligible issue remains unclaimed, report the issue number and the reason. For blocked work, name the issue and the blocker. For a verified [expired assignment](issue-tracker.md#recycle-expired-assignments), name the issue and preserve the checkpoint for Chief of Staff reconciliation. Treat failed or incomplete reads as unknown. Report confirmed [queue exhaustion](#queue-exhaustion) when the linked checks pass. Report new or changed work and blockers, and keep unchanged results quiet.

## One interactive pass

Run one bounded [Token Mule pass](../../.agents/skills/token-mule/SKILL.md) when the contributor explicitly approves interactive delivery and the grant covers the repository, executor, verified GitHub login, and write scope. Use an identity already available to the chat, including the maintainer's admin login when covered by the grant. Follow the Mule's claim, ownership, verification, and handoff checks. If a grant or identity is unverified, report the missing requirement and end in read-only scope. Report the result in chat and keep the saved schedule in its approved mode.

## Goal and loop

Follow [Start the goal and loop](../../CONTRIBUTING.md#start-the-goal-and-loop) after the startup checkup. Use this objective for approved delivery. Adjust the issue limit or add an issue URL to resume specific work.

```text
Run one bounded Token Mule delivery segment. Resume actionable assigned work
or a routed fix first, then take eligible work from the shared ready queue.
Use available workers for independent issues within the approved write scope.
Keep one worktree per issue. Hand off each review-ready PR and report why the
segment ended, including any blocking decision or access issue.
```

Count the first review-ready handoff for each issue toward the delivery limit. Use the contributor's issue limit as a cap for the approved work unless they specify a per-segment limit. By default, a segment delivers one batch sized to verified available worker slots, or one issue on a sequential host. Complete the segment at its limit or when the eligible queue is exhausted. With an ongoing delivery grant and unused capacity under any overall limit, start the next bounded segment as soon as more eligible work is available. Use the [hourly loop](../../.agents/skills/token-mule-loop/SKILL.md) to recover interrupted work or restart delivery when the queue refills.

Scheduled delivery requires an explicit write grant for the scheduled executor and a verified, reviewed non-admin GitHub identity. Use read-only monitoring when either is missing. For read-only operation, check one assigned issue or the ready queue and report the next delivery action.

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
