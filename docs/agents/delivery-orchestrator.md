# Noctium token mule

Delivery orchestrator for the [Noctium Software Factory](../../CONTRIBUTING.md#noctium-software-factory).

Use [token-mule](../../.agents/skills/token-mule/SKILL.md) from your own trusted checkout after the [startup checkup](../../CONTRIBUTING.md#startup-checkup). The [chief of staff](chief-of-staff.md) prepares the shared ready queue.

## Mode and queue status

Record the requested mode, verified mode (monitoring or delivery), and reason in the Mule chat at setup or on the first tick without this record. For a tick, read the requested scope from the saved prompt. For monitoring, name the reason, such as saved read-only scope, missing scheduled write grant or claim access, or unverified GitHub identity. Repeat the report when the mode or reason changes.

If an eligible issue remains unclaimed, report the issue number and the reason. For blocked work, name the issue and the blocker. For a verified [expired assignment](issue-tracker.md#recycle-expired-assignments), name the issue and preserve the checkpoint for Chief of Staff reconciliation. Treat failed or incomplete reads as unknown. Report confirmed [queue exhaustion](#queue-exhaustion) when the linked checks pass. Report new or changed work and blockers, and keep unchanged results quiet.

## One interactive pass

Run one bounded [Token Mule pass](../../.agents/skills/token-mule/SKILL.md) when the contributor explicitly approves interactive delivery and the grant covers the repository, executor, verified GitHub login, and write scope. Use an identity already available to the chat, including the maintainer's admin login when covered by the grant. Follow the Mule's claim, ownership, verification, and handoff checks. If a grant or identity is unverified, report the missing requirement and end in read-only scope. Report the result in chat and keep the saved schedule in its approved mode.

## Goal and loop

Follow [Start the goal and loop](../../CONTRIBUTING.md#start-the-goal-and-loop) after the startup checkup. Use this objective for approved delivery. Adjust the issue limit or add an issue URL to resume specific work.

```text
Run one coordinating Token Mule pass within the approved limits. Fill each
available worker slot with independent work in the approved scope. Hand off
each review-ready PR immediately and refill its implementation slot. Leave a
checkpoint for interrupted work and report any blocking decision or access.
```

Reserve one place against the contributor's overall limit for each issue being delivered. Convert the reservation into a counted delivery at the first confirmed review-ready handoff. When recovering or routing a fix, reconcile the issue checkpoint with the active worker, reservation and recorded handoff before assigning or freeing a slot. An already handed-off issue uses a worker slot for the fix without consuming another delivery place. Release an unused overall reservation only within the grant after confirming the worker stopped, made no edits, handed off no PR, and recorded the stop for the current assignment. Keep the original dispatch counted against its segment limit.

A segment limits first dispatches within the same coordinating pass. Use the contributor's per-segment limit when specified, the verified host worker capacity by default, or one issue on a sequential host. Keep each admitted issue in its original segment through recovery. When a slot frees and the segment has no remaining dispatch places, start the next bounded segment in the same turn if ongoing delivery is approved and the overall limit allows it. Earlier workers continue in their existing worktrees. Finish a full segment after each admitted issue reaches handoff or a recorded stop. Use the [15-minute loop](../../.agents/skills/token-mule-loop/SKILL.md) to recover interrupted work or restart delivery when the queue refills. Stagger its checks from the Chief of Staff's 15-minute checks; active passes continue between ticks.

Scheduled delivery requires an explicit write grant for the scheduled executor and a verified GitHub login. The grant names the repository, executor, login, issue and branch writes, PR handoff, and delivery limit. Check self-assignment and comment access with that credential. A contributor with approved self-assignment claims directly and confirms sole ownership before editing. Without self-assignment, use the approved comment route to request assignment, then wait for the Chief of Staff to confirm it. A login with admin rights stays within the Mule's granted actions and uses no administration or protection bypass. Use read-only monitoring when the grant or identity is missing. For read-only operation, report the next verified action or use the exhaustion checks below.

### Concurrent scope checks

After recording the proposed scope and reading back sole ownership, refresh relevant live assignment checkpoints and open PRs. Preserve ongoing work. If two pending scopes overlap, authorize the earlier confirmed scope and route the later worker to independent work. If the earlier checkpoint or ownership is unclear, pause the candidate for Chief of Staff reconciliation and preserve both assignments.

Two Mules precheck different issues at the same time and see no overlap. The first records ownership and its write scope, then the second records an overlapping scope. On the refresh, both see the first confirmed checkpoint. The first continues, and the second takes another eligible issue after recording the blocked checkpoint.

## Queue exhaustion

Confirm exhaustion after workers finish and fresh, successful checks show no actionable assigned work, routed fix, or eligible issue in the approved scope. Record `Queue exhausted` in the Mule chat with the checked scope, last handoff if any, and next queue check. Keep ownership and checkpoints for PRs in review. The [Chief of Staff](chief-of-staff.md#goal-and-loop) independently checks and replenishes shared supply.

Record full worker slots as capacity and a reached issue cap as a delivery limit. Report failed or incomplete reads, missing access or claim routes, ambiguous ownership or shared branches, and owner decisions as blockers. When a blocker prevents dispatch, record it as the reason for the idle slot. Continue independent work while blocked issues wait. Keep the schedule active and report the same exhaustion once until eligible work returns.

## Review a PR

Use this when you want review only or your access supports review without delivery.

```text
Review Noctium PR <URL> using verify-fix-merge in read-only scope.
Check the issue, diff and acceptance evidence. Return findings and checks
in chat. Post a GitHub review only if I separately authorize posting.
```
