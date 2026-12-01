# Noctium token mule

Delivery orchestrator for the [Noctium Software Factory](../../CONTRIBUTING.md#noctium-software-factory).

Use [token-mule](../../.agents/skills/token-mule/SKILL.md) from your own trusted checkout after the [startup checkup](../../CONTRIBUTING.md#startup-checkup). The [chief of staff](chief-of-staff.md) prepares the shared ready queue.

## Goal and loop

Follow [Start the goal and loop](../../CONTRIBUTING.md#start-the-goal-and-loop) after the startup checkup. Use this objective for approved delivery. Adjust the issue limit or add an issue URL to resume specific work.

```text
Run a bounded Token Mule delivery pass. Start with actionable assigned work
or a routed fix. Ask the host for available workers and use them for independent
eligible issues under the approved write scope. Keep one worktree per issue.
Hand off each review-ready PR. Report any blocking decision or access.
```

Count the first review-ready handoff for each issue toward the delivery limit. Use the contributor’s issue limit when supplied. Otherwise deliver one batch sized to verified available worker slots, or one issue on a sequential host. Complete the goal at the limit or when the eligible queue is exhausted. Use [token-mule-loop](../../.agents/skills/token-mule-loop/SKILL.md) to check for work every hour.

For read-only operation, use a bounded goal to check one assigned issue or the ready queue and report the next delivery action.

## Review a PR

Use this when you want review only or your access supports review without delivery.

```text
Review Noctium PR <URL> using verify-fix-merge in read-only scope.
Check the issue, diff and acceptance evidence. Return findings and checks
in chat. Post a GitHub review only if I separately authorize posting.
```
