# Noctium token mule

Delivery orchestrator for the [Noctium Software Factory](../../CONTRIBUTING.md#noctium-software-factory).

Use [token-mule](../../.agents/skills/token-mule/SKILL.md) from your own trusted checkout after the [startup checkup](../../CONTRIBUTING.md#startup-checkup). The [chief of staff](chief-of-staff.md) prepares the shared ready queue.

## Goal and loop

Follow [Start the goal and loop](../../CONTRIBUTING.md#start-the-goal-and-loop) after the startup checkup. Use this objective for approved delivery. Adjust the issue limit or add an issue URL to resume specific work.

```text
Deliver up to two eligible Noctium issues, one at a time, using the token-mule
skill. Start with my active issue if I have one. Use the write permissions I
approved for this setup. Merge only within my separate authorization.
Verify closures or queue exhaustion. If a maintainer owns the merge, finish
at a verified PR handoff. Report any blocking decision or access.
```

Take the next eligible issue after a verified closure, within the goal's limit. Complete the goal at the delivery limit, a verified maintainer handoff, or verified queue exhaustion. Use [token-mule-loop](../../.agents/skills/token-mule-loop/SKILL.md) to check for work every hour.

For read-only operation, use a bounded goal to check one assigned issue or the ready queue and report the next delivery action.

## Review a PR

Use this when you want review only or your access supports review without delivery.

```text
Review Noctium PR <URL> using verify-fix-merge in read-only scope.
Check the issue, diff and acceptance evidence. Return findings and checks
in chat. Post a GitHub review only if I separately authorize posting.
```
