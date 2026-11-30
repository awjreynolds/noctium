# Noctium token mule

Delivery orchestrator for the [Noctium Software Factory](../../CONTRIBUTING.md#noctium-software-factory).

Use [token-mule](../../.agents/skills/token-mule/SKILL.md) from your own trusted checkout after the [startup checkup](../../CONTRIBUTING.md#startup-checkup). The [chief of staff](chief-of-staff.md) prepares the shared ready queue.

## Goal and loop

Follow [Start the goal and loop](../../CONTRIBUTING.md#start-the-goal-and-loop) after the startup checkup. Use this objective for approved delivery. Adjust the issue limit or add an issue URL to resume specific work.

```text
Deliver up to two eligible Noctium issues, one at a time, using the token-mule
skill. Start with actionable owned work or a routed fix. Use the write
permissions I approved for this setup. Hand off each review-ready PR, then
pick the next independent issue. Report any blocking decision or access.
```

Count the first review-ready handoff for each issue toward the delivery limit. Complete the goal at the limit or when the eligible queue is exhausted. Use [token-mule-loop](../../.agents/skills/token-mule-loop/SKILL.md) to check for work every hour.

For a read-only simulation, use this bounded objective on each scheduled pass:

```text
Simulate one Token Mule pass without GitHub writes. Check actionable owned
issues and routed fixes, then the Compact parity and full ready queues.
Verify the next eligible issue and report what you would claim, or report
the verified supply shortfall. Keep an unchanged result quiet.
```

The [Chief of Staff loop](../../.agents/skills/chief-of-staff-loop/SKILL.md) observes the same GitHub ready queue and prepares a refill within its approved scope. A read-only Mule does not publish a GitHub work request.

## Review a PR

Use this when you want review only or your access supports review without delivery.

```text
Review Noctium PR <URL> using verify-fix-merge in read-only scope.
Check the issue, diff and acceptance evidence. Return findings and checks
in chat. Post a GitHub review only if I separately authorize posting.
```
