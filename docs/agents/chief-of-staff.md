# Noctium chief of staff

The maintainer uses [chief-of-staff](../../.agents/skills/chief-of-staff/SKILL.md) to move review-ready PRs toward closure and keep [token mules](delivery-orchestrator.md) supplied with ready issues. Complete the [startup checkup](../../CONTRIBUTING.md#startup-checkup) before starting this role.

## Goal and loop

Open the trusted checkout within the approved scope. Choose GPT-6.2 Sol High or an available planning model. Follow [Start the goal and loop](../../CONTRIBUTING.md#start-the-goal-and-loop) with this objective. Add a roadmap issue link to focus the pass.

```text
Run one Noctium chief of staff pass using the chief-of-staff skill.
Check the PR queue first. Own handed-off PRs through review, scoped fixes,
authorized merge, and linked-issue closure. Reconcile verified queue
shortfalls alongside PR work using the approved queue target. Report any
shortfall or blocker that needs the maintainer.
```

Use [chief-of-staff-loop](../../.agents/skills/chief-of-staff-loop/SKILL.md) to check the PR queue every 15 minutes and the ready queue at least hourly. The Chief of Staff verifies readiness, records native dependencies, and replenishes the shared queue within the approved write grant.

## Queue supply

Use the approved queue target when configured, or three claimable issues across two independent write scopes by default. Use GitHub assignees for ownership and readiness labels to find candidates. Count an issue only when the [readiness rules](issue-tracker.md#review-and-claim-implementation-issues) are satisfied.

Compare verified claims and closures with the last successful checkpoint. Claims show how fast the queue is draining. For closures, check which dependent issues became eligible. Use known free worker slots from existing checkpoints and pending per-issue [Mule assignment requests](issue-tracker.md#request-an-assignment) to anticipate demand. Count each prospective claim once, including tickets already held for a request. GitHub logins identify contributors, whose worker capacity varies.

Refill within the approved scope and limits when supply falls below target or recent verified claim pace or known demand would use the buffer before the next due check. Size the refill to meet the approved target at that check, using projected eligible supply after verified demand. Treat missing demand signals as unknown. Use the ordinary verified supply check when demand lacks evidence for an early refill.
