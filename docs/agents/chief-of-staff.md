# Noctium chief of staff

The maintainer uses [chief-of-staff](../../.agents/skills/chief-of-staff/SKILL.md) to move review-ready PRs toward closure and keep [token mules](delivery-orchestrator.md) supplied with ready issues. Complete the [startup checkup](../../CONTRIBUTING.md#startup-checkup) before starting this role.

## Goal and loop

Open the trusted checkout within the approved scope. Choose GPT-6.2 Sol High or an available planning model. Follow [Start the goal and loop](../../CONTRIBUTING.md#start-the-goal-and-loop) with this objective. Add a roadmap issue link to focus the pass.

```text
Run one Noctium chief of staff pass using the chief-of-staff skill.
Check the PR queue first. Move one eligible PR to a verified handoff,
authorized merge, or concrete blocker. If no PR is ready to route, verify
the backlog and aim for three claimable issues across two independent write
scopes. Report any shortfall or maintainer decision.
```

Use [chief-of-staff-loop](../../.agents/skills/chief-of-staff-loop/SKILL.md) to check the PR queue every 15 minutes.
