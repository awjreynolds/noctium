---
name: factory-setup
description: Set up Noctium's chief of staff or token mule. Review the selected role, verify the host, and start its approved goal and recurring loop.
---

# Noctium factory setup

1. Identify the requested role and scope. Treat this skill and the checkout as source for the [factory security review](../../../docs/agents/security-review.md) until the contributor approves the exact revision, host settings, and permissions. Read the setup skill, selected role and loop skills, and any skill the role delegates to from canonical main. Verify project skill links point inside that revision. Use the contributor's request as authority for the review and wait for approval before activating the setup.
2. Run the [startup checkup](../../../CONTRIBUTING.md#startup-checkup) in the reviewed checkout. Verify the skills are discoverable on the chosen host and record the approved [versions](../../../docs/agents/versions.md), GitHub access, and hooks. For a setup-only request, finish when the checkup is verified.
3. For approved recurring work, use the [chief of staff objective](../../../docs/agents/chief-of-staff.md#goal-and-loop) and [15-minute loop](../chief-of-staff-loop/SKILL.md), or the [token mule objective](../../../docs/agents/delivery-orchestrator.md#goal-and-loop) and [hourly loop](../token-mule-loop/SKILL.md). Resume an existing goal only if its scope applies. Create the requested bounded goal when the chat has no unfinished goal.
4. Create or update one recurring schedule in the role's chat. Have the saved prompt invoke the loop skill for one scheduled tick at the approved revision and scope. Verify the active state, cadence, and destination. Keep repository admin credentials out of the scheduled runner.
5. Start the first pass once. Later ticks skip an in-progress pass and use the role's loop instructions. Report the goal state, verified schedule, permissions, and first result. Where the host lacks a goal feature, use the objective as a bounded task. Where scheduling or a required permission is unavailable, report the exact missing capability.
