---
name: factory-setup
description: Set up Noctium's chief of staff or token mule. Review the selected role, verify the host, and start its approved goal and recurring loop.
---

# Noctium factory setup

1. Identify the requested role and scope. Use a trusted checkout of canonical `main`, including its checked-in skills. Follow the [factory security review](../../../docs/agents/security-review.md) if setup needs new repository trust, hooks, plugins, or permissions. Wait for authorization before enabling the affected capability.
2. Run the [startup checkup](../../../CONTRIBUTING.md#startup-checkup) in the trusted checkout. Verify discovery on the chosen host and record the [versions](../../../docs/agents/versions.md), GitHub access, and hooks. For a setup-only request, finish when the checkup is verified.
3. For approved recurring work, use the [chief of staff objective](../../../docs/agents/chief-of-staff.md#goal-and-loop) and [15-minute loop](../chief-of-staff-loop/SKILL.md), or the [token mule objective](../../../docs/agents/delivery-orchestrator.md#goal-and-loop) and [hourly loop](../token-mule-loop/SKILL.md). Resume an existing goal only if its scope applies. Create the requested bounded goal when the chat has no unfinished goal.
4. Create or update one recurring schedule in the role's chat. Have the saved prompt use the loop skill from trusted `main` for one scheduled tick within the authorized scope. For Chief of Staff delivery, verify the approved login, write capabilities and an approved sub-agent launch from the scheduled executor. Record its [write grant](../../../docs/agents/security-review.md#chief-of-staff-write-authorization). For scheduled Token Mule delivery, require a separate explicit write grant for the scheduled executor and verify its reviewed non-admin GitHub identity. Keep a read-only schedule in monitoring scope unless the contributor approves scheduled delivery. Report any missing delivery capability. Verify the active state, cadence, and destination.
5. Start the first pass once. Later ticks skip an in-progress pass and use the role's loop instructions. Report the goal state, verified schedule, permissions, and first result. Where the host lacks a goal feature, use the objective as a bounded task. Where scheduling or a required permission is unavailable, report the exact missing capability.
