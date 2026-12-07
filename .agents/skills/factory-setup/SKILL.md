---
name: factory-setup
description: Set up Noctium's Orchestrator or Implementer. Review the selected role, verify the host, and start its approved goal and recurring loop.
---

# Noctium factory setup

1. Identify the requested role and scope. Use a trusted checkout of canonical `main`, including its checked-in skills. Follow the [factory security review](../../../docs/agents/security-review.md) if setup needs new repository trust, hooks, plugins, or permissions. Wait for authorization before enabling the affected capability.
2. Run the [startup checkup](../../../CONTRIBUTING.md#startup-checkup) in the trusted checkout. Verify discovery on the chosen host and record the [versions](../../../docs/agents/versions.md), GitHub access, and hooks. For a setup-only request, finish when the checkup is verified.
3. For one-time delivery, follow [one interactive pass](../../../docs/agents/implementer.md#one-interactive-pass) and report its result. For approved recurrence, use the [Orchestrator objective](../../../docs/agents/orchestrator.md#goal-and-loop) and [loop](../orchestrator-loop/SKILL.md), or the [Implementer objective](../../../docs/agents/implementer.md#goal-and-loop) and [loop](../implementer-loop/SKILL.md). Resume a goal when its scope applies. Use a bounded task on hosts without goals.
4. Follow the [host setup and schedule migration](../../../CONTRIBUTING.md#start-the-goal-and-loop). Create or update one 15-minute task in the selected role thread. The saved prompt loads trusted canonical `main` and runs one tick. Offset from another active role schedule on the same host when configuring both. For the Orchestrator, verify the [write grant](../../../docs/agents/security-review.md#orchestrator-write-authorization) and approved delegation from the scheduled executor. For delivery, verify the executor's [Implementer grant](../../../docs/agents/implementer.md#goal-and-loop) and [claim route](../../../docs/agents/issue-tracker.md#check-self-assignment-access). Use monitoring when identity or the recurring grant is missing.
5. Start the first pass once through the actual executor. Later ticks skip an in-progress pass. Report the role, schedule, verified permissions, [claim route and mode](../../../docs/agents/implementer.md#mode-and-queue-status) for Implementers, and first result. Report the specific capability missing if part of setup is blocked.
