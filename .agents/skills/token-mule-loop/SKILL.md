---
name: token-mule-loop
description: Run an approved recurring Noctium token mule delivery pass. Route setup requests to factory-setup.
---

# Noctium token mule loop

Use one hourly schedule in the token mule chat after [factory-setup](../factory-setup/SKILL.md) verifies delivery access and starts the bounded goal.

For a scheduled tick, run the following steps once:

1. Check the [canonical revision and approved non-admin write identity](../../../docs/agents/security-review.md#review-updates). Skip the tick if a delivery pass is already running. If delivery access was lost, report the blocker once and stop this tick.
2. Read the contributor's GitHub checkpoint and verify the next action. Resume an applicable unfinished [token mule goal](../../../docs/agents/delivery-orchestrator.md#goal-and-loop). Start a new bounded goal under the saved recurring approval when eligible delivery or a work request needs action and the prior goal is complete. Use the same bounded objective as a task when the host lacks goals.
3. Resume actionable owned work or a routed fix first. When owned work waits on review, merge or an external action, verify the next independent issue in the ready queue and claim it within the approved delivery limit. Use [token-mule](../token-mule/SKILL.md) through a review-ready PR handoff. If no eligible issue exists, follow the [GitHub work request protocol](../../../docs/agents/work-requests.md) once and end the tick. A queue report alone does not complete a delivery pass when eligible work and write access are available.
4. Report a new claim, verified handoff, completion or new blocker. Keep unchanged checkpoints and empty queues quiet. Leave the schedule active for later work.
