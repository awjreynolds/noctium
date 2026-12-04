---
name: token-mule-loop
description: Set up or run Noctium's recurring token mule check for owned issues and claimable delivery work within approved permissions.
---

# Noctium token mule loop

Use one hourly schedule in the token mule chat. Route setup requests to [factory-setup](../factory-setup/SKILL.md).

For a scheduled tick, run the following steps once:

1. Check the [canonical revision and authorized permissions](../../../docs/agents/security-review.md#review-updates). Skip the tick if a pass is already running for the same GitHub login.
2. Read the contributor's GitHub checkpoint and verify the next action against current assignments, routed fixes, and the shared ready queue. Honor the saved scope. Require an explicit scheduled write grant and a verified, reviewed non-admin GitHub identity for unattended delivery. In read-only scope or without either requirement, report eligible work or the permission needed and end the tick.
3. With actionable work, resume the interrupted [Token Mule segment](../token-mule/SKILL.md) within its remaining limit. If the chat has no unfinished goal, start a bounded segment within the approved recurring scope and overall limit. Resume assigned work or routed fixes first. Use the bounded objective as a task if the host lacks goals.
4. Report new claims, verified handoffs, completions, or new blockers. On confirmed [queue exhaustion](../../../docs/agents/delivery-orchestrator.md#queue-exhaustion), close any applicable segment and record exhaustion once in this chat. Keep unchanged checkpoints and repeated exhaustion quiet. Leave the schedule active to check again.
