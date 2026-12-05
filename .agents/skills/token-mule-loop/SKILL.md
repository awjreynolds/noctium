---
name: token-mule-loop
description: Set up or run Noctium's recurring token mule check for owned issues and claimable delivery work within approved permissions.
---

# Noctium token mule loop

Use one hourly schedule in the token mule chat. Route setup requests to [factory-setup](../factory-setup/SKILL.md). Apply the [Mule mode and queue status](../../../docs/agents/delivery-orchestrator.md#mode-and-queue-status) when reporting any tick result.

For a scheduled tick, run the following steps once:

1. Check the [canonical revision and authorized permissions](../../../docs/agents/security-review.md#review-updates). Skip the tick if a pass is already running for the same GitHub login.
2. Read the contributor's GitHub checkpoint and verify the next action against current assignments, routed fixes, and the shared ready queue. Honor the saved scope. Require an explicit scheduled write grant and a verified, reviewed non-admin GitHub identity for unattended delivery. In read-only scope or without either requirement, use the mode and queue status rules for the result. If exhaustion is confirmed, continue to step 4. For other read-only outcomes, report new or changed eligible work or a new blocker such as missing permission, then end the tick.
3. With actionable work, use [Token Mule](../token-mule/SKILL.md) to resume the interrupted segment within its remaining limit or start a bounded delivery pass if the chat has no unfinished goal. Keep available worker slots filled and refill each freed slot in the same turn within the approved recurring scope and overall limit. Use the bounded objective as a task if the host lacks goals.
4. Report new claims, verified handoffs, completions, or new blockers. After fresh checks confirm [queue exhaustion](../../../docs/agents/delivery-orchestrator.md#queue-exhaustion), record it once in the Mule chat in both modes. Close any applicable segment only during authorized delivery. In read-only mode, preserve the implementation goal. Keep unchanged checkpoints and repeated exhaustion quiet. Leave the schedule active to check again.
