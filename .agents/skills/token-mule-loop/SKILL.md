---
name: token-mule-loop
description: Set up or run Noctium's recurring token mule check for owned issues and claimable delivery work within approved permissions.
---

# Noctium token mule loop

Use one 15-minute schedule in the token mule chat, offset from the Chief of Staff's 15-minute checks. Route setup requests to [factory-setup](../factory-setup/SKILL.md). The schedule recovers or starts delivery; an active pass keeps working between ticks. Apply the [Mule mode and queue status](../../../docs/agents/delivery-orchestrator.md#mode-and-queue-status) when reporting a tick result.

For a scheduled tick, run the following steps once:

1. Check the [canonical revision and saved write grant](../../../docs/agents/security-review.md#review-updates). The grant must name the repository, scheduled executor, GitHub login, allowed issue and branch writes, PR handoff, and delivery limit. Keep credentials in the host's existing credential store and out of prompts, delegated tasks, worktrees, and output. Verify the active login with the tool that will write. If a pass already runs for that login, leave it working and end this tick.
2. Read the contributor's checkpoint and verify the next action against current assignments, routed fixes, and the shared ready queue. In read-only scope, or when the grant or identity is unverified, apply the mode and queue status rules to report new or changed eligible work and the exact access gap. Continue to step 5 only if exhaustion is confirmed; otherwise end the tick without closing an implementation goal. Keep repository administration and protection bypass outside Mule scope even when the login has those rights.
3. With actionable work, resume the interrupted [Token Mule segment](../token-mule/SKILL.md) within its remaining limit or start a bounded segment when none is active. Begin with assigned work or a routed fix. For unassigned work, follow the [self-assignment access and request route](../../../docs/agents/issue-tracker.md#check-self-assignment-access): use an approved add-assignees operation and confirm sole ownership before editing; if denied, post one assignment request only with approved comment access and wait for the Chief of Staff's confirmed assignment. Keep one pending request per contributor. Treat a denied claim without an approved request route as an access blocker; continue only with other work the contributor owns or is authorized to claim. Use the bounded objective as a task if the host lacks goals.
4. Fill available independent worker slots in shared queue order. A review-ready PR and its exact-head checkpoint free the delivery slot; keep its issue assigned through Chief review. Refill each freed slot in the same turn with the next eligible issue within the grant.
5. Report new claims, handoffs, completion, or new blockers. After fresh checks confirm [queue exhaustion](../../../docs/agents/delivery-orchestrator.md#queue-exhaustion), record it once in this chat in both modes. Close any applicable segment only during authorized delivery; preserve the implementation goal in read-only mode. Keep unchanged checkpoints and repeated exhaustion quiet. Leave the schedule active for the next check.
