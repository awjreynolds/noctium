---
name: token-mule-loop
description: Set up or run Noctium's recurring token mule check for owned issues and claimable delivery work within approved permissions.
---

# Noctium token mule loop

Use one hourly schedule in the token mule chat. Route setup requests to [factory-setup](../factory-setup/SKILL.md).

For a scheduled tick, run the following steps once:

1. Check the [canonical revision and authorized permissions](../../../docs/agents/security-review.md#review-updates). Skip the tick if a delivery pass is already running.
2. Read the contributor's GitHub checkpoint and verify the next action. Resume an applicable [token mule goal](../../../docs/agents/delivery-orchestrator.md#goal-and-loop) within its limit, or start the next bounded goal under the saved recurring approval. Apply the same bounded objective as a task if the host lacks goals.
3. In read-only simulation, check actionable owned issues and routed fixes, then the Compact parity and full ready queues. Verify state, assignees, prerequisites, native blockers and overlapping work. Record the issue the Mule would take and the evidence, or record a verified supply shortfall. Complete this bounded pass without GitHub writes. The Chief of Staff detects a shortage through its own GitHub ready-queue check.
4. In delivery scope, use a reviewed non-admin identity for unattended writes. Resume one owned issue or routed fix when its next action is available and worktree ownership is clear. Keep each review-ready handoff checkpoint. When all owned work waits on review, merge, or another external action, take the next independent eligible issue if self-claim access is verified.
5. Report a changed simulation result, new claim, verified handoff, completion, or new blocker. Keep unchanged checkpoints and empty queues quiet. Leave the schedule active for later work.
