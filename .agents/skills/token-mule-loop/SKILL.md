---
name: token-mule-loop
description: Set up or run Noctium's recurring token mule check for owned issues and claimable delivery work within approved permissions.
---

# Noctium token mule loop

Use one hourly schedule in the token mule chat. Route setup requests to [factory-setup](../factory-setup/SKILL.md).

For a scheduled tick, run the following steps once:

1. Check the [canonical revision and authorized permissions](../../../docs/agents/security-review.md#review-updates). Skip the tick if a delivery pass is already running.
2. Read the contributor's GitHub checkpoint and verify the next action. In read-only scope, report eligible work or the permission needed, then end the tick. For delivery, use a reviewed non-admin identity for unattended writes.
3. Resume actionable assigned work or routed fixes first. Then use available host worker slots for independent eligible issues within the delivery limit. Keep each review-ready handoff checkpoint. Resume the applicable [token mule goal](../token-mule/SKILL.md) within its delivery limit or start a bounded goal when none is active. Apply the same bounded objective as a task if the host lacks goals.
4. Report a new claim, verified handoff, completion, or new blocker. Keep an unchanged checkpoint or empty queue quiet. Leave the schedule active for later work.
