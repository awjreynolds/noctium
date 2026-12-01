---
name: token-mule-loop
description: Set up or run Noctium's recurring token mule check for owned issues and claimable delivery work within approved permissions.
---

# Noctium token mule loop

Use one hourly schedule in the token mule chat. Route setup requests to [factory-setup](../factory-setup/SKILL.md).

For a scheduled tick, run the following steps once:

1. Check the [canonical revision and authorized permissions](../../../docs/agents/security-review.md#review-updates). Skip the tick if a delivery pass is already running.
2. Check the contributor's assigned issues and owned claim labels. For approved delivery, use a reviewed non-admin identity for unattended writes and [check what it may write](../../../docs/agents/issue-tracker.md#check-claim-access). In read-only scope, report eligible work or the missing capability, then end the tick.
3. Resume one owned issue or routed fix when its next action is available and worktree ownership is clear. Keep each review-ready handoff checkpoint. When all owned work waits on review, merge, or another external action, take the next independent eligible issue using whichever claim path the scheduled grant covers. Resume the applicable [token mule goal](../token-mule/SKILL.md) within its delivery limit or start a bounded goal when none is active. Apply the same bounded objective as a task if the host lacks goals.
4. Report a new claim, verified handoff, completion, or new blocker. Keep an unchanged checkpoint or empty queue quiet. Leave the schedule active for later work.
