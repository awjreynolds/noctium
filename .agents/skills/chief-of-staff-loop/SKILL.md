---
name: chief-of-staff-loop
description: Set up or run Noctium's recurring chief of staff check for review-ready PRs, waiting handoffs, and backlog changes.
---

# Noctium chief of staff loop

Use one schedule in the chief of staff chat, every 15 minutes. Route setup requests to [factory-setup](../factory-setup/SKILL.md).

For a scheduled tick, run the following steps once:

1. Check the [canonical revision and authorized permissions](../../../docs/agents/security-review.md#review-updates). Skip the tick if a pass is already running.
2. Read open PRs, head revisions, review and CI state, and saved handoffs. Check for a new PR, a changed head, or feedback or approval that unblocks the next action. Reuse a verified handoff while the head and its relevant inputs match. When no PR needs action, compare the ready queue and open dependencies with the last pass.
3. Resume the existing goal when its next action is available. Otherwise start one bounded [chief of staff pass](../chief-of-staff/SKILL.md) when a PR needs work or the backlog needs attention after a prerequisite or ownership change. Apply the same bounded objective as a task if the host lacks goals.
4. Leave the schedule active after the pass. Report material changes or a decision the owner needs to make. Keep an unchanged queue or handoff quiet.
