---
name: chief-of-staff-loop
description: Set up or run Noctium's recurring chief of staff check for review-ready PRs, waiting handoffs, and backlog changes.
---

# Noctium chief of staff loop

Use one schedule in the chief of staff chat, every 15 minutes. Route setup requests to [factory-setup](../factory-setup/SKILL.md).

For a scheduled tick, run the following steps once:

1. Check the [canonical revision and authorized permissions](../../../docs/agents/security-review.md#review-updates). Skip the tick if a pass is already running.
2. Read compact PR state, head, target, review and CI signals before fetching full bodies, diffs, or issue history. Compare with the last successful check. A changed check or review on the same head counts. Expand new or changed items. Reconcile the ready queue and native dependencies after claims, closures or moved prerequisites and at least hourly. Expand immediately when a required signal is missing or the checkpoint is unavailable. Treat rate-limited reads as unknown and retry on a later tick.
3. Resume the existing goal when its next action is available. Otherwise start one bounded [chief of staff pass](../chief-of-staff/SKILL.md) when a PR needs work or claimable supply falls below its target. Replenish work even when PRs are waiting. Reverify native blockers before a claim. Apply the same bounded objective as a task if the host lacks goals.
4. Leave the schedule active after the pass. Report material changes or a decision the owner needs to make. Keep an unchanged queue or handoff quiet.
