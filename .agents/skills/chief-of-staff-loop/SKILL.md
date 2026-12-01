---
name: chief-of-staff-loop
description: Set up or run Noctium's recurring chief of staff check for review-ready PRs, waiting handoffs, and backlog changes.
---

# Noctium chief of staff loop

Use one schedule in the chief of staff chat, every 15 minutes. Route setup requests to [factory-setup](../factory-setup/SKILL.md).

For a scheduled tick, run the following steps once:

1. Skip the tick if a pass is already running. Resolve the [canonical revision](../../../docs/agents/security-review.md#review-updates) and confirm the scheduled executor's [approved identity and write scope](../../../docs/agents/security-review.md#chief-of-staff-write-authorization).
2. Read compact PR state, head, target, review, conversation and CI signals before fetching full bodies, diffs, or history. Compare with the last successful check. Read new or changed GitHub issue comments for [assignment requests](../../../docs/agents/issue-tracker.md#request-an-assignment) each tick, even while PR work is active. New PR feedback and changed checks also count. Expand new or changed items and reconcile the ready queue and native dependencies at least hourly. Reconcile [expired assignments](../../../docs/agents/issue-tracker.md#recycle-expired-assignments) during that pass even when PR work is pending. Expand immediately when a required signal is missing or the checkpoint is unavailable. Treat rate-limited reads as unknown and retry on a later tick.
3. Resume the existing goal when its next action is available. Otherwise start one bounded [chief of staff pass](../chief-of-staff/SKILL.md) when a PR needs work or backlog reconciliation identifies a change. Treat a verified open PR newly covered by the grant as actionable. Follow submitted merges through closure. Reverify native blockers before a claim. Apply the same bounded objective as a task if the host lacks goals.
4. Leave the schedule active after the pass. Notify the maintainer about actionable blockers, decisions, or backlog shortfalls. Keep routine merges and unchanged handoffs quiet.
