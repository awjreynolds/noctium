---
name: orchestrator-loop
description: Set up or run Noctium's recurring Orchestrator check for review-ready PRs, waiting handoffs, and backlog changes.
---

# Noctium Orchestrator loop

Use one schedule in the Orchestrator chat, every 15 minutes. The loop coordinates status checks, delegation and authorized actions on returned results. Route setup requests to [factory-setup](../factory-setup/SKILL.md).

For a scheduled tick, run the following steps once:

1. If a pass is already running, leave due queue checks and reporting to that pass and end this tick. Resolve the [canonical revision](../../../docs/agents/security-review.md#review-updates) and confirm the scheduled executor's [approved identity and write scope](../../../docs/agents/security-review.md#orchestrator-write-authorization).
2. Compare compact PR state, head, target, review, conversation and CI signals with the last successful check. Read new or changed GitHub issue comments for [assignment requests](../../../docs/agents/issue-tracker.md#request-an-assignment) each tick, even while PR work is active. Check ready queue, native dependency and [expired assignment](../../../docs/agents/issue-tracker.md#recycle-expired-assignments) signals at least hourly. While review, fixes, or CI keep a pass active, bound waits by the next due signal check. The active pass compares changed claims and queue signals against its checkpoint. Reconcile a confirmed shortfall or verified risk of running out of claimable work alongside PR work. Route feedback, changed checks, missing signals and backlog work through the pass for delegated investigation. Treat rate-limited reads as unknown and retry on a later tick.
3. Resume the existing goal when its next action is available. Otherwise start one bounded [Orchestrator pass](../orchestrator/SKILL.md) when a PR needs work, backlog work is actionable, or a required signal or checkpoint is missing. Treat a verified open PR newly covered by the grant as actionable. Follow submitted merges through closure. Recheck native blockers before assigning requested work. In T3 Code, let the parent thread watch PRs waiting on CI or reviews and keep the scheduled queue checks active. Apply the same bounded objective as a task if the host lacks goals.
4. Leave the schedule active after the pass. Notify the maintainer about actionable blockers and decisions. Keep routine merges and unchanged handoffs quiet. Report ready queue shortfalls as follows:
   - When a successful queue check first confirms a shortfall, record it as open in the checkpoint and alert the maintainer promptly, even on a read-only pass. Include the verified claimable count, target, and next action, with the specific approval or capability needed if blocked. Record each alert time.
   - Keep the shortfall open across ticks, including after a failed read. Alert again if the queue falls to zero or the required action changes. For an unchanged shortfall, send a reminder on the first successful queue check at least one hour after the last alert. Keep intervening ticks quiet when no report is due, and reserve an all-clear for when no blockers remain.
   - Close the shortfall in the checkpoint and report recovery once a successful queue check confirms the target is met.
