---
name: implementer-loop
description: Set up or run Noctium's recurring Implementer check for owned issues and claimable delivery work within approved permissions.
---

# Noctium Implementer loop

Use one 15-minute schedule in the Implementer chat, offset from the Orchestrator's 15-minute checks. Route setup requests to [factory-setup](../factory-setup/SKILL.md). The schedule recovers or starts delivery; an active pass keeps working between ticks. Apply the [Implementer mode and queue status](../../../docs/agents/implementer.md#mode-and-queue-status) when reporting a tick result.

For a scheduled tick, run the following steps once:

1. Check the [canonical revision and saved write grant](../../../docs/agents/security-review.md#review-updates). The grant must name the repository, scheduled executor, GitHub login, allowed issue and branch writes, PR handoff, and delivery limit. Keep credentials in the host's existing credential store and out of prompts, delegated tasks, worktrees, and output. Verify the active login with the tool that will write. If a pass already runs for that login, leave it working and end this tick.
2. Read the contributor's checkpoint and verify the next action against current assignments, routed fixes and the shared ready queue. When read-only or missing a verified grant or identity, report eligible work and the exact access gap. Proceed to step 4 for reporting and keep the implementation goal active. Keep repository administration and protection bypass outside Implementer scope.
3. With actionable work, run or resume a bounded [Implementer pass](../implementer/SKILL.md) within the remaining limit. Use the scheduled tool's [claim route](../../../docs/agents/issue-tracker.md#check-self-assignment-access). With verified direct self-assignment, take eligible work in this pass. The Orchestrator handles requested assignments and later PR review. Use the bounded objective as a task if the host lacks goals.
4. Report new claims, handoffs, completion or new blockers. After fresh checks confirm [queue exhaustion](../../../docs/agents/implementer.md#queue-exhaustion), record it once in the role thread in either mode. Close applicable segments during authorized delivery and preserve the implementation goal in read-only mode. Keep unchanged checkpoints quiet and leave the schedule active.
