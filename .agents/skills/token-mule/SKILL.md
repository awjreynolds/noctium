---
name: token-mule
description: Deliver a Noctium issue through acceptance checks and a review-ready PR handoff, or resume a routed fix in the contributor's checkout.
---

# Noctium token mule

Use [trusted canonical main](../../../docs/agents/security-review.md#review-updates), the [issue tracker guide](../../../docs/agents/issue-tracker.md), and the selected issue or PR. Verify the canonical repository and contributor identity before GitHub writes. Use the permissions approved for the requested work.

Use [factory-setup](../factory-setup/SKILL.md) when the contributor requests recurring delivery. For a review-only request, use [verify-fix-merge](../verify-fix-merge/SKILL.md) in read-only scope and return findings in chat. For a read-only queue pass, report the owned issue's next action or available work and end the pass.

1. Check issues assigned to the verified GitHub login and their checkpoints. Resume supplied work, a routed fix, or an assigned issue without an active worker first. Otherwise [check self-assignment and comment access](../../../docs/agents/issue-tracker.md#check-self-assignment-access) and identify eligible ready work. Check prerequisites, toolchains, existing evidence, and open PR overlap. Confirm ownership before editing.
2. Coordinate one pass per GitHub login. Ask the host for available worker slots and fill them with eligible issues with independent prerequisites and write scopes, within the approved delivery scope. Confirm each worker started before claiming its issue. If the host offers no capacity query, use successful launches to establish capacity. If delegation is unavailable, deliver sequentially. The Mule serializes [claims or requests](../../../docs/agents/issue-tracker.md#request-an-assignment). Give each assigned worker one issue, branch, worktree, base, scope, and acceptance check. Recheck the active assignment before dispatch or resuming edits.
3. Integrate the change and run the acceptance checks. Record the tested revision, commands, results, and any prerequisite that needs a separate issue. Search for existing issues before proposing a follow-up.
4. Recheck the active assignment before ownership writes, pushes and PR handoff. If it expired or moved, stop and preserve the local checkpoint for the Chief of Staff. Hand a review-ready PR to the Chief of Staff under the [tracker guide](../../../docs/agents/issue-tracker.md#pull-requests). Record the linked issue, exact head, acceptance evidence, CI state, and next action. Keep the assignment and checkpoint. Take the next independent issue within the delivery limit. If the Chief of Staff routes a fix back, resume it from the checkpoint and hand off the new head after verification.

Use Luna High for bounded lookups, Sol Medium for scoped edits, and Sol High or Astra for integration or difficult review when available in the approved setup. Use the equivalent sequential workflow when delegation is unavailable.
