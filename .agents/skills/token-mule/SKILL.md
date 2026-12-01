---
name: token-mule
description: Deliver a Noctium issue through acceptance checks and a review-ready PR handoff, or resume a routed fix in the contributor's checkout.
---

# Noctium token mule

Use [trusted canonical main](../../../docs/agents/security-review.md#review-updates), the [issue tracker guide](../../../docs/agents/issue-tracker.md), and the selected issue or PR. Verify the canonical repository and contributor identity before GitHub writes. Use the permissions approved for the requested work.

Use [factory-setup](../factory-setup/SKILL.md) when the contributor requests recurring delivery. For a review-only request, use [verify-fix-merge](../verify-fix-merge/SKILL.md) in read-only scope and return findings in chat. For a read-only queue pass, report the owned issue's next action or available work and end the pass.

1. For delivery from the queue, [check the active GitHub identity and claim permissions](../../../docs/agents/issue-tracker.md#check-claim-access). Resume actionable owned work or a routed fix first. Otherwise choose an eligible ready issue and claim it by assignment or by the approved label path. Check prerequisites, toolchains, existing evidence, open PR overlap, and the delivery route. Confirm ownership before editing.
2. Reuse the issue worktree or create one from the checked base. Record the branch and write scope on the issue when authorized. With label-only access, keep that checkpoint locally and include it in the PR. Give each delegated worker the issue, base revision, worktree, bounded scope, and acceptance check. Keep review workers read-only and give editors disjoint write scopes.
3. Integrate the change and run the acceptance checks. Record the tested revision, commands, results, and any prerequisite that needs a separate issue. Search for existing issues before proposing a follow-up.
4. Hand a review-ready PR to the Chief of Staff under the [tracker guide](../../../docs/agents/issue-tracker.md#pull-requests). Record the linked issue, exact head, acceptance evidence, CI state, and next action. Keep the claim and checkpoint. Take the next independent issue within the delivery limit. If the Chief of Staff routes a fix back, resume it from the checkpoint and hand off the new head after verification.

Use Luna High for bounded lookups, Sol Medium for scoped edits, and Sol High or Astra for integration or difficult review when available in the approved setup. Use the equivalent sequential workflow when delegation is unavailable.
