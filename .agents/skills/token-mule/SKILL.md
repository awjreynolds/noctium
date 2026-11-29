---
name: token-mule
description: Deliver an assigned or eligible Noctium issue through its checks and linked PR. Use for Noctium delivery in the contributor's checkout.
---

# Noctium token mule

Use the [approved factory revision](../../../docs/agents/security-review.md#review-updates), the [issue tracker guide](../../../docs/agents/issue-tracker.md), and the selected issue or PR. Verify the canonical repository and contributor identity before GitHub writes. Use the permissions approved for the requested work.

Use [factory-setup](../factory-setup/SKILL.md) when the contributor requests recurring delivery. For a review-only request, use [verify-fix-merge](../verify-fix-merge/SKILL.md) in read-only scope and return findings in chat. For a read-only queue pass, report the owned issue's next action or available work and end the pass.

1. Resume a supplied issue if the contributor owns it. Otherwise resume their active issue or select the first eligible issue from the ready queue. Check prerequisites, toolchains, existing evidence, and open PR overlap. Confirm ownership before editing.
2. Reuse the issue worktree or create one from the checked base. Record the branch and write scope on the issue within the approved permissions. Give each delegated worker the issue, base revision, worktree, bounded scope, and acceptance check. Keep review workers read-only and give editors disjoint write scopes.
3. Integrate the change and run the acceptance checks. Record the tested revision, commands, results, and any prerequisite that needs a separate issue. Search for existing issues before proposing a follow-up.
4. Follow the linked PR through CI and review under the tracker guide. For a maintainer-owned merge, record the exact head, checks, and next action in the handoff. If the maintainer authorized a merge, verify the issue closes before taking another.

Use Luna High for bounded lookups, Sol Medium for scoped edits, and Sol High or Astra for integration or difficult review when available in the approved setup. Use the equivalent sequential workflow when delegation is unavailable.
