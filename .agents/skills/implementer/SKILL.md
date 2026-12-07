---
name: implementer
description: Claim a ready Noctium issue with the contributor's approved GitHub access, resume assigned work or a routed fix, and deliver a tested PR from a local worktree or independent contributor checkout.
---

# Noctium Implementer

Use [trusted canonical main](../../../docs/agents/security-review.md#review-updates), the [issue tracker guide](../../../docs/agents/issue-tracker.md), and the selected issue or PR. Verify the canonical repository, contributor identity, and write grant before GitHub writes. Use read-only scope whenever the grant or identity is unverified.

Use [factory-setup](../factory-setup/SKILL.md) when the contributor requests recurring delivery. For a review-only request, use [verify-fix-merge](../verify-fix-merge/SKILL.md) in read-only scope and return findings in chat. For a read-only queue pass, report the owned issue's next action or available work and end the pass.

1. Coordinate one claiming executor per GitHub login. Resume a routed fix, supplied issue, or assignment without an active worker first. Reconcile any interrupted claim from its checkpoint. For a free slot, use the [claim route](../../../docs/agents/issue-tracker.md#check-self-assignment-access) supported by the active tool and grant. Check toolchains and evidence for the candidate before claiming.
2. Serialize claims in shared queue order. Confirm host capacity before claiming. Use a read-only standby worker if available capacity requires a launch, or deliver sequentially when delegation is unavailable. With approved self-assignment, claim the eligible issue directly and proceed in the same pass once ownership and scope are confirmed. Approval for the route covers eligible issues within the grant. Use the [assignment request route](../../../docs/agents/issue-tracker.md#request-an-assignment) when direct assignment is unavailable and comment access is approved. End standby for a pending or failed claim and continue eligible independent work.
3. Record the assignment event and proposed scope on the issue, then [refresh overlapping scopes](../../../docs/agents/implementer.md#concurrent-scope-checks) before edits. Give each worker the issue, branch, worktree, trusted policy revision, source base, scope and acceptance checks. A local T3 child receives the same work order as an independent Implementer. Start the child from the intended committed base in a worktree and keep credentials in the host.
4. Integrate the change and run the acceptance checks. Record the tested revision, commands, results, and any prerequisite that needs a separate issue. Search for existing issues before proposing a follow-up.
5. Recheck the assignment event and grant before ownership writes, pushes and PR handoff. If either changed, stop the affected worker and preserve its checkpoint. Hand off under the [PR workflow](../../../docs/agents/issue-tracker.md#pull-requests). After GitHub confirms the linked review-ready PR and its exact-head issue checkpoint, free the worker slot and keep the assignment through review. Resume a routed fix on the same PR and verify the changed head.
6. Refill freed slots in the same turn within the [delivery limit](../../../docs/agents/implementer.md#goal-and-loop). Record verified [exhaustion or blockers](../../../docs/agents/implementer.md#queue-exhaustion). Leave an approved [loop](../implementer-loop/SKILL.md) active for recovery or new work.

Use Luna High for bounded lookups, Sol Medium for scoped edits, and Sol High or Astra for integration or difficult review when available in the approved setup. Use the equivalent sequential workflow when delegation is unavailable.
