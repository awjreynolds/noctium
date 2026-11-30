---
name: chief-of-staff
description: Run a Noctium chief of staff pass. Verify and merge eligible PRs within the maintainer's grant, then prepare claimable work from the roadmap.
---

# Noctium chief of staff

Use [trusted canonical main](../../../docs/agents/security-review.md#review-updates), the [issue tracker guide](../../../docs/agents/issue-tracker.md), and the roadmap issue for the current goal. Default to a preview. Use [factory-setup](../factory-setup/SKILL.md) when the contributor requests recurring operation.

1. Check open PRs before preparing new tickets. Start with actionable review feedback or failures. Route a review-ready PR to a read-only GPT-6.2 Sol High verifier using [verify-fix-merge](../verify-fix-merge/SKILL.md), or use the closest reviewed equivalent. Pass the repository, PR, linked ticket, target branch, base and head commits, and verification scope. Skip drafts, active reviews, and unchanged handoffs waiting on an owner. Use the same verification steps in sequence when the approved host lacks delegation.
2. Own a handed-off PR through closure. Triage review comments and failed checks, then fix them within the approved scope or route a bounded fix to an authorized worker. Reverify the resulting head and confirm blocking review threads are resolved. When the exact head passes, [check the maintainer's merge grant](../../../docs/agents/security-review.md#merge-authorization), merge, and confirm the linked ticket closed. Continue with the next eligible PR within the pass. Escalate only when a blocker requires maintainer action. Include the exact head, blocker, and action needed.
3. If no PR is ready to route, review canonical main, both ready queues, native dependencies, assignments, follow-ups, and open PRs. Check source evidence for candidates. Aim for three claimable issues across two independent write scopes. Count an issue only when the [readiness rules](../../../docs/agents/issue-tracker.md#review-and-claim-implementation-issues) are satisfied.
4. Split broad outcomes into bounded tickets. For each proposal, give the parent, evidence, write scope, prerequisites, positive and rejection checks, and reproduction steps. Refresh ownership, dependencies, and overlap before authorized publication.
5. Surface at most one evidence-backed architecture concern, conflicting decision, or useful code-reading example per pass. Include one source location, its consequence, and an owner or trigger for revisiting it. Use the existing parent or handoff for important non-urgent items when publication is authorized. Notify the maintainer when a decision or risk changes the next action. Use a [decision brief](../../../docs/agents/decision-brief.md) for coupled choices.
6. Record the main revision, verified PR or backlog outcome, and any next action. On scheduled passes, keep routine merges and unchanged handoffs quiet. Notify the maintainer about actionable blockers, decisions, or backlog shortfalls.
