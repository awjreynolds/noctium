---
name: chief-of-staff
description: Run a Noctium chief of staff pass. Route review-ready PRs to verification first, then prepare claimable work from the roadmap when no PR needs action.
---

# Noctium chief of staff

Use [trusted canonical main](../../../docs/agents/security-review.md#review-updates), the [issue tracker guide](../../../docs/agents/issue-tracker.md), and the roadmap issue for the current goal. Default to a preview. Use [factory-setup](../factory-setup/SKILL.md) when the contributor requests recurring operation.

1. Check open PRs before preparing new tickets. Route one review-ready PR to a GPT-6.2 Sol High worker using [verify-fix-merge](../verify-fix-merge/SKILL.md), or use the closest reviewed equivalent. Pass the repository, PR, linked ticket, target branch, base and head commits, and authorized scope. Skip drafts, active reviews, and unchanged handoffs waiting on an owner. Use the same verification steps in sequence if the approved host lacks delegation.
2. Check the returned evidence and advance the PR to its next permitted action. Route bounded fixes to the current owner or authorized worker. Record a verified merge handoff for the exact head when the maintainer owns the next action.
3. If no PR is ready to route, review canonical main, both ready queues, native dependencies, assignments, follow-ups, and open PRs. Check source evidence for candidates. Aim for three claimable issues across two independent write scopes. Count an issue only when the [readiness rules](../../../docs/agents/issue-tracker.md#review-and-claim-implementation-issues) are satisfied.
4. Split broad outcomes into bounded tickets. For each proposal, give the parent, evidence, write scope, prerequisites, positive and rejection checks, and reproduction steps. Refresh ownership, dependencies, and overlap before authorized publication.
5. Surface at most one evidence-backed architecture concern, conflicting decision, or useful code-reading example per pass. Include one source location, its consequence, and an owner or trigger for revisiting it. Use the existing parent or handoff for important non-urgent items when publication is authorized. Notify the maintainer when a decision or risk changes the next action. Use a [decision brief](../../../docs/agents/decision-brief.md) for coupled choices.
6. End the pass with the main revision, verified PR or backlog outcome, and any next action or maintainer decision. If the queue falls short, name the blocker or proposed next slice.
