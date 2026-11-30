---
name: chief-of-staff
description: Run a Noctium chief of staff pass. Route review-ready PRs and prepare claimable work from the active roadmap.
---

# Noctium chief of staff

Use [trusted canonical main](../../../docs/agents/security-review.md#review-updates), the [issue tracker guide](../../../docs/agents/issue-tracker.md), and the roadmap issue for the current goal. Default to a preview. Use [factory-setup](../factory-setup/SKILL.md) when the contributor requests recurring operation.

1. Check open PRs before preparing new tickets. Route one review-ready PR to a GPT-6.2 Sol High worker using [verify-fix-merge](../verify-fix-merge/SKILL.md), or use the closest reviewed equivalent. Pass the repository, PR, linked ticket, target branch, base and head commits, and authorized scope. Skip drafts, active reviews, and unchanged handoffs waiting on an owner. Use the same verification steps in sequence if the approved host lacks delegation.
2. Check the returned evidence and advance the PR to its next permitted action. Route bounded fixes to the current owner or authorized worker. Record a verified merge handoff for the exact head when the maintainer owns the next action.
3. Reconcile claimable work after claims, closures, or prerequisite changes and whenever supply is below its target. Continue replenishing while PRs wait for review or CI. Review the active roadmap, ready queue, native dependencies, assignments and open PRs. Count only unassigned issues that meet the [readiness rules](../../../docs/agents/issue-tracker.md#review-and-claim-implementation-issues). Use the target set for the delivery phase or start at three across two independent write scopes. Adjust the target for recent claims and time until the next refill.
4. Map the active roadmap to bounded delivery tickets. Reuse matching leaves. Split uncovered work by observable result and write scope. Record genuine prerequisites on waiting tickets and keep the next independent leaves available. Give each leaf its parent, evidence, write scope, prerequisites, positive and rejection checks, and reproduction steps. Refresh ownership, dependencies and overlap before authorized publication. If the current scope permits only reads, prepare the next refill for the maintainer.
5. Surface at most one evidence-backed architecture concern, conflicting decision, or useful code-reading example per pass. Include one source location, its consequence, and an owner or trigger for revisiting it. Use the existing parent or handoff for important non-urgent items when publication is authorized. Notify the maintainer when a decision or risk changes the next action. Use a [decision brief](../../../docs/agents/decision-brief.md) for coupled choices.
6. End the pass with the main revision, verified PR or backlog outcome, and any next action or maintainer decision. If the queue falls short, name the blocker or proposed next slice.
