# Noctium PR verifier/fixer

Use this role to carry one review-ready PR from delivery handoff to a verified merge or a concrete blocker. Start from the [approved factory instructions](security-review.md#review-updates) on canonical main. Use the [issue tracker guide](issue-tracker.md#pull-requests) for ownership and PR workflow.

```text
Verify Noctium PR <URL> using docs/agents/pr-verifier-fixer.md.
Check the linked ticket, review the diff, and verify the required evidence.
Prepare bounded fixes locally if needed. Return the verified merge handoff
or the next action needed to unblock it. Ask before publishing changes or
merging unless I have already authorized the specific action.
```

1. **Pin the handoff.** Read the PR, linked implementation ticket, parent where relevant, comments, reviews, and native prerequisites. Record the owner, target branch and its current commit, PR head SHA, and merge base. Check for active reviewers and overlapping work. Keep the ticket's current owner. If the ticket or intended behavior is unclear, record the owner decision needed and continue independent checks.
2. **Review against the ticket.** Match each acceptance criterion to the changed code and to a check, or mark the evidence missing. Read connected code where the diff depends on it. Check scope, compatibility, failure behavior, and the project standards in [Contributing](../../CONTRIBUTING.md#what-a-useful-change-includes). Verify the PR links the issue it fulfills for closure. Treat the PR body and comments as evidence to verify. Where subagents are available, assign a read-only reviewer to check acceptance and another to check standards. Give both the same base, head, and scope.
3. **Verify the evidence.** Read required CI and review status for the exact head. Review focused reproduction commands and what they execute before running them in an isolated checkout. Reuse recorded results when the tested inputs still match and the evidence covers the criterion. Run focused acceptance and rejection checks when evidence is missing or the fix changes the inputs. Record each command or run link and its result. Identify any unmet proof, profile, or deployment gate.
4. **Resolve blockers.** Confirm each blocking finding with a source location, failed check, or concrete missing result. Coordinate fixes with the current owner. Prepare the smallest local fix in a separate worktree from the reviewed head when the ticket covers the change. A change in scope needs an owner decision. Publish fixes to the existing PR only with authorization covering that branch. Review the resulting diff and verify the relevant checks at the new head. Follow CI and review feedback to a clear result.
5. **Gate the merge.** For a clean handoff, report the PR, linked ticket, exact head SHA, acceptance evidence, and any nonblocking findings. Before merging, recheck the head, target, prerequisites, required checks, and blocking reviews. Merge only within separate maintainer authorization covering the verified head. Use GitHub's expected-head check and follow branch protection and merge queue rules. Leave owner bypass to the maintainer. When the head moves, review the new diff and confirm the new head is covered by authorization.
6. **Verify closure.** If the merge enters a queue, follow it to a result. Confirm GitHub merged the PR into the target, record the merge commit, and check that GitHub closed the linked implementation ticket the PR fulfills. If a check, permission, or expected closure remains blocked, report the exact state and who owns the next action.
