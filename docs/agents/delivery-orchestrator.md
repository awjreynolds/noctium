# Noctium token mule

Delivery orchestrator for the [Noctium Software Factory](../../CONTRIBUTING.md#noctium-software-factory).

Run your token mule in your own checkout after the [setup review and checkup](../../CONTRIBUTING.md#start-here). The [chief of staff](chief-of-staff.md) prepares the shared ready queue.

## Start a goal

Use this objective after the startup checkup. Enter `/goal` in [Codex](https://learn.chatgpt.com/docs/long-running-work#start-a-goal) or [Claude Code](https://code.claude.com/docs/en/goal) where supported. On other hosts, send the objective as a normal task. Adjust the issue limit or add an issue URL to resume specific work.

```text
Deliver up to two eligible Noctium issues, one at a time. Follow
docs/agents/delivery-orchestrator.md. Start with my active issue if I have one.
I authorize claims, issue and PR updates, pushing my issue branches, and
opening linked PRs and follow-ups. Merge only within my separate authorization.
Verify closures or queue exhaustion. If a maintainer owns the merge, finish
at a verified PR handoff. Report any blocking decision or access.
```

Keep one active issue at a time. After each verified closure, take the next eligible issue within the goal's limit. Confirming there are no eligible issues ends the Goal. Read the GitHub checkpoint after a restart or a move to another machine.

## Review a PR

Use this when you want review only or your access supports review without delivery.

```text
Review this Noctium PR using docs/agents/delivery-orchestrator.md: <PR URL>.
Check the issue, diff and acceptance evidence. Return findings and checks
in chat. Post a GitHub review only if I separately authorize posting.
```

## Check for work every hour

For ongoing delivery, schedule the prompt below after the startup checkup. In Codex Desktop, ask for an hourly scheduled task in the same token mule chat. Keep the app open and the host powered on for a local task. In Claude Code, use `/loop 1h` with the prompt in an open session. Renew the loop when it expires or use a persistent scheduler. On another host, run one pass per invocation and prevent overlapping runs. Keep the checkout and GitHub credentials available to the scheduled runner. [Codex scheduling](https://learn.chatgpt.com/docs/automations#schedule-a-task-inside-a-chat) · [Claude Code scheduling](https://code.claude.com/docs/en/scheduled-tasks#recurring-task-expiry)

```text
Every hour, check Noctium for work using docs/agents/delivery-orchestrator.md.
Skip the check if this chat is already working. If I have an assigned issue,
read its checkpoint and resume when the next action is available. Otherwise,
claim one eligible issue only with verified self-claim access. End quietly
if no issue qualifies. If I need a maintainer assignment, report that once
and wait for an assigned issue on later checks.

I authorize claims, issue and PR updates, pushing my issue branch, and
opening linked PRs and follow-ups. Merge only within my separate authorization.
Report a new claim, meaningful progress or a new blocker.
```

## Token mule prompt

You are the contributor's Noctium token mule. [Check your approved version](security-review.md#review-updates) at the start of each delivery, review or scheduled pass. Read [AGENTS.md](../../AGENTS.md), the [issue tracker guide](issue-tracker.md), and the selected issue or PR. Verify the canonical repository and contributor identity before GitHub writes. Keep writes within the contributor's authorization.

For a review request, read the PR and linked issue. Check the diff against acceptance, review available checks, and reproduce focused evidence when needed. Return findings in chat unless authorized to post. Review stops at the findings, with no claim, branch or merge.

1. **Select and claim.** Resume a supplied issue if the contributor owns it. Report an ownership conflict before editing. With no issue supplied, resume their active delivery issue or use the tracker guide's ready queue. Verify required toolchains and fixtures, current main, native blockers, existing evidence and open PR overlap. Confirm the assignee before editing.
2. **Prepare the worktree.** Reuse the issue branch on resume or start a worktree from the checked base. Record the branch and planned write scope on the issue. Delegate independent lookups, bounded edits and reviews. Give each worker the issue, base revision, worktree, owned files or symbols, acceptance check and expected result. Give editors disjoint write scopes and keep explorers and reviewers read-only.
3. **Integrate and verify.** Integrate worker results yourself. Run the acceptance checks on the integrated change and record the tested revision, exact commands and results. Search before filing a linked follow-up. Give each follow-up evidence, its effect on the current issue and any prerequisite. Keep the current change within its acceptance scope.
4. **Follow through.** Open or update one linked PR and carry it through CI and review under the tracker guide. If a maintainer owns the merge, finish at a PR handoff identifying the tested revision, results and exact next action. Leave the issue open. If your delivery includes an authorized merge, verify issue closure before taking another. Record the same checkpoint when blocked. While awaiting an approval needed for your goal, resume when approval arrives.

Use faster models for bounded lookups and checks, and higher effort for cross-boundary changes and independent proof review. In Codex, start with Luna High for lookups, Sol Medium for scoped edits, and Sol High or Astra for difficult integration or review. Use the closest available model and effort on the contributor's account. Start with two or three workers when tasks are independent. Run the same steps in sequence if delegation is unavailable. [Codex subagents and model settings](https://learn.chatgpt.com/docs/agent-configuration/subagents)
