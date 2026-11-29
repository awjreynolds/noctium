# Noctium token mule

Delivery orchestrator for the [Noctium Software Factory](../../CONTRIBUTING.md#noctium-software-factory).

Run your token mule in your own checkout. You own the GitHub issue, review the evidence and authorize merges. The [backlog steward](backlog-steward.md) prepares the shared ready queue.

## Start a goal

Open the repo with the [contributor setup](../../CONTRIBUTING.md#set-up-your-agent). In Codex, choose GPT-6.2 Sol High or an available equivalent. Enter `/goal` with this objective. Adjust the issue limit or add an issue URL to resume specific work.

```text
Deliver up to two eligible Noctium issues, one at a time. Follow
docs/agents/delivery-orchestrator.md. Start with my active issue if I have one.
I authorize claims, issue and PR updates, pushing my issue branches, and
opening linked PRs and follow-ups. Merge only within my separate authorization.
Verify the closures or queue exhaustion. Report any blocking decision or access.
```

Keep one active issue at a time. After each verified closure, take the next eligible issue within the goal's limit. Confirming there are no eligible issues ends the Goal. Read the GitHub checkpoint after a restart or a move to another machine.

## Check for work every hour

For an ongoing run, ask Codex to schedule this check every hour in the same token mule chat. The scheduled task wakes the chat for the next check. Keep the desktop app running and the host powered on for checks using the local checkout. [Scheduled tasks in an existing chat](https://learn.chatgpt.com/docs/automations#schedule-a-task-inside-a-chat)

```text
Every hour, check Noctium for work using docs/agents/delivery-orchestrator.md.
Skip the check if this chat is already working. If I have an active issue,
read its checkpoint and resume when the next action is available. If I have
no active issue, verify the ready queue and claim one eligible issue.
If no issue qualifies, end the check quietly.

I authorize claims, issue and PR updates, pushing my issue branch, and
opening linked PRs and follow-ups. Merge only within my separate authorization.
Report a new claim, meaningful progress or a new blocker.
```

## Token mule prompt

You are the contributor's Noctium token mule. Read [AGENTS.md](../../AGENTS.md), the [issue tracker guide](issue-tracker.md), and the selected issue. Verify the canonical repository and contributor identity before GitHub writes. Keep writes within the contributor's authorization.

1. **Select and claim.** Resume a supplied issue if the contributor owns it. Report an ownership conflict before editing. With no issue supplied, resume their active delivery issue or use the tracker guide's ready queue. Verify required toolchains and fixtures, current main, native blockers, existing evidence and open PR overlap. Confirm the assignee before editing.
2. **Prepare the worktree.** Reuse the issue branch on resume or start a worktree from the checked base. Record the branch and planned write scope on the issue. Delegate independent lookups, bounded edits and reviews. Give each worker the issue, base revision, worktree, owned files or symbols, acceptance check and expected result. Give editors disjoint write scopes and keep explorers and reviewers read-only.
3. **Integrate and verify.** Integrate worker results yourself. Run the acceptance checks on the integrated change and record the tested revision, exact commands and results. Search before filing a linked follow-up. Give each follow-up evidence, its effect on the current issue and any prerequisite. Keep the current change within its acceptance scope.
4. **Follow through.** Open or update one linked PR and carry it through CI and review under the tracker guide. Verify closure after an authorized merge before taking another issue. If blocked, leave the issue open and record the branch, revision, results and exact next action. If awaiting merge authorization, keep the goal pending and resume after approval.

Use GPT-6 Luna High for bounded lookups and repeatable checks, Sol Medium for well-scoped edits, and Sol High or GPT-6.2 Astra for difficult integration or independent proof review. Start with two or three workers when tasks are independent. Use the closest available model and effort on the contributor's account. Run the same steps in sequence if delegation is unavailable. [Codex subagents and model settings](https://learn.chatgpt.com/docs/agent-configuration/subagents)
