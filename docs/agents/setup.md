# Work on Noctium with coding agents

This page is for contributors who run Codex or Claude Code on the shared backlog. For a change that you make yourself, the [contribution guide](../../CONTRIBUTING.md) is enough.

Everyone uses their own checkout, agent account and GitHub identity. GitHub issues and pull requests carry ownership, scope and evidence. Read [AGENTS.md](../../AGENTS.md) from trusted canonical `main`.

## Noctium Software Factory

The factory turns roadmap goals into reviewed changes.

- [Orchestrator](orchestrator.md). Owns handed-off PRs through review, fixes, authorized merge, and issue closure. Keeps the ready queue supplied with verified, claimable work.
- [Implementer](implementer.md). Claims or resumes a ready issue, tests the change and hands a review-ready PR to the Orchestrator. A contributor running their own Implementer for another team's project is muling. They use their own T3 project, GitHub identity and writable branch or fork.

[Verify, Fix, and Merge](pr-verifier-fixer.md) is the PR workflow. The Orchestrator delegates verification, routes fixes to an Implementer, and carries the verified head through authorized merge and issue closure.

Use a roadmap issue to set shared product direction. Use the role page to start one backlog pass, delivery run or review on your chosen agent.

Use [Human decisions in the Noctium factory](human-decisions.md) to route product decisions, required approvals and release authorization.

Use a PR to propose changes to [factory instructions and configuration](../../.github/CODEOWNERS). Route those changes to `@awjreynolds` for approval of the exact revision. [Factory review and ownership](security-review.md)

## Set up your agent

Install and sign in to [Codex](https://learn.chatgpt.com/docs/cli#get-started-with-codex-cli) or [Claude Code](https://code.claude.com/docs/en/quickstart). For optional planning skills, check the current host's plugin list against the [skill baseline](versions.md). Use the commands below with the approved sources. Open a new session after installing a plugin.

### Codex

Run `codex plugin list` to check the installed and enabled plugins. For the approved planning bundle, install missing entries with the matching commands.

```sh
codex plugin marketplace add mattpocock/skills
codex plugin add mattpocock-skills@mattpocock
```

In Codex, the contributor uses `/hooks` to inspect active hooks. Restart the desktop app after installing plugins. For the CLI, launch the Implementer with these session settings.

```sh
codex -m gpt-6.2-sol -c 'model_reasoning_effort="high"' \
  -c agents.enabled=true -c agents.max_concurrent_threads_per_session=6
```

In the app, choose GPT-6.2 Sol with High reasoning and use the session prompt to bound delegation. The six [Codex subagent slots](https://learn.chatgpt.com/docs/agent-configuration/subagents#global-settings) exclude the orchestrator. If Sol is unavailable, use an available high-reasoning model for the same role.

### Claude Code

Run `claude plugin list` to check the installed and enabled plugins. For the approved planning bundle, install missing entries with the matching commands, then start a fresh session.

```sh
claude plugin install mattpocock-skills@claude-plugins-official
claude --model sonnet --effort high
```

[Claude Code loads the shared repo rules through `CLAUDE.md`](../../CLAUDE.md). Keep the same six-worker limit with [Claude Code subagents](https://code.claude.com/docs/en/sub-agents).

### Use optional skills

- If you enabled the [Matt Pocock skills](https://github.com/mattpocock/skills#installation-30-second-setup), check the fresh session's picker for `wayfinder` and `to-tickets`. Both require explicit invocation. Use Wayfinder for unresolved roadmap decisions and to-tickets for splitting an agreed outcome. Verify availability without running their ticket workflows.
- Use the existing [GitHub tracker and label mapping](issue-tracker.md) when invoking these skills. Noctium already provides the repo setup. The upstream `ready-for-agent` role maps to `ready`. Follow Noctium's readiness rules before applying the label.
- Use `writing-for-agents` from the same plugin when editing prompts or instructions agents follow.
- Reuse existing paths and make the smallest change covering the issue and its checks. Keep Ponytail hooks off in factory sessions by default. If a contributor wants the plugin, review its exact source and obtain their approval before enabling its hooks. [Ponytail review findings](security-review.md#skills-used-by-noctium)

## Startup checkup

Run these checks from the checkout. Setup checks GitHub access through reads. Save claims, PR updates and review submissions for a delivery or review request.

1. **Host and hooks.** Report the agent host and active hooks. If Ponytail hooks are active without approval for this setup, resolve this before checking delegation. Turn them off with the contributor or use an isolated session. If subagents are available, ask one read-only worker to locate the `ready` definition in the issue tracker guide and return the section link. Verify the link yourself. Use the same workflow in sequence on hosts without delegation.
2. **GitHub and Git.** Confirm the contributor's login and current main. Verify the fetch remote points to `awjreynolds/noctium`. Check `origin` in a direct clone and `upstream` in a fork. Identify the branch push destination with `git remote get-url --push origin` or the configured push remote. If using a fork, repeat `gh repo view` for the fork. Sample the owned issues, ready queue, native blocker endpoint and open PRs. An empty result is useful only after a successful read.
3. **Local tools.** Check the shell and toolchain the agent will use. For delivery work, verify Git author configuration and the pinned Lean toolchain. Check extra tooling and fixtures against the first issue's acceptance before claiming. A review that needs local reproduction uses those same checks.

```sh
git rev-parse --show-toplevel
gh api --hostname github.com user --jq .login
gh repo view awjreynolds/noctium --json nameWithOwner,viewerPermission
gh api repos/awjreynolds/noctium/git/ref/heads/main --jq .object.sha
gh issue list -R awjreynolds/noctium --assignee @me --limit 5 --json number,title
gh issue list -R awjreynolds/noctium --search 'label:ready no:assignee -is:blocked' --limit 5 --json number,title
gh api --paginate repos/awjreynolds/noctium/issues/1/dependencies/blocked_by --jq '.[].number'
gh pr list -R awjreynolds/noctium --limit 1 --json number,title
python3 scripts/check-branding.py
```

For delivery or a review needing local reproduction, also run these checks.

```sh
git var GIT_AUTHOR_IDENT >/dev/null
lake env lean --version
```

Report the host, contributor login, and push destination with its repository permission. Report access for upstream self-assignment, assignment requests, branch pushes, PR publication, reviews and merges separately. [Choose the claim route](issue-tracker.md#check-self-assignment-access) using the active credential and approved scope. If PR reads succeed, return a review in chat. Report unverified review-posting or merge access as unknown.

End with what the setup supports and any action the contributor needs to take. After a restart, resume the active work and repeat the startup checks affected by a host, account, or toolchain change. Use the selected role page when asked to begin work. Keep merge authorization separate from GitHub access.

## Start the goal and loop

Record the approved objective, repository, executor, identity, permissions and stopping conditions. For recurring work, confirm the schedule and [write authorization](security-review.md#orchestrator-write-authorization) for the scheduled executor. Keep monitoring read-only unless the contributor explicitly authorizes delivery.

## Work in parallel

Run one coordinating Implementer pass per GitHub login. Use available host worker slots for independent issues, with one branch and worktree per issue. Keep review-ready PRs assigned through closure. After handoff, take the next eligible independent issue within your delivery limit. Follow the [Implementer goal and loop](implementer.md#goal-and-loop) for recurring delivery and queue exhaustion. The Orchestrator decides readiness, sequences changes to shared code and evidence, and prioritizes shared regressions. Follow the [GitHub issue workflow](issue-tracker.md) for claims, worktree handoffs and PRs.

## Technical direction

Noctium keeps contract authoring, typed IR, reference semantics and native lowering in Lean. It emits Midnight ZKIR constraints and Impact ledger plans. Rust owns native witness, proof and transaction execution and the shared runtime used by SDKs. The release goal is for an author to prove properties of the actual Lean contract and give an auditor evidence linking those properties to the exact operation on Midnight, with the remaining assumptions stated.

1. Follow the [shared ready queue](issue-tracker.md#review-and-claim-implementation-issues) in dependency and queue order. Use the issue's parent and the [public issue map](https://github.com/awjreynolds/noctium/issues/1) to understand where the work fits. An open prerequisite makes a reviewed issue ineligible.
2. For the medium and long term, read the [one-year assurance roadmap](https://github.com/awjreynolds/noctium/issues/94) and [native capability goal](../compatibility/GOAL.md). The roadmap progresses from proof reports and a coverage baseline to reusable Lean checks, integrated contract pilots and independent release review.
3. Before implementation, read the relevant design and follow its references to code and checks. Use the issue and the current source for details that have changed since the design was written.

If a behavior or boundary is unspecified, capture the decision and proposed acceptance check in a linked Wayfinder issue. Once agreed, record the design in `docs/designs/` when later tickets will depend on it. Link the implementation issue and its focused evidence back to the design.
