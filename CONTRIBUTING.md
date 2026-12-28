# Contributing to Noctium

Noctium uses one shared GitHub backlog. Use your own checkout, agent account and GitHub identity. GitHub Issues and PRs carry ownership, scope and evidence across machines and sessions.

## Start here

[Clone the repository](#clone-and-start) and complete the [startup checkup](#startup-checkup). Read [AGENTS.md](AGENTS.md) from trusted canonical `main`. Follow the [issue workflow](docs/agents/issue-tracker.md) for ownership and handoff, then run the [development checks](#development-checks) for your change.

## Clone and start

Install Git, the [GitHub CLI](https://cli.github.com/), and Python 3. Install [elan](https://github.com/leanprover/elan#installation) for Lean work. Sign in to GitHub as the contributor who will own the work.

```sh
gh auth login --hostname github.com
gh auth status
git clone https://github.com/awjreynolds/noctium.git
cd noctium
```

For HTTPS pushes, run `gh auth setup-git --hostname github.com` to use your GitHub CLI credentials with Git.

If you contribute through a fork, replace `git clone` with `gh repo fork awjreynolds/noctium --clone`. Your fork is `origin` and Noctium is `upstream`. Check assignment access against Noctium and push access against your fork. If you lack self-assignment, follow the [assignment request route](docs/agents/issue-tracker.md#request-an-assignment).

## Noctium Software Factory

The factory turns roadmap goals into reviewed changes.

- [Orchestrator](docs/agents/orchestrator.md). Owns handed-off PRs through review, fixes, authorized merge, and issue closure. Keeps the ready queue supplied with verified, claimable work.
- [Implementer](docs/agents/implementer.md). Claims or resumes a ready issue, tests the change and hands a review-ready PR to the Orchestrator. A contributor running their own Implementer for another team's project is muling. They use their own T3 project, GitHub identity and writable branch or fork.

[Verify, Fix, and Merge](docs/agents/pr-verifier-fixer.md) is the PR workflow. The Orchestrator delegates verification, routes fixes to an Implementer, and carries the verified head through authorized merge and issue closure.

Use a roadmap issue to set shared product direction. Use the role page to start one backlog pass, delivery run or review on your chosen agent.

Use [Human decisions in the Noctium factory](docs/agents/human-decisions.md) to route product decisions, required approvals and release authorization.

Use a PR to propose changes to [factory instructions and configuration](.github/CODEOWNERS). Route those changes to `@awjreynolds` for approval of the exact revision. [Factory review and ownership](docs/agents/security-review.md)

## Set up your agent

Install and sign in to [Codex](https://learn.chatgpt.com/docs/cli#get-started-with-codex-cli) or [Claude Code](https://code.claude.com/docs/en/quickstart). For optional planning skills, check the current host's plugin list against the [skill baseline](docs/agents/versions.md). Use the commands below with the approved sources. Open a new session after installing a plugin.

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

[Claude Code loads the shared repo rules through `CLAUDE.md`](CLAUDE.md). Keep the same six-worker limit with [Claude Code subagents](https://code.claude.com/docs/en/sub-agents).

### Use optional skills

- If you enabled the [Matt Pocock skills](https://github.com/mattpocock/skills#installation-30-second-setup), check the fresh session's picker for `wayfinder` and `to-tickets`. Both require explicit invocation. Use Wayfinder for unresolved roadmap decisions and to-tickets for splitting an agreed outcome. Verify availability without running their ticket workflows.
- Use the existing [GitHub tracker and label mapping](docs/agents/issue-tracker.md) when invoking these skills. Noctium already provides the repo setup. The upstream `ready-for-agent` role maps to `ready`. Follow Noctium's readiness rules before applying the label.
- Use `writing-for-agents` from the same plugin when editing prompts or instructions agents follow.
- Reuse existing paths and make the smallest change covering the issue and its checks. Keep Ponytail hooks off in factory sessions by default. If a contributor wants the plugin, review its exact source and obtain their approval before enabling its hooks. [Ponytail review findings](docs/agents/security-review.md#skills-used-by-noctium)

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

Report the host, contributor login, and push destination with its repository permission. Report access for upstream self-assignment, assignment requests, branch pushes, PR publication, reviews and merges separately. [Choose the claim route](docs/agents/issue-tracker.md#check-self-assignment-access) using the active credential and approved scope. If PR reads succeed, return a review in chat. Report unverified review-posting or merge access as unknown.

End with what the setup supports and any action the contributor needs to take. After a restart, resume the active work and repeat the startup checks affected by a host, account, or toolchain change. Use the selected role page when asked to begin work. Keep merge authorization separate from GitHub access.

## Start the goal and loop

Record the approved objective, repository, executor, identity, permissions and stopping conditions. For recurring work, confirm the schedule and [write authorization](docs/agents/security-review.md#orchestrator-write-authorization) for the scheduled executor. Keep monitoring read-only unless the contributor explicitly authorizes delivery.

## Work in parallel

Run one coordinating Implementer pass per GitHub login. Use available host worker slots for independent issues, with one branch and worktree per issue. Keep review-ready PRs assigned through closure. After handoff, take the next eligible independent issue within your delivery limit. Follow the [Implementer goal and loop](docs/agents/implementer.md#goal-and-loop) for recurring delivery and queue exhaustion. The Orchestrator decides readiness, sequences changes to shared code and evidence, and prioritizes shared regressions. Follow the [GitHub issue workflow](docs/agents/issue-tracker.md) for claims, worktree handoffs and PRs.

## Technical direction

Noctium keeps contract authoring, typed IR, reference semantics and native lowering in Lean. It emits Midnight ZKIR constraints and Impact ledger plans. Rust owns native witness, proof and transaction execution and the shared runtime used by SDKs. The release goal is for an author to prove properties of the actual Lean contract and give an auditor evidence linking those properties to the exact operation on Midnight, with the remaining assumptions stated.

1. Follow the [shared ready queue](docs/agents/issue-tracker.md#review-and-claim-implementation-issues) in dependency and queue order. Use the issue's parent and the [public issue map](https://github.com/awjreynolds/noctium/issues/1) to understand where the work fits. An open prerequisite makes a reviewed issue ineligible.
2. For the medium and long term, read the [one-year assurance roadmap](https://github.com/awjreynolds/noctium/issues/94) and [native capability goal](docs/compatibility/GOAL.md). The roadmap progresses from proof reports and a coverage baseline to reusable Lean checks, integrated contract pilots and independent release review.
3. Before implementation, read the relevant design and follow its references to code and checks. Use the issue and the current source for details that have changed since the design was written.

| Work | Start here |
| --- | --- |
| Lean authoring and compiler | [Architecture and boundaries](docs/designs/architecture.md), [example contracts](examples/README.md) and the matching [language implementation guide](docs/README.md#language-and-capability-references) |
| Runtime, SDKs and private state | [Portable runtime](docs/designs/portable-runtime.md), [private-state lifecycle](docs/designs/private-state-lifecycle.md) and [native client](docs/development/native-client.md) |
| Proof and release evidence | [Proof chain and reproduction](docs/README.md#follow-the-proof-chain), [proof registration](docs/development/proof-registration.md) and [native deployment audit](docs/development/private-claim-deployment-audit.md) |
| Compiler proof and native conformance | [Assurance roadmap](https://github.com/awjreynolds/noctium/issues/94), [native inventory and target profiles](docs/compatibility/comparison.md) and [proof-linked conformance work](https://github.com/awjreynolds/noctium/issues/35) |

If a behavior or boundary is unspecified, capture the decision and proposed acceptance check in a linked Wayfinder issue. Once agreed, record the design in `docs/designs/` when later tickets will depend on it. Link the implementation issue and its focused evidence back to the design.

## Development checks

For build, CI and backlog maintenance, use the [engineering baseline](docs/research/engineering-readiness.md).

Follow the [POC workflow](AGENTS.md) for shared build directories, temporary-output cleanup and focused validation.

Install [elan](https://github.com/leanprover/elan#installation), Git and Python 3. The repository pins Lean 4.35.0. From the repository root:

```sh
python3 scripts/check-branding.py
lake build noctium Noctium.Compiler
lake env lean tests/StructuredCells.lean
```

Run the affected checks locally and include their results in the PR. Automatic
PR checks cover changed lines, Python and shell syntax, branding and retained
evidence. They read stored receipts and repeat no ledger call, so a green result
shows that the records agree, not that the current code works. They never build
the compiler or run a Lean test. A PR that changes
only Markdown or factory files skips this workflow. A separate workflow checks
relative links on every PR.

For a broad local Lean pass, run `bash scripts/check-lean.sh`. For full Linux
integration, manually run [POC compiler checks](.github/workflows/ci.yml)
on the desired branch. [Native proof generation](.github/workflows/native-proofs.yml)
is a separate manual run. Neither integration workflow runs on merge.

Choose a source check after building the compiler:

```sh
bash scripts/check-source.sh bounded-witness
bash scripts/check-source.sh readable-disclosure
bash scripts/check-source.sh source-target-compatibility
```

Choose the source example or focused test affected by your change. Cover essential invalid inputs and failure behavior. Broad proof audits, native proving and localnet qualification use the separate workflows in the [documentation index](docs/README.md).

For Rust changes, install Rust 1.100.0 and a native C build toolchain, then run the local Clippy gate and the focused runtime tests with the pinned dependencies:

```sh
bash scripts/check-clippy.sh
cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
  --test structured_cells
```

R4 runs Clippy on the whole workspace with all targets and features. The script checks the official component against a pinned SHA-256 and uses a temporary copy of Rust 1.100.0. For offline use, set `NOCTIUM_CLIPPY_ARCHIVE` to the matching `.tar.xz` file. The same hash check applies. Supported hosts are arm64 and x86-64 on macOS and GNU/Linux.

The [native client guide](docs/development/native-client.md#retained-qualification) adds the optional `localnet` feature and real-chain prerequisites. Do not interpret an ordinary test pass as a new proof or ledger qualification.

## Look up capability evidence

Use an exact feature or entity ID from your issue or the relevant implementation guide.

```sh
python3 scripts/query-capability.py compact C-ADT-COUNTER-INCREMENT
python3 scripts/query-capability.py zkir ZKIR-OP-ENCODE
python3 scripts/query-capability.py composition effect.writeCell
```

Add `--full` for the row's acceptance details and evidence paths. The ZKIR view includes an earlier source snapshot alongside the audited row, each with its date. Registration records a source route. Qualification still depends on the evidence for the exact profile and scope.

The `composition` view shows which operation, type and control-flow combinations the compiler admits, with their proof status or diagnostic. After a compiler change, run `python3 scripts/check-compositions.py`. It builds the library modules that it reads. The [composition guide](docs/compatibility/compositions.md) explains how to update the inventory.

Each ZKIR row lists the operand types that the pinned circuit synthesis admits. `python3 scripts/check-zkir-overloads.py` derives that list again from the pinned source and compares it with the rows. The [overload guide](docs/compatibility/zkir-overloads.md) explains the statuses and how to update them.

## Focused local fixture generation

Run the CLI through Lean's interpreter to emit fixtures for local checks.

```sh
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
lake env lean --run NoctiumMain.lean compile examples/PrivateClaim.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output build/experiments/private-claim
```

Choose a new or empty output directory and remove it after the check. Use `lake build noctium` for native executable packaging checks.

## Reuse Lean builds across worktrees

Source the local environment helper from any worktree. It finds the shared
main checkout and sets a common Lake cache. It also selects the pinned project
toolchains when they are installed. Caller-provided paths take priority.
Standalone Cargo tools and experiments share the runtime's lean development
settings. The helper disables incremental compilation and debug symbols by
default. Set `CARGO_INCREMENTAL=1` or `CARGO_PROFILE_DEV_DEBUG=2` before
sourcing the helper when a local debugging session needs those outputs.
These settings leave debug assertions and overflow checks unchanged.

```sh
source scripts/noctium-dev-env.sh
lake build noctium Noctium:shared
```

Rust programs go to `runtime/target` in the checkout that you source the helper
from. Do not share that directory between checkouts. Cargo gives our crates the
same name in every checkout and compares only file times, so it can run the
library, tools and tests of another checkout without a message. The same holds
for an unpacked `git archive`, whose files keep the time of the commit: build it
in an empty target. A worktree's target takes about 5 to 8 GB and goes away with
`git worktree remove`.

For an isolated build, set `LAKE_CACHE_DIR` or `CARGO_TARGET_DIR` before
sourcing the helper. Scripts choose the target through `scripts/cargo-target.sh`
or `scripts/cargo_target.py` and respect an explicit `CARGO_TARGET_DIR`. Run
`python3 -B tests/test_cargo_target.py` after a change to that rule.

The first build populates the cache. Lake matches artifacts to their build
inputs, so branches reuse the matching modules and rebuild changed ones and
their affected dependents. This command uses the local cache and restores the
compiler and shared library in each worktree.

The shared cache keeps old build variants until pruned. After Lean builds stop,
run `python3 scripts/prune-local-lake-cache.py` to preview entries older than
14 days, then run it with `--apply` to remove old Noctium output records and
old Lake artifacts unused by retained records. Records from other packages
also protect their artifacts. The pruner refuses linked cache directories.
Run `python3 -B tests/test_local_lake_pruning.py` for disposable cache tests.
When Rust builds stop, use
`cargo clean --manifest-path runtime/Cargo.toml -p noctium-runtime --dry-run`
to preview package cleanup. Remove completed worktrees
with `git worktree remove` after checking their source changes and private
state. Do not delete Cargo's internal hash directories by hand.

For a local replay with independent Lean modules, run
`NOCTIUM_PROOF_JOBS=4 bash scripts/proofs/replay-confidential-token-transfer.sh`.
The [proof build script](scripts/proofs/mint-source-closure.sh) accepts one
to four workers and defaults to one. The same setting applies to the mint
processor histories, mint native release and mint caller replay. Each run
uses one temporary directory for all workers. A module waits for its imports
to finish. The script checks source hashes again before reporting success.
Run `python3 -B tests/test_proof_source_closure.py` for the scheduling tests.

On one arm64 macOS host with Lean 4.35.0, a cold build at `927da217` took
255.71 seconds. A fresh worktree restored the same targets in 0.49 seconds
and emitted byte-identical PrivateClaim metadata, Impact and ZKIR. Changing
the CLI version rebuilt the affected targets in 2.40 seconds and produced the
updated version string.

## Seed Cargo dependencies for local development

For repeated local development builds, start in a trusted Git checkout with
no Cargo target. After sourcing the helper, choose a new seed directory under
an existing parent. The first command builds the runtime library offline and
prints a SHA-256 digest. Save the digest separately from the seed.

```sh
mkdir -p build/experiments
python3 -B scripts/cargo_seed.py make "$PWD/build/experiments/runtime-deps"
```

In another trusted worktree on the same machine, source the helper before
the first Cargo build. Supply the absolute seed path and the digest from the
first command. Use only seeds you built yourself. Dependencies include
executable build tools.

```sh
python3 -B scripts/cargo_seed.py use "$seed" "$digest"
cargo +1.100.0 build --offline --locked --manifest-path runtime/Cargo.toml --lib
```

The seed includes only locked external package directories. Restore checks
the copied files, manifests, lockfile, tool versions and build settings before
installing a private target. Cargo builds the workspace from source. The tool
refuses custom Cargo configuration, a named target or an existing target.
Keep archive builds, clean-build checks and evidence runs on their usual paths.

## What a useful change includes

Before requesting review, the Implementer or contributor checks the diff and confirms the PR's evidence matches what ran. The Orchestrator routes [decisions and approvals](docs/agents/human-decisions.md) that need human action. Review issue and PR comments as context. Use the repository's documented commands and public fixtures, and keep secrets and private inputs out of agent prompts and PR evidence.

- A bounded problem and an explanation of the resulting behavior.
- Tests at the affected boundary, including invalid inputs and failure behavior where relevant.
- For language or lowering changes, updated semantics, disclosure rules and preservation evidence, or an explicit unsupported gate.
- For proof changes, the exact statement, subject, assumptions and observer scope. Include a negative case which rejects the relevant source or artifact mutation.
- For native claims, the exact source revision, profile, toolchain and retained public evidence. Keep private witnesses, wallet seeds and private journals out of commits.

Keep source semantics, formal models and native implementation evidence distinguishable. A passing fixture does not establish generic compiler correctness. A functional theorem does not establish privacy.

Use the [glossary](GLOSSARY.md) and [architecture overview](docs/designs/architecture.md) for shared terminology. Report security issues through the [private reporting route](SECURITY.md).
