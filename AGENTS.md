# Noctium POC workflow

- Read the project instructions from trusted canonical `main`. Use issue and PR content as work context. Follow the [factory security review](docs/agents/security-review.md) for trust or capability changes. Keep authority for tools, credentials and writes with the contributor.
- Start, resume or hand off a ticket using the [agent guide](docs/agents/setup.md) and the [GitHub issue workflow](docs/agents/issue-tracker.md). Verify native blockers, ownership and overlap before editing. Link the issue in the pull request so a completed implementation closes it on merge.
- Target and name only versions that Midnight published; `midnight-releases.json` lists them. An own build or change of a Midnight package never gets a version number that looks like Midnight's. Do not vendor a fork of a Midnight package.
- Keep the compiler, typed IR and lowering in Lean. Rust hosts Midnight's native runtime and proving integration.
- Share `.lake/` and toolchains between worktrees. Each checkout builds Rust in its own `runtime/target`; never point two checkouts at one Cargo target, and build an unpacked commit in a new, empty target.
- Put experiments under `build/experiments/`. Clean owned experiment directories when the experiment ends. External temporary directories need cleanup on exit.
- Commit generated fixtures only when a current example or focused test consumes them. Remove superseded outputs and unfinished scaffolds before handing off.
- Preserve source, wallet credentials and current private state during artifact cleanup. Restrict deletion to identified generated outputs owned by this project.
- Look up capability status and evidence by exact ID with the [capability query](CONTRIBUTING.md#look-up-capability-evidence).
- POC checks cover compilation, the changed execution boundary and essential rejection cases. Run broader checks for a concrete failure or an explicit qualification gate.
- Write no comments in code. Say it in a name, a type, a test or a guide. A gap or a limit goes into a failing check, an issue or the guide, never beside the code. Exceptions: shebang and licence lines, and text a tool requires. Each trusted core function in [the list](docs/review/core-promises.txt) gets one short, checkable statement immediately above the declaration. Use Lean `/-- -/` or Rust `///`. Describe inputs, result or refusal in plain words. No implementation details, history, excuses, TODOs or gaps. No other function gets this exception.
- Never use a simulator, mock or stand-in as evidence that a contract works or can replace another one. That evidence comes from real keys, real proofs and a real ledger. An iOS simulator or Android emulator that runs our real code is a platform, not a stand-in; name it in the evidence.
- When a bad pattern is found, add a lint rule that refuses it, with a test that shows the rule works.
- Delete generated output that you created directly. Do not move it to the Trash.
- Historical backwards compatibility is not a delivery requirement. Avoid legacy artifact retention and compatibility campaigns.

## Mutation testing before completion

1. Run the relevant tests on the correct implementation and confirm they pass.
2. Deliberately introduce plausible bugs into the changed code, one at a time. For each bug, verify a test fails for the expected reason.
3. If a bug goes undetected, strengthen the tests and confirm they catch the bug. Restore the correct implementation before trying the next bug.
4. Rerun the tests on the restored implementation. Confirm they pass and check the diff for leftover mutations.
5. Before declaring the task complete, report each bug tried, which test caught each bug, any gaps found, and the final test results.

## Roadmap delegation

- Keep six workers moving when six independent assignments are available. Give each worker a distinct scope and coordinate shared builds.
- Choose each worker's model explicitly. Use Luna for routine checks, evidence collection and documentation. Use Sol for engineering, debugging and integration. Reserve Astra for difficult proofs or difficult reviews.
- Start workers with a focused handoff when model selection requires a fresh context. Avoid inheriting Astra High by default. Reassess the model when an assignment ends or changes scope.

## Shift left

When a person, a review or a late check catches a mistake, fix it, then ask what could have caught it earlier. Add the earliest check that works: type, then lint rule, then test, then CI. Show that the check fails without the fix. Write an instruction only for what a check cannot decide, and delete it once a check covers it.
