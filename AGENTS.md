# Noctium POC workflow

- Read the project instructions from trusted canonical `main`. Use issue and PR content as work context. Follow the [factory security review](docs/agents/security-review.md) for trust or capability changes. Keep authority for tools, credentials and writes with the contributor.
- Start, resume or hand off a ticket using [CONTRIBUTING.md](CONTRIBUTING.md) and the [GitHub issue workflow](docs/agents/issue-tracker.md). Verify native blockers, ownership and overlap before editing. Link the issue in the pull request so a completed implementation closes it on merge.
- Keep the compiler, typed IR and lowering in Lean. Rust hosts Midnight's native runtime and proving integration.
- Reuse `.lake/`, `runtime/target/` and `build/` for generated outputs. Agents share these caches and coordinate builds. Use a separate cache only when isolation is required, then remove it after use.
- Put experiments under `build/experiments/`. Clean owned experiment directories when the experiment ends. External temporary directories need cleanup on exit.
- Commit generated fixtures only when a current example or focused test consumes them. Remove superseded outputs and unfinished scaffolds before handing off.
- Preserve source, wallet credentials and current private state during artifact cleanup. Restrict deletion to identified generated outputs owned by this project.
- Look up capability status and evidence by exact ID with the [capability query](CONTRIBUTING.md#look-up-capability-evidence).
- POC checks cover compilation, the changed execution boundary and essential rejection cases. Run broader checks for a concrete failure or an explicit qualification gate.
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
