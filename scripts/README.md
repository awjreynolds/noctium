# Which check does what

Start each command in the root of the checkout. Source `scripts/noctium-dev-env.sh` first when you need Lean or Cargo. The times are from one Apple computer with a warm build cache. The first build takes longer.

## I changed something

| I changed | I run | It takes | Green looks like |
| --- | --- | --- | --- |
| Anything, committed, before a push | `python3 -B scripts/required-checks.py` | 4 to 7 minutes | `REQUIRED CHECKS GREEN` with the commit |
| A Markdown page | `python3 -B scripts/check-markdown-links.py`, then `python3 -B scripts/check-reader-pages.py` | Seconds | `Checked links` and `Compared` |
| A guide page or `site/` | `python3 -B scripts/build-site.py` | 2 seconds | `PASS` with the number of pages |
| A tested block in `tests/guide-cases/` | `python3 -B tests/test_guide_examples.py` | 6 minutes | `OK` |
| A sentence about an audit | `python3 -B scripts/check-audit-claims.py` | Seconds | `PASS audit status` |
| One Lean file outside `Noctium/` | `python3 scripts/check-unrun-lean.py tests/StructuredCells.lean`, with your file | Seconds for a small file | `0 wrong` |
| The compiler in `Noctium/` | `lake build noctium`, then `check-unrun-lean.py` with the tests of that stage | Minutes, by what depends on the file | `Build completed successfully`, then `0 wrong` |
| A published theorem or a definition below it | `python3 -B scripts/proofs/published-statements.py` | 4 minutes | `theorems and their table checked` |
| Rust in `runtime/` | `bash scripts/check-clippy.sh`, then the suite with `cargo test --manifest-path runtime/Cargo.toml --locked --test structured_cells`, with your suite | 1 minute, then 4 for the first suite | Exit code 0, then `test result: ok` |
| `noctium-replay`, `examples/EitherKey` or `examples/DoubleBooking` | `bash tests/example-tests.sh` | Includes the package check below after the Rust build | Exit code 0. The text `2 passed, 1 failed` is expected, one example must fail |
| `examples/Token` or package imports in `Noctium/Cli.lean` | `bash tests/package-reuse.sh` | About a minute after the example builds | `PASS package reuse and refusals` and `PASS missing import help` |
| A Python program | `python3 -B scripts/run-python-tests.py tests/test_workflow_files.py`, with its test files | By file | A count of passed tests for each file |
| Any code | `uv run --project scripts/code_rules scripts/check-code-rules.py --base origin/next` | Half a minute | Exit code 0 |
| JavaScript or TypeScript | `node scripts/check-unbound-names.mjs` | 3 seconds | `is defined` |
| A record or a file with a pinned digest | `python3 -B scripts/pending_evidence.py --base origin/next` | 10 seconds | Exit code 0, also with lines `needs evidence` |
| A program of an evidence step | `python3 -B scripts/refresh-evidence.py --dry` | 20 seconds | `0 faults` |
| Nothing, but `next` moved | `python3 -B scripts/join-next.py` | Seconds to a minute | `joined origin/next` or `already in this branch` |

## Where the checks run

- Here: every command on this page.
- On each pull request: `links.yml`, `evidence-pins.yml`, `midnight-versions.yml` and `rust-function-length.yml`. `ci.yml` and `planted-faults.yml` too, except when only Markdown, SVG files in `docs/` or agent configuration changed. `pages.yml` and `example-tests.yml` start only for the paths they name. Only `example-tests.yml` builds the compiler and checks the Token package proof. `planted-faults.yml` compiles the library when a change touches a planted fault.
- By hand on GitHub: `long-checks.yml`, the jobs `review-workflow`, `assurance`, `literals` and `lean` of `ci.yml`, and the other workflows. No green pull request says anything about them.

A pull request also runs the test files in Python and Node. For automatic runs, follow the naming pattern of sdk/typescript/test/client.test.mjs. For a Node test needing arguments, put a direct `node` or `node --test` command with the repository path in a long suite or its shell script. Every pull request checks tracked Node sources for unrouted `node:test` imports. It also refuses a shell script below a folder named `test` or `tests` that no pull request step, long suite or shell script behind them calls. Add such a file to `scripts/check-shell-tests.sh`, or give the reason in `tests/uncalled-shell-tests.json`. A called file must leave that list. A new entry in `tests/known-red-tests.json` names its `tests`, and a commit has the line `Known-red: FILE CLASS.TEST STEP` for each of them. Without that line it is refused. With the line `EVERY_PULL_REQUEST = True` it runs in `links` on every pull request, also when only text changed.

## The programs that people open most

**[required-checks.py](required-checks.py)** decides whether a pull request may be pushed. `links`, `pins` and `quick` start one part, no name starts all. `links` uses Node 24 to compare the Compact page with its record and current inputs. For a change under `docs/guide/` or `site/`, `links` also builds the guide and checks the reviewed pages with Pandoc. A change under `.github/workflows/` runs the fast workflow tests. For changed SDK bundle inputs, `pins` rebuilds the bundles and compares their digests with the pins and open R5 evidence. A fresh checkout needs Node and npm. The runner installs the locked SDK tools with scripts disabled if the package directory is absent. Without `--base`, these checks use the common ancestor with `origin/next`, or all tracked paths if no ancestor is available. It writes no tracked file. It stops with `NOT RUN` when changes are not committed or the branch lacks the newest base: commit, or join. A failed part prints its own message. For `links pins quick` without `--base`, `quick` gives changed files from `run-other-tests.py` and tests naming or importing changed scripts 90 seconds together. It names unmatched scripts and files left out or stopped at the limit. With a base it also names each test that a join of this branch lost, and runs every test file without a step of its own in a clean clone, compared with the base. It also runs the Node commands of the quick jobs in `ci.yml` and the tests that take more than 30 seconds, except `test_compiler_identity.py`. What needs npm packages runs in a second clean clone, where `npm ci` installs them with scripts disabled. `NOT RUN` before a test file there means that no test passed in it. `LEFT OUT` names what only GitHub runs. Runs here. `links` and `pins` are also the two workflows of these names.

**[ci.yml](../.github/workflows/ci.yml)** holds the four quick jobs of a pull request and one job that requires all four. Each has ten minutes. `python3 -B scripts/rehearse-quick.py` repeats the shorter steps here, in a copy without your builds. It took nine minutes, most of them for `run-other-tests.py`. A step can be red in it only because that copy lacks the compiler or the npm packages: start that step alone in a checkout that has both. `--full` repeats every step and is the only run that can end with `SHORT CHECKS GREEN` and the commit. Logs go to `build/rehearsal/`. The large jobs start only by hand: `gh workflow run ci.yml --ref BRANCH`. A `NOT RUN` in the rehearsal names a missing tool or an unknown step: install the tool, or add the step to `pull_request_steps.py`.

**[pending_evidence.py](pending_evidence.py)** decides whether each retained record and pin was read and fits, or is listed as open. Without `--hold` or `--renew` it writes nothing. Runs here and on each pull request.
- `reviewed digest changed`: read the page or record, then write its new digest in `docs/compatibility/pending-evidence.json`.
- `need a run and are not open`: run the step with `python3 -B scripts/refresh-evidence.py --touched HEAD --step STEP`, then `pending_evidence.py --renew STEP`. That writes `docs/compatibility/pin-runs.json` and a receipt in `docs/compatibility/pin-passes/`. For R9d-Bounded, R6-core and R6-i0 a run on GitHub also counts: `pending_evidence.py --renew STEP --run NUMBER`. It needs `gh`.
- `hosted run NUMBER of STEP: the step counts as open again since commit`: an input changed after the run. For `next` this is only a note. For `main` start the suite again for the new commit, or list the step as open.
- `hosted run of STEP:` with another reason: the record itself is wrong, for every target. Repair it, or remove its row from `pin-runs.json` and list the step as open.
- `GitHub did not answer`: the run is not checked. Sign in with `gh auth login`, or try again. `rehearse-quick.py` has no network, so it always says this for a run that the base does not have.
- If you cannot run the step, use `pending_evidence.py --base origin/next --hold 'REASON'`. That writes the open list.

**[noctium-dev-env.sh](noctium-dev-env.sh)** sets the build caches, the Rust toolchain and an own Cargo target for this checkout. Use `source scripts/noctium-dev-env.sh` in bash or zsh. Starting it as a program changes nothing in your shell. It writes no file. `cargo is not on PATH` from another program means that you did not source it.

**[check-unrun-lean.py](check-unrun-lean.py)** compiles Lean files that no other job runs and compares each expected failure with `tests/lean-expected-failures.json`. Build with `lake build noctium` first. `--list` prints the files, `--all` takes also most of those that scripts run, `--library` builds only `Noctium/`. It writes only build files. `outside the checked directories` means a wrong path or place. `use` with a job name means that a script must prepare the file: start that script. Runs here, and on GitHub only by hand.

Run `python3 -B scripts/check-unrun-lean.py --shell` for a strict list of shell scripts directly under the tests directory without a caller. Exit 1 names each missing caller. The scan recognises literal commands in workflow steps, scripts and tests. A Markdown mention gives no credit. Code rules flag new gaps as `uncalled-shell-test`.

**[long-checks.yml](../.github/workflows/long-checks.yml)** and **[long-checks.py](long-checks.py)** run the checks that take too long for a pull request. The [guide](../docs/development/long-checks.md) lists the suites. Only by hand: `gh workflow run long-checks.yml -f commit=FULL_ID -f suite=published-theorems`. Test the request here with `python3 -B scripts/long-checks.py plan FULL_ID published-theorems`. Each part uploads `result.json` and `details.json`, kept for three days. `stop-network` also uploads `either-key-live.json`, the record of the emergency stop on a local node. That node has ledger 10.1.0.0-rc.0 and our target is 10.1.0.0-rc.2, so it shows one working run there, not the target ledger or a public network. `bounded-network` uploads `bounded-live.json`, the record of the three ledger runs of R9d-Bounded on such a node. Green is `PASS` with the number of parts. `is on no branch of this repository`: push the commit first.

**[evidence-steps.sh](evidence-steps.sh)** holds the commands of each evidence step. Do not start it. `python3 -B scripts/refresh-evidence.py --touched origin/next --list` names the steps that your change reaches, and without `--list` it also runs the short ones. Results go to `build/experiments/`. After a change of a step, `python3 -B scripts/refresh-evidence.py --dry` starts each one without its work. A `FAULT` line names what is missing on this computer, often with the command that installs it. `Independent input required` names a variable for a file that only a person can supply. Leave the step open then. Runs only here.

**[test_guide_examples.py](../tests/test_guide_examples.py)** decides whether the tested blocks of the guide do what the page says. It needs `lake build noctium` and `cargo build --manifest-path runtime/Cargo.toml --locked --bin noctium-replay`. `missing noctium-replay` or `no such file or directory` means that the second is not built. Otherwise the page and the compiler differ: correct the wrong one. It removes its scratch files. Runs here, and on GitHub only by hand.

**[join-next.py](join-next.py)** merges `origin/next` and renews the page digests in `docs/compatibility/pending-evidence.json` and `site/reviewed.json`. It commits the merge. Fetch first. A last line `STALE RECORD` means that [the digest of the files below the published theorems](../docs/review/published-sources.txt) conflicted: run the command that it names, or the pull request is red. `NOT JOINED` leaves the branch as it was: commit your changes, or read the named pages and renew their digests, or merge by hand when both sides changed the same text. It also refuses a join that lost a test: put the test back. After a join by hand, `python3 -B scripts/join-next.py --lost HEAD` starts only that part, which is [lost_tests.py](lost_tests.py). For a test that the join drops on purpose, write `Removes-test: FILE TEST` in a commit message, one line for each test. Its help names what it does not see. Runs only here.

**[build-site.py](build-site.py)** renders the guide to `build/noctium-site` and compares each page with `site/reviewed.json`. It needs Pandoc 3.9.0.2. `claim without reviewed row` or `unreviewed file` means that nobody read this version: read the change, run its commands, then write the digest that the message prints. Runs here and in `pages.yml`.

**[proofs/published-statements.py](proofs/published-statements.py)** decides whether Lean still proves the published theorems with the same definitions. The full list goes to `build/published-definitions.json`. `changed theorem` names the difference. If you meant it, run it with `--write` and read the change of `docs/review/published-statements.json`, `docs/review/published-sources.txt` and `docs/proofs.md`. No pull request runs it. By hand: the suite `published-theorems`.

## The other programs of a pull request

| Program | It refuses |
| --- | --- |
| `scripts/check-code-rules.py` | Comments and bad patterns that are not on the list of known hits |
| `scripts/check-branding.py` | Retired project names |
| `scripts/check-refusal-guards.py`, `scripts/check-bare-refusals.py` | A new test that accepts any error |
| `scripts/host-results.py` | A page of the Rust, Node and Chrome hosts that differs from [the kept run](../docs/compatibility/host-run.json). With `keep`: a record that its check refuses |
| `scripts/check-midnight-versions.py` | A Midnight version that `midnight-releases.json` does not list |
| `scripts/check-native-220.py`, `scripts/check-review-page.py` | A result or citation that does not match its record |
| `scripts/check-runtime-suites.py` | A Rust test suite that no job runs and no list explains |
| `scripts/run-native-checks.py` | With `--list`: a selection of native checks that differs from its list |
| `scripts/run-python-tests.py`, `scripts/run-other-tests.py` | A red test file. The second runs all files without a step of their own and compares with the base |
| `scripts/check-unbound-names.mjs` | A JavaScript name that nothing defines |
| `scripts/proofs/check-export-pins.py` | A pinned proof export outside the one list |
| `scripts/proofs/replay-staged-upgrade.py`, `scripts/proofs/replay-layout-migration.py`, `scripts/proofs/replay-ticket-pair.py` | With `--check`: a damaged record of a past ledger run. This repeats no run |
| `scripts/planted-faults-early.py` | A planted compiler fault that its test no longer catches, among those whose file, test, check or table row the change touches. It names those that did not fit in 14 minutes. `--list` only prints the choice |
| `scripts/job_time.py` | Nothing. It warns when a job used 70 percent of its time |
| `sdk/typescript/test/check-bundle-pins.py` | SDK bundles that differ from their pins |
| `tests/installed-paths.sh`, `tests/project-receipts.mjs`, `tests/project-parameters.ts` | A checkout path in the installed library, wrong receipts, wrong parameters |
| `tests/example-tests.sh`, `examples/CheckIn/build.sh` | An example whose tests give another result, a check-in app that does not build |

## What is in this directory

A sentence about an audit must be in [audit-sentences.txt](audit-sentences.txt). Only a person changes that file.

| Part | Content |
| --- | --- |
| [`proofs/`](proofs/README.md) | Scripts that repeat proofs, with the Lean files that they run |
| [`zkir/`](zkir/README.md) | Midnight's own ZKIR tools, to check compiler output |
| [`localnet10/`](localnet10/README.md), `localnet/`, `persistent-local-smoke.sh`, `persistent-local-preview.mjs`, `persistent-local-recovery.py`, `grouped-call-localnet.sh` | A disposable local ledger, and programs that call it |
| [`preview/`](preview/README.md) | Wallet checks |
| `audit-sentences.txt`, `lean-file-seconds.json`, `code_rules/`, `record-pins/`, `compact-reference/` | Data and code for the checks |
| `required-checks.py`, `quick_commands.py`, `clippy-rules.sh`, `impact.py`, `build_queue.py`, `lean_imports.py`, `lean_answer.py`, `check-*`, `FirstStates.lean`, `LanguageKinds.lean`, `LanguageCoverage.lean`, `language_coverage.py`, `compare-compiler.py`, `compare-forms.py`, `list-*`, `count-*`, `review-*`, `review_*`, `offline_cost.*`, `run-*`, `summarize-*`, `bare-*`, `query-*`, `inventory-*`, [`long-checks.py`](../docs/development/long-checks.md) | Checks and reports |
| `replay-*`, `record*`, `refresh-*`, `regenerate-*`, `evidence*`, `live*`, `native_*`, `pending_evidence.py`, `host-results.py`, `reconcile_pending.py`, `join-next.py`, `lost_tests.py`, `proof_*` | Evidence records |
| `random-contracts.py`, `random_contracts.py`, `random_faults.py`, `check-random-contracts.sh` | [Random contracts](../docs/designs/random-contracts.md), judged by the pinned Midnight code |
| `rehearse-quick.py`, `pull_request_steps.py`, `planted-faults-early.py`, `job_time.py` | The checks of a pull request on your computer, and the clock of its jobs |
| `project*`, `Project*.lean`, `Brief.json`, `release/` | Parts of the `noctium` command, its trial and the archive for users |
| `build-site.py`, `noctium-dev-env.sh`, `cargo*`, `compiler_identity.py`, `execution_identity.py`, `run_identity.py`, `midnight_targets.py`, `development_chain.py`, `compact_tools.py`, `proving_parameters.py`, `paused*`, `prune-local-lake-cache.py`, `ledger_workers.py`, `lean-mutations.py`, `frontend_message_cases.py`, `helper_mutations.py`, `lean_mutation_result.py`, `lean_mutation_overlay.py`, `lean_mutation_parts.py`, `impact_mutation_cases.py`, `lean-call-mutations.json`, `zkir_mutation_cases.py`, `lean-mutations.tsv`, `lean-mutation-secondary.tsv`, `lean-mutation-library.tsv`, `lean-mutation-silent.tsv`, `rust_test_inventory.py`, `scalar_source.py`, `started_by.py`, `claim_fixtures.py` | Build, versions and shared code |

## Where to read more

- One short check of the compiler: `bash scripts/check-source.sh bounded-witness`. The long one: `bash scripts/check-lean.sh`.
- The evidence for one capability: [query-capability.py](../CONTRIBUTING.md#look-up-capability-evidence).
- The proof scripts: [proofs/README.md](proofs/README.md). The evidence steps: [evidence-refresh.md](../docs/development/evidence-refresh.md).
