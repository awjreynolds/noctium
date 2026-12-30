# Contributing to Noctium

You need no agent and no special access to send a change. Build the compiler, make a small change with a test, and open a pull request.

## Build

Install Git, Python 3 and [elan](https://github.com/leanprover/elan#installation). Elan installs Lean 4.35.0, which this repository pins.

```sh
git clone https://github.com/awjreynolds/noctium.git
cd noctium
lake build
```

[How the compiler works](docs/compiler.md) shows the stages. Each top source directory has a README that says what is in it. The [glossary](GLOSSARY.md) explains the words.

## Test

Run `lake build Proofs` to check every Lean file under `Noctium/` and `proofs/`, including modules nobody imports. Plain `lake build` skips some of these files.

Run one Lean test and one quick check of the repository:

```sh
python3 scripts/check-unrun-lean.py tests/StructuredCells.lean
python3 scripts/check-branding.py
```

A Lean test passes when Lean reports no error. The command first compiles what the test imports. Plain `lean` loads old module files from a copied `.lake` without a warning, and then it can crash or give a wrong result. [tests/README.md](tests/README.md) says which test belongs to which stage. To test a contract project, use [`noctium test`](docs/guide/testing.md).

## Development checks

The [map of the checks](scripts/README.md) says which check to run for a change, how to call it and what its refusal means.

Run the affected checks locally and include their results in the PR. Automatic
PR checks cover changed lines, Python and shell syntax, branding and retained
evidence. They read stored receipts and repeat no ledger call, so a green result
shows that the records agree, not that the current code works. They never build
the compiler or run a Lean test. A PR that changes
only Markdown or agent configuration skips this workflow. A separate workflow checks
relative links on every PR.

The same checks run on your computer. The script reads them from the workflow files, so there is no second list:

```sh
python3 -B scripts/rehearse-quick.py         # staged changes, about one minute, longer when a slow check reads them
python3 -B scripts/rehearse-quick.py --full  # every step of every pull request job, about ten minutes
```

When a Lean file changed, `--full` also compares the [published theorems](docs/proofs.md#what-each-theorem-assumes) with their list, about five minutes more. No job on GitHub does that for a pull request. A person can [start it there](docs/development/long-checks.md). If you change a theorem on purpose, run `python3 scripts/proofs/published-statements.py --write` and read the difference.

`prek install --scope worktree` runs the first one at each commit of this worktree. A step that lacks a tool here says `NOT RUN`, and then the result is not green. `scripts/pull_request_steps.py` lists every workflow key, action and command that the script knows. Add a new one there, otherwise nothing runs. If you take a command out of a workflow on purpose, accept it with `--dropped COMMAND`, or for the hook with a line in `NOCTIUM_DROPPED`. Report a change as ready only with the line `SHORT CHECKS GREEN <commit>` of the full run.

Before you hand off a change, run `python3 -B scripts/refresh-evidence.py --touched main`. Commit first. It names the evidence steps and pins that your change reaches and runs the short ones, five minutes at most.
After you change a pinned file, renew its digest with a passed run of the named step, or list it as open with `python3 -B scripts/pending_evidence.py --base main --hold 'REASON'`. Commit both `docs/compatibility/pin-runs.json` and the runner receipt under `docs/compatibility/pin-passes/` after `--renew`. Older checkpoints without receipts need a fresh run.

Local renewal checks the log bytes against the checkpoint digest and requires the step’s completion line and a closed pass. The PR gate checks the step, pass result, log digest and commit against the separate receipt. It checks commit ancestry, the current pin set and the holders and pinned files against that revision, excluding declared step outputs from the file comparison. Missing or unverifiable renewals stay open. CI has no local log and does not repeat the run. The receipt is a contributor attestation. CI cannot authenticate the receipt, detect a coordinated forgery of both files or prove execution.
Run `python3 -B scripts/refresh-evidence.py --dry` after you change a step or its programs. It starts every step without the work and names each fault.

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

For build, CI and backlog maintenance, use the [engineering baseline](docs/research/engineering-readiness.md). Follow the [working rules](AGENTS.md) for build directories, temporary files and code style.

## Add an operation

An operation on the ledger touches several files. [Follow a Counter read through the compiler, host and proofs](docs/add-an-operation.md). `counterLessThan` compares a Counter with a limit. Search for its name:

```sh
git grep -n counterLessThan -- Noctium runtime/src tests proofs
```

| Step | Where | What you add |
| --- | --- | --- |
| 1 | [IR/Effect.lean](Noctium/IR/Effect.lean) | The operation as a Lean value. Its type rules and refusals are in [EffectValidation](Noctium/IR/EffectValidation.lean) |
| 2 | [EffectStep.lean](Noctium/Semantics/EffectStep.lean) | What it does to the state |
| 3 | [Disclosure.lean](Noctium/Disclosure.lean) | What it makes public |
| 4 | [Grammar.lean](Noctium/Frontend/Core/Grammar.lean) | The syntax |
| 5 | [AppendEffect.lean](Noctium/Backend/Impact/AppendEffect.lean) | The ledger instructions. Their fields are in `FieldGroups.lean` beside it |
| 6 | [OperationJson.lean](Noctium/Backend/OperationJson.lean) | The form in the plan file |
| 7 | [plan.rs](runtime/src/plan.rs) | The host's reading of the plan file |
| 8 | [tests](tests/README.md) | An accepted call, the limits, and each refusal |

An operation that only computes a value has no ledger instruction. It needs a rule in [Expression.lean](Noctium/Backend/Zkir/Expression.lean) in place of steps 5 to 7. Its grammar goes into [Syntax.lean](Noctium/Frontend/Syntax.lean). A form for numbers or Booleans is then read in [Surface/Number.lean](Noctium/Frontend/Surface/Number.lean), and Lean names every rule that misses the new case. Lean reports many of the places that you forget, but not all. The whole-call check refuses a new operation until it has a rule and a proof in [proofs](proofs/README.md). Without them the operation stays outside the main theorem. Say so in the pull request.

Ask in an issue first when the change adds syntax or changes what an existing contract means.

## Send a change

1. Pick an [open issue](https://github.com/awjreynolds/noctium/issues), or open one. The [ticket guide](docs/agents/issue-tracker.md) explains the labels, how to ask for an assignment and what the pull request must say.
2. Work on a branch in your fork: `gh repo fork awjreynolds/noctium --clone`. Your fork is `origin` and Noctium is `upstream`.
3. Break your code on purpose, one fault at a time. A test must fail for each fault. Put the code back.
4. Open a pull request. Link the issue. Say what the code does now, which checks you ran, and what they do not show.

### What a useful change includes

- A bounded problem and an explanation of the resulting behavior.
- Tests at the affected boundary, including invalid inputs and failure behavior where relevant.
- For language or lowering changes, updated semantics, disclosure rules and preservation evidence, or an explicit unsupported gate.
- For proof changes, the exact statement, subject, assumptions and observer scope. Include a negative case which rejects the relevant source or artifact mutation.
- The result of `python3 -B scripts/refresh-evidence.py --touched main`, with the name of each reached step that did not run.
- For native claims, the exact source revision, profile, toolchain and retained public evidence. Keep private witnesses, wallet seeds and private journals out of commits.

Keep source semantics, formal models and native implementation evidence distinguishable. A passing fixture does not establish generic compiler correctness. A functional theorem does not establish privacy.

Keep secrets and private inputs out of pull requests. Report security issues through the [private reporting route](SECURITY.md).

## Where to read more

| Work | Start here |
| --- | --- |
| Lean authoring and compiler | [Architecture and boundaries](docs/designs/architecture.md), [example contracts](examples/README.md) and the matching [language implementation guide](docs/README.md#language-and-capability-references) |
| Runtime, SDKs and private state | [Portable runtime](docs/designs/portable-runtime.md), [private-state lifecycle](docs/designs/private-state-lifecycle.md) and [native client](docs/development/native-client.md) |
| Proof and release evidence | [Proof chain and reproduction](docs/README.md#follow-the-proof-chain), [proof registration](docs/development/proof-registration.md) and [native deployment audit](docs/development/private-claim-deployment-audit.md) |
| Compiler proof and native conformance | [Roadmap](docs/ROADMAP.md), [native inventory and target profiles](docs/compatibility/comparison.md) and [proof-linked conformance work](https://github.com/awjreynolds/noctium/issues/35) |

If a behavior or boundary is unspecified, capture the decision and proposed acceptance check in a linked Wayfinder issue. Once agreed, record the design in `docs/designs/` when later tickets will depend on it. Link the implementation issue and its focused evidence back to the design.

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
in an empty target. A worktree's target can take several GB and goes away with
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

## Work with coding agents

Many changes here are made with Codex or Claude Code. The [ticket guide](docs/agents/issue-tracker.md) holds for them too. The [orchestration strategy](docs/agents/orchestration.md) says how to start an agent session and how the work is led.
