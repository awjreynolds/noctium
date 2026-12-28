# Reuse of evidence and choice of tests

Status: design with measurements on `e6579e6f0`. Stage 1, the choice of Lean tests, exists as `scripts/impact.py`. The refresh still uses one fingerprint over all files. Nothing here changes it.

## Decision

1. **Do not carry evidence from one version to the next with a fingerprint for each step.** Over the last ten merges it would have saved 6 to 20 hours of 206, and 3 hours once the forced cases below apply. It needs a complete list of what each step reads, and 18 of 19 traced steps read files that the best derived list does not name.
2. **Choose tests by reach during development.** A wrong choice there costs a late failure, because the full run still follows. Over the last 339 commits, 34% of the Lean test runs would have been needed.
3. **Later, inside one refresh session only:** after a repair, keep the passed steps whose measured inputs did not change. Build it with the sandbox described below, or not at all.

A step that runs again without need costs time. A step that is kept without right makes a false claim. The second is worse, so every doubtful case below runs again.

## What decides today

`sources` in `scripts/refresh-evidence.py` hashes every tracked file except generated and paused ones. `fingerprint` joins that hash with the session name, the graph entry, the named external inputs and the results of the steps in `after`. One changed README changes every fingerprint.

Two properties matter for any replacement:

- The graph declares outputs, external inputs, products and order. It declares no source file that a step reads.
- A step without outputs passes its own fingerprint to later steps. R4 has no outputs and reads the whole repository. A change that reaches only R4 therefore changes the fingerprint of R5 and of most later steps. 65 of the 157 `after` edges looked like order without data in the scripts. A finer rule must divide `after` into order and data first.

## What the steps read

### Method

Each step ran in its own clone. Two independent recorders watched it: the library `scripts/proof_opens.c`, which reports every open, and file access times set back before the run. For the Python tests that ran alone in a clone the two lists were equal, except where a system program did the reading.

- The library does not load into programs of macOS, such as `/usr/bin/git`. It sees their arguments, not their reads.
- Access times also count other processes. They do not see a file that `cp -c` clones.

Compared with: the derived list of `reached` in `scripts/evidence_touch.py` as Night 228 had it before this measurement. That file has since taken in the missing files of the table. It follows the script names in the step, the names of tracked files in those scripts, the compiler and the runtime. It names the toolchain files, workflows, driver and graph as reasons to run everything, so they are not counted as missing.

### Derived map and recorder events

The graph declares no source input, so the table cannot compare a declaration with a measurement. It compares the derived map with the opens that the recorder saw. Files known only from their access time are left out. Samples from a clone that two runs shared were discarded for access times. Every count of files read is a lower bound, also for a complete trace: another machine state or another branch of a program can read more.

| Step | Kind | End of the trace | Opened | Derived | Opened, not derived |
| --- | --- | --- | --- | --- | --- |
| R2 | Lean, Python | complete | 692 | 1,022 | 24: `Main.lean`, Rust test files, fixtures |
| R3 | Lean, Python | complete | 76 | 576 | 3 driver files |
| R6-c1 | Lean, shell | complete | 167 | 623 | 2 driver files |
| R6-i4 | Python | complete | 19 | 7 | 12: eight `proofs/SDKScalar*.lean` and others from a list |
| R7-a | Lean, Python | complete | 445 | 682 | 2 driver files |
| R7-c | Node, Lean, Compact | complete | 124 | 969 | 3: driver files, `UnshieldedSendZero.compact` |
| R7-b | Python, Node | stopped at its Cargo build | 97 | 955 | 2 driver files |
| R6-a0 | Lean | review stop | 129 | 611 | 1 driver file |
| R6-i0 | Python | review stop | 77 | 1,638 | 4: three host replays and one Python test |
| R6-b | Lean, shell | stale pin | 79 | 835 | 1: `scripts/proof_replay.py` |
| R6-a4 | Lean | stale pin | 109 | 877 | 0 |
| R9d-Standard | Lean, Python | stale receipt | 79 | 598 | 3 driver files |
| R9d-claim | Python | stale receipt | 12 | 650 | 4: driver files, `record-pins/private-claim.json` |
| R11 | Python | missing product | 16 | 955 | 2 driver files |
| R11-pins | Python | stale pin | 18 | 663 | 4: driver files, `record-pins/live-receipts.json` |
| R12-list | Cargo, Python | stopped after 18 minutes | 2,196 | 946 | 1,431: matrix, receipts, runtime tests |
| R16-pending | Python | missing input | 18 | 797 | 10 |
| R16-site | Python | missing session | 1,424 | 991 | 1,213: all pages |
| R16-review | Python | missing record | 107 | 749 | 84: records from the KEEP list |

The driver files are `scripts/proofs/pin_review.py`, `scripts/proofs/reviewed-inputs.json` and `scripts/cargo-target.sh`. The driver starts them for every step. A trace that ends early shows a lower bound.

Both directions are wrong. The derived list is often five to eight times too long, because one shared script names many files. It is also incomplete, because programs read lists: a JSON file, a glob, `git ls-files`. **11 of the last 339 commits changed a file that R3 or R6-c1 opened, while the derived map named nothing.** These are 11 missed dependencies. No step ran again, so they do not show 11 changed results. A fingerprint over the derived map would have kept the step each time.

What stays unknown:

- 56 of the 75 steps have no trace, so their inputs are known only from the derived map.
- 13 of the 19 traces ended early.
- The 1,431 files of R12-list are counted by folder only.
- Reads by `stat`, by a macOS program and inside a container are not in the lists.

Not traced: any step with Docker, a ledger or a proof. 18 steps have a ledger port. Their node, indexer and proof server run in a virtual machine that neither recorder can see. R12-list and R7-b are the only traces with Cargo. Both were stopped during the build, because this study allowed none.

### Lean is different

A Lean file names everything it imports. For all 21 complete Lean traces, the `.olean` files opened were exactly the import closure, from 0 to 348 modules. Lake knows this already. Cargo writes the same knowledge to its `.d` files, for sources but not for files that a test opens while it runs.

## Input set of a step, if reuse is built

| Part of the key | Source | Rule |
| --- | --- | --- |
| Files | measured list of the last pass | hash of each content, and of the kind and mode |
| Folders | listed folders | hash of the sorted names, so that a new file counts |
| Absent files | failed opens | "absent" is a value, so that a file that appears counts |
| Answers of Git | every call of `git`, with its arguments | hash of the answer. Two commits with one tree give different answers for `HEAD`. Without the answer the step is never reused |
| Answers of `stat` | every probe for existence, size or time | the answer is a value, also "absent". A probe leaves no open, so today's recorder misses it. Without it the step is never reused |
| Step text | the `case` body and the driver text outside all bodies | not the whole driver file |
| Graph entry | already in the key | keep |
| Earlier steps | hash of the outputs and products used | an order edge needs a pass, not a value |
| Lean | binary of the pinned toolchain, `lakefile.lean`, manifest | full run on a change |
| Rust, Node, Python, Compact | hash of the resolved program | version text is not enough |
| Images | digest from the engine, not the tag in the source | full run on a change |
| Environment | the variables that the driver exports, with paths made relative | already done in `proof_replay.py` |
| Network | none allowed | the sandbox denies it, except loopback for ledger steps |

### An undeclared read must fail

An exit code is not enough. The experiment: 68 Python tests ran in `sandbox-exec` with every tracked file unreadable except the measured ones. All 68 passed, so the measured lists were sufficient. Then one real input at a time was taken from the list.

| 408 removed inputs | Count |
| --- | --- |
| The test failed | 406 |
| The test passed in silence | 2 |
| The recorder named the file | 408 |
| Neither noticed | 0 |

The two silent cases read a file, failed, and went on. So a pass counts only if three things hold:

1. The step exits with 0 under a sandbox that denies every undeclared read.
2. The recorder names no undeclared file or folder.
3. The kernel log holds no `Sandbox: ... deny` line for the step. This also covers macOS programs. A probe with `cat file || true` exited with 0, and the log named the file.

A missing recorder, an incomplete trace or a gap in the log means that the step has no key and runs again.

The recorder does not see `stat` or the answers of Git today. The experiment removed files that a test opens. It says nothing about these two. Until both are recorded, a step that calls Git or probes for a file has no key. The driver itself asks Git for the common folder, so this is every step.

### Steps that can never be reused

| Steps | Reason |
| --- | --- |
| R4, R16-quick | run the tests of the whole repository, or read every tracked file |
| R16-pending, R16-site, R16-review | judge the whole set of evidence of this version |
| R15, R12, R12-list, R11, R11-pins, R8-run-review, R6-j | review or bind the results of this round |
| R13c | measures time |
| All 18 ledger steps | a node, an indexer and a clock outside the recorder, and a receipt that names its commit |

These 31 steps take 14.0 of the 20.6 hours. 44 steps with 6.6 hours remain, and 17 of them end in a review.

## The last ten merges

The hours are the sum over all steps, not the time on the clock. For 46 steps they are the median of Night 141's passed runs, 5.8 hours together. This is the "5 to 6 hours" that we usually name. The other 29 steps never passed in those rounds. Their 14.8 hours are estimates from Night 141's plan, 4 of them for the review in R15. The whole graph is 75 steps and 20.6 hours. R10 and R13 do not run by decision.

"Direct" is the lower limit: only steps that read a changed file, if every renewed output stays equal to the byte. "With results" adds each step that reads a result of such a step. Both use the derived list, today's graph and today's scripts.

| Merge | Files | One fingerprint | Direct | With results | Also forces everything |
| --- | --- | --- | --- | --- | --- |
| `e6579e6f0` batch 23 | 1,222 | 75, 20.6 h | 75, 20.6 h | 75, 20.6 h | toolchain files, workflow, driver |
| `f06ae8c13` batch 21 | 205 | 75, 20.6 h | 74, 20.4 h | 74, 20.4 h | toolchain files, workflow, driver |
| `86e4ac510` site | 33 | 75, 20.6 h | 42, 16.2 h | 74, 20.4 h | workflow |
| `03ed8ca67` batch 20 | 1,689 | 75, 20.6 h | 75, 20.6 h | 75, 20.6 h | toolchain files, workflow, driver |
| `b71952b88` big bang 19 | 4,896 | 75, 20.6 h | 75, 20.6 h | 75, 20.6 h | toolchain files, workflow, driver |
| `e8bf5b5a3` big bang 16 | 98 | 75, 20.6 h | 66, 20.0 h | 74, 20.4 h | workflow |
| `f86e69238` big bang 14 | 255 | 75, 20.6 h | 74, 20.4 h | 74, 20.4 h | workflow |
| `ca9c58675` big bang 13 | 34 | 75, 20.6 h | 68, 20.1 h | 74, 20.4 h | workflow |
| `28361bcce` documentation | 7 | 75, 20.6 h | 23, 7.4 h | 39, 16.0 h | nothing |
| `8ba79a77b` big bang 12 | 38 | 75, 20.6 h | 68, 20.1 h | 74, 20.4 h | workflow |
| **Sum** | | **206 h** | **186 h** | **200 h** | |

A merge is large, and a large merge touches something that everything reads. With the steps that can never be reused, even the documentation merge needs 47 steps and 18.1 hours. With the forced cases below, only that merge saves anything.

Single commits differ. For the 339 commits of batch 23, half reach at most 22 steps directly, 8.7 hours, and a quarter at most 4 steps, 0.9 hours. With results the quarter is at most 6 steps, 2.5 hours, and the median is 74 steps. This is the case of a repair in the middle of a refresh. It is the only place where reuse of evidence pays.

## One map for all tests

`scripts/evidence_touch.py` holds the one rule for a full run, `full_reason`, and the reach of the evidence steps. `scripts/impact.py` derives the inputs of the tests and asks the same rule. Each `reached(root, changed)` returns why everything must run, or nothing, and the changed files that reach each check. One command lists both.

| Level | Rule | Effect on 339 commits |
| --- | --- | --- |
| Lean, 1,593 files | import closure, every named file. 207 files that take a variable or list a folder always run | 34% of the file runs |
| Library `Noctium` | `lake build` decides | incremental |
| Rust, 450 test programs and the library | any change in `runtime/src`, or in a file that it names, reaches all | 92% of the program runs. The library names files in the whole repository. Cargo decides what to compile |
| Python, 223 files | always all | 0% saved |
| Node, 54 files | imports and named files. Any file in `sdk/` reaches each SDK test, because they import built files. Four always run | 31% of the file runs |
| 20 quick steps | always all | 0% saved |
| Generated output | any changed Lean file reaches the comparison with the committed files | CI job `lean`, `native_preflight.py` |

The shares come from the production function `decide` with the changed files of each commit. The inventory is fixed: the files of `ba464d661` joined with `9b3c8ac09`, not those of each commit. 73 commits force a full run: 48 by a deciding file, 21 by a file that no rule covers and 4 by a file that is gone.

Python gains nothing because their runner and most helpers list folders. With measured lists, 103 traced tests would fall from 809 to 223 seconds for each commit. That is not worth a stored list that can be wrong.

A change to a central compiler file still selects 1,427 to 1,537 of 1,582 Lean files. The choice saves time for commits outside the compiler, which are 320 of the 339.

## Cases that force a full run

1. Lean, Rust, Node or Python version, `lakefile.lean`, any lock, package or tool settings file.
2. `midnight-releases.json`, a target profile, an image digest.
3. A workflow file, a test runner, `evidence-graph.json`, `evidence-steps.sh`, the scheduler, `evidence_touch.py`, `impact.py`.
4. A changed or new file that no check reads. Only prose and the Lean files of the library are exempt. Lake builds those.
5. A deleted or renamed file that no remaining file names.
6. An undeclared read in any run.
7. Before a release, and before a page says that a version is checked.
8. **Seven days** since the last full run of all tests, or 100 merged commits, whichever comes first. The map does not see changes of the machine, and a fault in the map stays hidden until then. Seven days bounds the search to about one batch. For evidence there is no such time: it holds for the version that it names.

`full_reason` enforces cases 1 to 5 for files in the repository. Images written in scripts and cases 6 to 8 are not enforced yet.

## Experiment: does the chosen part catch the faults?

| Faults | Source | Pairs of fault and check | Missed |
| --- | --- | --- | --- |
| 518 Lean faults | Night 195, `d6b80c8a0`, each with its proved check | 520 | 0 |
| 186 Lean, Rust and Python faults | reports of Nights 203 to 214, assigned by hand | 186 | 0 |

The map chose the checks. The catches themselves come from the recorded runs of those nights. They were not repeated, except for the live case below.

The result counts only if a wrong map fails. Three wrong maps did:

| Wrong map | Of 518 faults missed |
| --- | --- |
| Direct imports only | 372 |
| Imports of imports only | 149 |
| `Frontend/Core.lean` left out | 193 |

The experiment found two holes, both closed:

- The unit tests in `runtime/src` had no entry.
- Three encoder faults of Night 206 are caught only when CI compares fresh output with a committed file. No test does it. The entry for generated output came from this.

A test of the map found a third: a test that always runs counted as cover for an unknown file, so the file forced nothing.

One live case. `claim1` removes a domain check in `Noctium/Claim.lean`. The map chose 239 of 1,575 Lean files. `--run-lean` compiled them with their imports, and one failed: `tests/Claim.lean`, at the check that Night 195 names. It also named six prepared files that need their own CI job. Then the 1,336 files that were not chosen ran with the same fault in place, and none failed. The base held the repair of `examples/Owned/Proof.lean` from main.

Weak points of this proof: for most compiler faults the choice contains over 90% of the files, so a miss is unlikely there. 117 of the 186 later faults belong to Python tests, which always run. The hard cases are the 40 files chosen for `Claim.lean` and the data files.

## Risks and the faults a check must catch

| Risk | Planted fault | Caught today by |
| --- | --- | --- |
| Import of an import not followed | follow direct imports only | `tests/test_impact.py` |
| `public import` not read | read `import` only | same |
| New, deleted or unknown file | ignore each | same |
| Named folder | ignore folders | same |
| Input from a variable | drop the rule | same |
| Python runner reads more than the test | drop the runner | same |
| Undeclared read with exit 0 | remove one input from the list | experiment above, no committed check |
| Folder gains a file | add a file to a listed folder | needed for stage 3 |
| Absent file appears | create it | needed for stage 3 |
| System program reads | `cat file \|\| true` | probe above, needed for stage 3 |
| Tool changed, same version text | replace the binary | needed for stage 3 |
| Order edge taken for a data edge | change only the output of a parent | needed for stage 3 |
| Old `.lake` or Cargo target with another version | copy a changed build | `lake build --no-build`, own target for each checkout |

20 faults planted in `impact.py` and 6 in the runner each failed a named test. The rule for a full run has its own tests in `tests/test_evidence_pins.py`.

## Stages

| Stage | Content | Cost | Recommendation |
| --- | --- | --- | --- |
| 1 | Choice of Lean tests before a push. The full run stays before a merge | built | use it |
| 2 | Evidence steps through Night 228's command. It took in the undeclared reads above after this measurement. Advice only | built | use it |
| 3 | Reuse after a repair inside one session: order and data edges apart, sandbox, recorder, kernel log, keys. First for the 27 steps without ledger and review | 6 to 10 engineer-days, an estimate: 2 to 3 for sandbox and kernel log, 2 to 3 for a recorder with `stat` and Git answers, 2 to 4 for keys, edges and planted faults. One full refresh with traces comes on top | only if repairs keep restarting refreshes. First group repairs |
| 4 | Reuse of evidence between versions | after 3 | do not build |

Cheaper than stage 3, and safe today: put the review stops first, collect all failures of a round, repair once, and refresh once for each version.

Use of stage 1:

```sh
python3 -B scripts/impact.py --base main
python3 /path/to/heavy-wide.py python3 -B scripts/impact.py --base main --run-lean
```

The first command lists the chosen tests of each kind. The second builds the library and compiles the chosen Lean files with the checks of the full sweep. When the map cannot tell, both take everything. Exit 0 means that all chosen files passed, 1 that one failed, and 3 that they passed but a named CI job must still compile a chosen file that needs preparation.
