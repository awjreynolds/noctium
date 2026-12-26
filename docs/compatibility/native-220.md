# Native acceptance for the fixed 220 capabilities

[Assurance roadmap](https://github.com/awjreynolds/noctium/issues/94) · [Acceptance table](native-220.json) · [Wider release goals](GOAL.md)

## Scope and evidence

Version 1 takes every feature outside noctium-extension from the unchanged [inventory](compact-feature-matrix.json) at 00aaaa196402f7e2ac4be2c964837005f6f2d758. Exclude C-NATIVE-POSEIDON. The 220 ASCII-sorted IDs, each followed by LF, hash to c59e8f26b4d5cb114bcff595503863e9a3d0b55019448139ca402e3e81758562. The reference is Compact 0.36.1, language 0.28.0, source 7fa3a117c5e7efe9d2c51da04263e5f0b3509144. The native target is Ledger 10 with ZKIR 4.0.0-rc.2. No row has been replayed on Ledger 10 yet. The accepted results in the table and in the replay record come from another target.

Each row names a responsible work area, production path, domain, observable outcomes, check and outstanding work. Dependencies refer to required behaviors. The issue assignee owns changes within the area. Read the original sources named by the matching inventory ID alongside each domain. Current implementation limits describe gaps wherever the reference admits more. A check exercises the named path. Additional observations in the success, boundary and requiredWork fields remain mandatory. A standalone codec, partial implementation or narrower example never establishes the whole behavior.

Use Lean 4.35.0 and Rust 1.100.0. Build Noctium.Cli, Noctium.Compiler and Noctium.Frontend with Lake before interpreted emissions. Build noctium for executable commands. Use a fresh worktree with shared caches per CONTRIBUTING.md. Run commands from its root with ROOT pointing to the main checkout for retained inputs. Inspect commands before execution, verify retained input identities, use fresh output directories and remove owned outputs after inspection. Treat missing parameters and zero executed tests as missing evidence. Never use production wallets or spend funds. Historical Compact observations supply reference values only.

Run from the repository root.

```sh
python3 scripts/check-native-220.py
python3 tests/test_native_220.py
python3 scripts/check-native-220.py --final
```

The first command checks scope, paths, dependencies, result bindings and the [replay record](native-220-replay.json). The last rejects any outstanding row. Neither runs commands from the table. The [replay runner](#replay-the-rows) does. Review the actual execution record independently. Require source and native checks for observable execution, decoded bytes for artifact claims, host calls for SDK behavior and finalized receipts plus observed state for settlement. A checker pass alone supplies no settlement evidence. Retain the exact revision, profile, inputs, successful and adverse observations, test count, and the reviewer decision. Recheck affected inputs after integration. Any unresolved interpretation or unavailable evidence keeps the row open.

Keep requiredWork frozen, including each initial gap. Some criteria have changed since Ledger 9; [this list](native-220-criteria.md) gives the reason for each. For accepted rows attach a result with an explicit resolution. The result of an open row (`needs evidence`) comes from an earlier run, which may have used the earlier target. It does not show the present text of the row and is no evidence for the current target, and its `files` can leave out files that are no longer in the repository. The observation of an open row can also be older than the `revision` of its record, and its text can have changed after its last run. `rebind` sets its `passed` to false, because no accepted run shows that text. Do not set status to accepted by hand: [`rebind`](#replay-the-rows) does it with the line of a reader. Bind the subjectSha256 from the checker to the frozen criteria and check, files to SHA-256 digests for the profile, production paths, evidence, relevant transitive inputs and record, and revision to the tested commit. In testFiles, `rebind` lists each repository file that the tests opened, with its digest. Do not edit that list by hand. Identify positive and negative assertions and review. The record is a shared JSON file with revision, profileSha256 and observations keyed by ID. Each observation carries subjectSha256, positive, negative and passed. The checker inspects source-bound JSON in the evidence list and result files automatically. Review prior evidence against current inputs, including changes outside the listed paths. The checker verifies bindings. Independent review establishes whether the evidence proves the stated outcomes.

## Replay the rows

`scripts/replay-native-220.py` runs each row's command, named checks, bound Lean programs and recorded emissions on the current checkout. The [recipes](native-220-recipes.json) give the inputs that a named check needs beyond the row command, such as emitted sources, Compact observations and pinned downloads.

```sh
python3 -B scripts/replay-native-220.py run --budget 540
python3 -B scripts/replay-native-220.py run --changed runtime/tests/opaque_cells.rs
python3 -B scripts/replay-native-220.py status
python3 -B scripts/replay-native-220.py rebind
```

`run` stores each step under `build/native-220/` by the content of its inputs, including the compiler and library modules that are built. A command shared by several rows runs once, and an emission that keeps its bytes keeps the test results that read it. Exit status 75 means the budget ran out, and 76 that free disk space fell below `--min-free` GiB. Run the command again to resume. `--changed` selects the rows that can depend on the given files, from their recipes and from the files that their tests opened in the last run. A row without a stored run is selected too. A compiler or runtime library file selects every row.

The runner loads `scripts/record_opens.c` into each test program with `DYLD_INSERT_LIBRARIES` on macOS and `LD_PRELOAD` on Linux. It needs a C compiler and no special rights. The library records each file and directory that the program opens, also when the test builds the name from parts or a runtime function reads the file. A stored pass counts again only while those files, and the files that the compiler built into the program, are unchanged. A program that leaves no recording fails its row. The recording does not show a test that only asks whether a file exists. It also misses files opened by a macOS system program that a test starts, such as `/bin/cat`, because macOS does not load the library there. Inputs of Node and shell checks still come from the file names in their scripts.

`rebind` needs a clean checkout. It replays every row in an empty state directory, `build/native-220/rebind/REVISION`, so it reuses nothing from another run or revision. It also builds the tests in that directory, because Cargo can take a program that another checkout built in a shared target directory for a current one. Only a rebind of the same revision continues in that directory. It then records current hashes, but only for accepted rows whose evidence holds. Commit its output as a separate change.

`rebind` keeps the status of a row or lowers it. A row that passes while it is open stays open and gets `awaitsReader` in the replay record, because a check can pass before it shows everything that the row asks for. A reader accepts such a row with a line in a tab-separated file:

```sh
python3 -B scripts/replay-native-220.py rebind --reviews reviews.tsv
```

The columns are `id`, `commit`, `reader`, `success`, `boundary` and `requiredWork`. `commit` is the full hash of the replayed commit. The last three say how the evidence shows that criterion. The rebind stops before the first check when a line names another commit or a row that is not open, or when a column is empty. It copies the line into `result.acceptance` of the row if the row also passes. Keep the file outside the checkout or in an ignored folder.

The replay record gives each row one state.

| State | Meaning |
| --- | --- |
| replayed on current source | Every check passed. No cited receipt describes a network run. |
| receipts match identical artifacts | Every check passed, and the current compiler emits every circuit and plan digest in the cited network receipts. The network run itself was not repeated. |
| stale, needs a new receipt | Every check passed, but a cited receipt names other artifacts, none, or no circuit and plan for one of its bundles. `needs` lists the run to repeat. |
| failed on current source | A check failed. `needs` names it. |

A stale or failed row returns to `needs evidence`, as does any row that depends on it or on a row that awaits a reader (`blockedBy`). The earlier result stays in the table for reference. The checker recomputes each receipt comparison from the receipt and the recorded matches. It cannot confirm the matches themselves without the compiler, so trust in them rests on the replay.

The replay needs these retained inputs, each pinned by digest in the recipes: K9 to K17 proof parameters, Compact 0.38.0 with its runtime, and the native ZKIR tool. It looks in `build/native-220/`, `build/` and the main checkout named by `NOCTIUM_CHECKOUT`. A missing input fails the check that uses it.

Some tests also read an optional input and leave out a comparison without it. The recipes supply every such input, so a replay makes the comparison: the emitted `NativeCounter` for the Counter snapshot test, the C++ client for the two `merkle_reads` tests, the compiled merge for the shielded merge test, and the Lean history for the bounded scalar replay. A plain `cargo test` without these variables does not.

Some tests read circuits, plans and witness programs that are committed as fixtures. Such a test says something about the current compiler only while the committed file equals its output. The `committed` recipes give the Lean source and emission options of each file, or of the `files` in a directory, and the replay compares every file before it accepts a check that reads it. A file without a source has a `reason` and a `sha256` instead: a circuit written by hand, a plan without operations, or output of an earlier compiler kept for its layout. `--update` never changes such a file. The comparison covers every file that the test program names, so it can include files that one test does not use. The `committed` command builds the compiler, compares every tracked compiler output file, whether or not a check reads it, and fails for a missing file or one without a recipe. Start the [committed circuits workflow](../../.github/workflows/committed-circuits.yml) by hand to run the comparison. With `--update` it replaces the files that differ:

```sh
python3 -B scripts/replay-native-220.py committed
python3 -B scripts/replay-native-220.py committed --update
```

After an update, run the tests that read the changed files. Do not take an expected value from the new circuit: a digest, size or key regenerated with the circuit it describes shows nothing.

An `assemble` entry in the recipes or in `runtime-suites.json` names one entrypoint. The runner builds its key bundle from current source. It then compares the plan, the circuit and the verifier key with the digests in [key-bundle-digests.json](key-bundle-digests.json). A changed or unrecorded digest fails the check or test program that needs the bundle, and the message names the entrypoint with the old and the new digest. A stored row outcome that used a bundle is no longer valid after a recorded digest changes. The manifest digest is not recorded, because it changes with every compiler version. `bundles` compares all of them, and only `bundles --update` writes the file:

```sh
python3 -B scripts/replay-native-220.py bundles
python3 -B scripts/replay-native-220.py bundles --update
```

A recipe can also list `reads`, file patterns whose content the command does not name itself. `receiptChecks` maps a local receipt to the check that reproduces it. A row that cites the receipt runs that check.

### Repeat a live run

`scripts/replay-live-receipts.py` repeats the development-network run behind a live receipt. The [live recipes](native-live-recipes.json) name the funded test, its entrypoints and the reported fields that must hold, such as a rejection before submission. It compiles the runtime again in its own Cargo target directory, and the receipt names that directory and the digest of the program that ran.

```sh
npm ci --prefix scripts/preview
python3 -B scripts/replay-live-receipts.py native-counter-compare-localnet-receipt --cache PARAMETERS
```

`PARAMETERS` is a directory with the public proof parameters, the Dust files under `dust/11/` and, for shielded coins, the Zswap files under `zswap/11/`. The runtime compares each file with the digest in the pinned ledger and downloads nothing. The command starts its own isolated development node with a relay on loopback port 41944 (`--port` changes it), and removes both at the end. It uses the public development wallet only. It builds each bundle with fresh keys from current compiler output, runs the test, then reads every finalized contract transaction back from the node. A recipe's `asserted` fields quote the message of an assertion in the test, for facts that the test checks without printing them. A recipe with `compare` passes the run's log to a script that repeats the encoding with the Ledger WASM package, and records that script's summary. Install the package first with `npm ci --prefix scripts/zkir --ignore-scripts`. The driver writes a receipt only when the test passed, every expected field holds, and the node finalized every transaction that the test reported. A transaction that the ledger applied only in part stops the run, unless the recipe's `partial` field gives the exact number of such transactions. In a recipe, `{srs.LABEL}` is the digest of the parameter file for the circuit size of that bundle.

Each receipt records the source, circuit, plan, verifier key and manifest digests of every bundle, and the block, transaction and contract state digest of every transaction. It also records a digest of the runtime sources for information. No check compares that digest, so it does not show a match with a later runtime. The command needs a clean checkout. `--draft` allows local changes to try a recipe, and such a receipt must not be committed. The build takes longer than the runs. `--prepare` does the build alone, without a node. The same command with `--prepared` then starts the node and runs those programs, and stops if the revision, the compiler sources, the runtime sources or a program changed in between.

The program digest identifies the file that ran. Clean builds of one revision in one checkout have given the same file each time. The digest does not show that another checkout or computer builds the same file, and it does not keep the file: the next run cleans the target directory. A program can also contain files that are not Rust sources. The library tests compile in the verifier key replacement receipt, so a new version of that receipt changes every later program. After the build, the driver reads which files the compiler used. It stops before the first run if such a receipt has an uncommitted change, and it records such a receipt last. Every program is then built from the named revision alone.

### Repeat a local check

`scripts/record-local-receipts.py` repeats the C, Swift and version checks behind the local receipts. The [local recipes](native-local-recipes.json) give the scope, the files and the entrypoints that each receipt names. The Swift checks need macOS on ARM64.

```sh
python3 -B scripts/record-local-receipts.py
```

The command needs a clean checkout. It empties `build/native-220/local` and builds every program there. It writes the receipts only when all chosen checks passed. Each receipt names the Noctium compiler, the Compact compiler and every test program that its check started, by the digest of the file.

The table counts 105 rows as accepted and 115 as open. A program looks for accepted rows whose results may not cover their criteria, and a person reads the rows that it names; a row that it does not name has not been checked. Reading also found a gap that the program did not name: no named check of `C-STATE-NESTED` nests a collection in one other than a Map, which the grammar refuses. 59 rows were read for one more question: does a check show the refusal with its exact reason? Where a check accepts any error, the row says that the reason is not tested. The other accepted rows were not read for this question. The accepted rows date from a replay for Ledger 9, and the next rebind replays every row and sets each status again. That replay did not compare committed circuits with current output. 9 rows read circuits that had changed, and 3 depend on those rows (`C-LANG-CAST`, `C-LANG-MAPFOLD` and `C-STDLIB-MERKLETREEPATHROOT`). Their checks have not been replayed on the refreshed files. Most open rows need a new receipt. Many older receipts record a bundle manifest digest but no circuit or plan digest, so they cannot be compared at all. A new receipt should record both for every bundle.

`scripts/run-native-checks.py` runs the named Rust checks whose inputs come from the Noctium compiler and Compact 0.38.0 alone. The manual [native proof workflow](../../.github/workflows/native-proofs.yml) runs them in four shards. The first shard also runs the `committed` comparison. The same job then runs the 65 other test programs that read committed circuits or plans, through the `plain` and `emitted` groups of [runtime-suites.json](runtime-suites.json). A test program that executes no test is reported as `NOT RUN`, and the run fails. A group without `features` builds for the default target, `FEATURES` in `scripts/rust_test_inventory.py`. [native-row-checks.txt](native-row-checks.txt) names each selected check, and gives the reason for each check left out, such as the proof parameters it needs. The runner fails when the rows give another list, or when a selected test did not run and pass. Pull requests compare the list without running the tests. After a reviewed change, `--update` rewrites it. A local run counts a pass that it reused from an earlier run apart from new ones.

The recorded steps add up to about 80 minutes, measured one at a time on a busy machine, and most of that is Lean emission. The build of about 210 Rust test programs comes on top. A replay with nothing changed takes about 12 seconds. The Swift comparison in `C-ARTIFACT-HOST` needs macOS.

## Reviewed results

The initial inventory at `ddbe9722` had 194 evidence gaps and 26 implementation gaps. The integrated results cover the same 220 IDs. The `requiredWork` field preserves the original question. The one command that reproduces the row on Ledger 10 stands under `commands` in native-220-recipes.json. Look up the result by ID in the JSON file named by `result.record`.

Each observation names the checks behind both outcomes. A suite groups repeated input hashes and records the investigation base separately from the integration revision. The integration revision identifies the code under review. Earlier runs count only after comparing relevant inputs and replaying affected checks. A fixture marked `recheckedEmission` records a fresh compiler output comparison. An empty emission list selects the default roles. The checker binds both row-specific files and shared compiler and runtime inputs.

The [collections](native-collections.json), [language](native-language.json), [typed sums](native-sums.json), [values and cryptography](native-values.json) and [other native observations](native-observations.json) records separate the assertions by ID. The same native test often answers several questions. The check count measures distinct named checks, including scripts. The acceptance count measures IDs.

Run the host proof controls offline with the authenticated NativeCaller bundle, its manifest digest and K9 parameters recorded under `suites.host`. Set `NOCTIUM_TEST_BUNDLE`, `NOCTIUM_TEST_MANIFEST_SHA256`, `NOCTIUM_TEST_PROOF_PARAMETERS` and `NOCTIUM_TEST_PROOF_PARAMETERS_SHA256` accordingly. Point `NOCTIUM_TEST_PRIVATE_CONFIG` to a file containing the recorded synthetic caller JSON. The ZKIR observation gives the additional verifier and digest controls. The Swift report and network observations come from retained runs. Local replay used no funded transactions.

Three older receipts carry superseded source hashes. Their `historicalInputsSha256` entries identify comparison material only. For RecordConstructor and typed record-key calls, the selected current artifacts reproduce the recorded operation. For raw receive, the helper reproduces the selected relation, commitment and index. The revised merge circuit adds a UInt64 output check. Only the matching raw probe and recorded claim values support the historical comparison. Current merge checks exercise the revised circuit separately.

## Production operation

Use the actual [source](../../examples/BoundedScalars.lean), [policy](../../proofs/BoundedScalarsVerification.lean) and target. Preserve the independent policy, the evaluator and the native relation. The source proof and the production compiler proof have distinct subjects.

1. [#2626](https://github.com/awjreynolds/noctium/issues/2626) follows #2625, #1465 and #462. Import the canonical policy. Keep the files in draft #423 separate. Identify the selected apply entry and its typed IR. Bind public expected in 0 through 510 and private left and right in 0 through 255, in declaration order. Read total, require zero and write expected. Source success requires expected equal to the sum and initial total zero. Check the internal result and absence of committed returns.
2. Compile with the selected profile and --emit ledger. Check the exact bytes, schema, profile, operation, ordered operands, read tape, activity, guards, effects and state frame. Include the complete Impact plan, beyond its schedule. At the baseline the production rangeAndAssertions mode emits 35 instructions. The unoptimized fixture has 37. Connect the range and assertion rewrites to the decoded relation, or prove the selected optimized instance directly. #691 covers comparison reuse between optimized modes. A native_decide oracle alone fails the kernel gate.
3. For every admitted successful source run construct a satisfying assignment and prove matching public transcript and successor. For every satisfying native assignment derive the source success, ordered observations and same successor. Never assume the sum, zero read, successful source evaluation or final write as soundness premises. Separate canonical encodings, field, parser, VM, hash and build trust assumptions from checked facts. Keep external checker, prover, host and ledger assumptions explicit. Exclude other entrypoints and modes, general privacy and release certification.
4. Replay each exact proposition in a fresh kernel against independently pinned roots. Allow only propext, Classical.choice and Quot.sound transitively. Reject missing, swapped, weakened and forged roles, reordered asymmetric input bindings, changed assertions and public inputs, a nonzero read, altered write, substituted bytes and wrong profile. Retain 255 + 255 = 510 and rejection for 509. A commutative sum alone cannot detect swapped roles.
5. [#2627](https://github.com/awjreynolds/noctium/issues/2627) follows the integrated proofs. Decode the manifest independently. Produce deterministic machine and human reports twice. Compare bytes. Reject missing and duplicate entries, observer changes, stale profiles and forged native identity. Distinguish policy, privacy, preservation, artifact identity, native checks, host and finality. Record missing evidence explicitly. #101 owns later key and finalized-operation qualification.

## Baseline observations

At 00aaaa19 fresh production ledger emission and both ignored bounded_scalars_replay tests passed. The native checker accepted 510, rejected 509 without a write and rejected a second positive call on nonzero state. The policy, guard, opcode and comparison fixtures passed. The policy audit replayed both source roles and reported compiledContractVerified false. The always-active generic roles replayed at 00aaaa19 and guarded roles at d7aa2cde, merged as bcc6385c. Both used retained model and proof exports with fresh kernels. Neither supplies the operation proofs.

| Input | SHA-256 |
| --- | --- |
| Source | e921d4a30ff26727a80086eac4010b5cd58d7f98b73067d31c3e6dd78178b33e |
| Profile | 02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093 |
| Standard ledger ZKIR | 42295d09dfeaf9420f607ea848875522a867dd6f34ce5e7c97c35b393b3c1364 |
| Impact | e1d29e220ab016de0df7366381ae4c634a4fdad193e34a1387ff8d3d328d1f2c |
| Source policy model | 6dd2a58d3395eb55fc74644ac1b449a85e8d9f46c1804b0d7de01f7f89f0eee0 |

The initial review queried all 220 IDs, verified 18 pinned reference blobs and inspected production code and retained evidence. Treat row evidence as retained unless a fresh check is recorded. The record-constructor, typed-reference-record-key and funded-raw-shielded-receive localnet receipts name earlier source hashes. Keep these historical records and verify matching artifacts or refresh before acceptance.

## Replay on the integrated compiler

At `ba962f24`, Lean accepts canonical OpaqueBytes through 1,048,576 bytes.
Run `lake env lean tests/OpaqueBytesLimit.lean` after building
`Noctium.Verification.SourceEffects`. The evaluator and proof model accept
1,025 bytes and the maximum, reject an extra byte, and reject a nonempty
payload ending in zero. Fixed-width byte operations keep their own limit.

The local native probe round-tripped 1,025 bytes and rejected trailing zeros
without a write. The Cell and string map checks passed on fresh artifacts.
All 54 output hashes matched across eight affected fixtures. Other native
results retain their earlier runs. The shared evaluator change required new
model exports and input hashes across the five records. The frozen criteria,
observations and execution scope are unchanged.

Both [report runs](../development/bounded-scalars-policy.md) produced JSON SHA-256 `d34e5be777c6283b08dbbe0e63b53a2b8b4b5b298020bf525a7d1121602cdf32` and Markdown SHA-256 `8ef0b4152c3f52381a521e26bfd838b0d446b4f3c02f538c1ba26c7fcf9787c5`. The source and operation model hashes are `fdc5ad193b068e7598bbf1974f9985f72ec6225e096c51afdef6590cd9af1656` and `29dbd29d163481896ff02ef1c948a91a5242426f8f5d560570e84c8695fcf48d`. The ZKIR and Impact hashes match the baseline. The reports keep proof generation, host and ledger execution for this operation and compiler-wide verification outside the proven claims.

## Finite architecture changes

| Existing harm | Change and responsibility | Check |
| --- | --- | --- |
| The scalar replay script omits --emit ledger. The guide duplicates the recipe with different bytes. | Own the one production emission in tests/scalars/replay-bounded-scalars.sh and link docs/development/bounded-scalars-policy.md to the script. Retain source and native observers. | Both hashes above, 510 and 509, repeated state and both ignored Rust cases. |
| Noctium/Frontend/Core.lean and Noctium/Authoring.lean duplicate scalar joins and omit a bound check. | Route both through scalarLeastUpperBound? in Noctium/Types/Composite.lean. Keep frontend diagnostics and aggregate dispatch. | Test maxima 6 and 9, Native promotion, Bool mismatch and excessive joins through both surfaces and guarded native selection. |
| Two requireContractCaller branches in Noctium/Semantics.lean bypass typed caller resolution. | Use contractCallerAddress for both. Preserve native and proof observers. | A matching typed contract passes. User, missing and wrong caller fail an active check. Inactive guard skips the check. |
| Counter and List guard paths in runtime/src/constructor.rs duplicate or forward the same Bool check. | Use constructor_guard_enabled at grouped and ordered call sites. Preserve action errors and short circuiting. | Run guarded_constructor_list_counter with both branches, inactive invalid values and malformed guards. |
| docs/compatibility/GOAL.md described the already solved guard premise as open. | Link the current theorem and fixture and identify the optimized operation gap. | BoundedScalarsArtifactGuards passes with the real guard list and both rejection controls. |

## Frozen delivery order

Prioritize the optimized operation and report. In parallel group work by shared changes and follow row dependencies. Resolve scalar typing, lengths, loops and signature limits before dependent composite cases. Resolve constructor, witness and disclosure rules before sealed state and commitment release. Preserve private-origin checks until a reviewed randomness premise applies. Resolve typed caller and contract composition, collection coin keys and shielded returns before dependent calls and host settlement. Check unaffected scalar, collection, Merkle, library, artifact, event and SDK observations against current inputs in parallel. Reuse existing issues and checks. Sequence overlapping files and hold integration until independent review and required CI pass.

Finish only after 220 accepted rows, both operation roles and report, all listed simplifications, independent reconciliation and affected reruns on canonical main.
