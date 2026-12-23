# Native acceptance for the fixed 220 capabilities

[Assurance roadmap](https://github.com/awjreynolds/noctium/issues/94) · [Acceptance table](native-220.json) · [Wider release goals](GOAL.md)

## Scope and evidence

Version 1 takes every feature outside noctium-extension from the unchanged [inventory](compact-feature-matrix.json) at 00aaaa196402f7e2ac4be2c964837005f6f2d758. Exclude C-NATIVE-POSEIDON. The 220 ASCII-sorted IDs, each followed by LF, hash to c59e8f26b4d5cb114bcff595503863e9a3d0b55019448139ca402e3e81758562. The reference is Compact 0.36.1, language 0.28.0, source 7fa3a117c5e7efe9d2c51da04263e5f0b3509144. The native target is Midnight Ledger 9.1.0.1 and ZKIR 3.2.1. Historical comparisons stay unchanged.

Each row names a responsible work area, production path, domain, observable outcomes, check and outstanding work. Dependencies refer to required behaviors. The issue assignee owns changes within the area. Read the original sources named by the matching inventory ID alongside each domain. Current implementation limits describe gaps wherever the reference admits more. A check exercises the named path. Additional observations in the success, boundary and requiredWork fields remain mandatory. A standalone codec, partial implementation or narrower example never establishes the whole behavior.

Use Lean 4.35.0 and Rust 1.100.0. Build Noctium.Cli, Noctium.Compiler and Noctium.Frontend with Lake before interpreted emissions. Build noctium for executable commands. Use a fresh worktree with shared caches per CONTRIBUTING.md. Run commands from its root with ROOT pointing to the main checkout for retained inputs. Inspect commands before execution, verify retained input identities, use fresh output directories and remove owned outputs after inspection. Treat missing parameters and zero executed tests as missing evidence. Never use production wallets or spend funds. Historical Compact observations supply reference values only.

Run from the repository root.

```sh
python3 scripts/check-native-220.py
python3 tests/test_native_220.py
python3 scripts/check-native-220.py --final
```

The first command checks scope, paths, dependencies and result bindings. The last rejects any outstanding row. Neither runs commands from the table. Review the actual execution record independently. Require source and native checks for observable execution, decoded bytes for artifact claims, host calls for SDK behavior and finalized receipts plus observed state for settlement. A checker pass alone supplies no settlement evidence. Retain the exact revision, profile, inputs, successful and adverse observations, test count, and the reviewer decision. Recheck affected inputs after integration. Any unresolved interpretation or unavailable evidence keeps the row open.

Keep requiredWork frozen, including each initial gap. For accepted rows attach a result with an explicit resolution and set status to accepted. Bind the subjectSha256 from the checker to the frozen criteria and check, files to SHA-256 digests for the profile, production paths, evidence, relevant transitive inputs and record, and revision to the tested commit. Identify positive and negative assertions and review. The record is a shared JSON file with revision, profileSha256 and observations keyed by ID. Each observation carries subjectSha256, positive, negative and passed. The checker inspects source-bound JSON in the evidence list and result files automatically. Review prior evidence against current inputs, including changes outside the listed paths. The checker verifies bindings. Independent review establishes whether the evidence proves the stated outcomes.

## Reviewed results

The initial inventory at `ddbe9722` had 194 evidence gaps and 26 implementation gaps. The integrated results cover the same 220 IDs. The `check` and `requiredWork` fields preserve the original question. Look up the ID in the JSON file named by `result.record`. Use the observation's `replay` command where supplied. Seventeen recipes needed corrections, including emission roles, public parameters and output directories.

Each observation names the checks behind both outcomes. A suite groups repeated input hashes and records the investigation base separately from the integration revision. The integration revision identifies the code under review. Earlier runs count only after comparing relevant inputs and replaying affected checks. A fixture marked `recheckedEmission` records a fresh compiler output comparison. An empty emission list selects the default roles. The checker binds both row-specific files and shared compiler and runtime inputs.

The [collections](native-collections.json), [language](native-language.json), [typed sums](native-sums.json), [values and cryptography](native-values.json) and [other native observations](native-observations.json) records separate the assertions by ID. The same native test often answers several questions. The check count measures distinct named checks, including scripts. The acceptance count measures IDs.

Run the host proof controls offline with the authenticated NativeCaller bundle, its manifest digest and K9 parameters recorded under `suites.host`. Set `NOCTIUM_TEST_BUNDLE`, `NOCTIUM_TEST_MANIFEST_SHA256`, `NOCTIUM_TEST_PROOF_PARAMETERS` and `NOCTIUM_TEST_PROOF_PARAMETERS_SHA256` accordingly. Point `NOCTIUM_TEST_PRIVATE_CONFIG` to a file containing the recorded synthetic caller JSON. The ZKIR observation gives the additional verifier and digest controls. The Swift report and network observations come from retained runs. Local replay used no funded transactions.

Three older receipts carry superseded source hashes. Their `historicalInputsSha256` entries identify comparison material only. For RecordConstructor and typed record-key calls, the selected current artifacts reproduce the recorded operation. For raw receive, the helper reproduces the selected relation, commitment and index. The revised merge circuit adds a UInt64 output check. Only the matching raw probe and recorded claim values support the historical comparison. Current merge checks exercise the revised circuit separately.

## Production operation

Use the actual [source](../../examples/BoundedScalars.lean), [policy](../../proofs/BoundedScalarsVerification.lean) and [target](../../profiles/midnight-ledger-9-zkir-3.2.1-target.json). Preserve the independent policy, the evaluator and the native relation. The source proof and the production compiler proof have distinct subjects.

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
