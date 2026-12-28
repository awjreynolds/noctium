# Big Bang 11 mutation checks

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

The circuit sizes on this page are from Ledger 9 with ZKIR 3.2.1,
[an earlier target](../guide/README.md#the-target-profile).

## Clean checkout regressions

Each test introduced one fault at a time. The correct configuration passed
before and after each mutation.

| Fault | Detection |
| --- | --- |
| Add `--noEmit` when building the transaction host | Both browser failure tests failed. The offline suite dropped from 74 passes to 72. |
| Omit the native addon build | Node proof replay failed with `unavailable_capability`. |
| Omit the scratch addon selector | The worker looked for an absent shared build and returned `unavailable_capability`. |
| Use the wrong Lean library directory | The simulated Linux loader probe failed its `libLake_shared.so` file check. |
| Discard the inherited loader path | The probe rejected the missing search path. |

The restored suite passed all 74 tests. The native replay and both loader
probes passed. The [handoff](big-bang-11-handoff.md#merged-qualification-update)
links to the hosted Linux and compiler results.

## Node witness handling

The first set used isolated copies of the Node adapter and replay worker. Test names refer to `sdk/node/tests/node-staged-witness-refusal.test.mjs` unless the row specifies another suite.

| Bug introduced | Test that caught it |
| --- | --- |
| Offer a duplicate pending ID to the callback | Staged refusal detects repeated ID |
| Report the refusal against a different request | Reports the sanitized failure against the staged lookup request and stops before client startup |
| Accept crossed private request metadata | Staged refusal detects crossed private ID |
| Accept extra fields in the native failure | Staged refusal detects public failure details |
| Accept a refusal acknowledgement under a different ABI | Staged refusal detects crossed acknowledgement |
| Forward the original SDK error stack | Reports the sanitized failure against the staged lookup request and stops before client startup |
| Forward extra properties on a provider failure | Replaces a callback failure with unexpected fields and discards its details |
| Retain typed wire reply bytes | Reports the sanitized failure against the staged lookup request and stops before client startup |
| Skip checking for a staged write | Staged refusal detects missing stage |
| Skip cancellation and returning state after refusal | Reports the sanitized failure against the staged lookup request and stops before client startup |
| Send codec validation failure to Rust as provider refusal | Propagates generated dispatch `invalid_value` without reporting a provider refusal |
| Collapse generated routing failure into provider refusal | Propagates generated dispatch `invalid_reply` without reporting a provider refusal |
| Invoke traps on a fabricated SDK error | Sanitizes generic or malformed rejections with validation-like codes |
| Read an accessor from a fabricated validation error | Sanitizes generic or malformed rejections with validation-like codes |
| Accept extra fields on a pending request, accepted reply or completed reply | Contract request tests for public metadata and success status |
| Accept a repeated public ID, a crossed private ID or extra fields on failure | Node staged refusal tests for repeated ID, crossed private ID and public failure details |

The first set passed 11 cases after restoration. The expanded driver, request and terminal acknowledgement suites passed 26 focused cases. The full Node suite passed 27.

## Generated dispatch and evidence

| Bugs tried individually | Detection |
| --- | --- |
| Allow the wrong attempt, changed seed, duplicate request, request ID at 2^64, numeric ID or reused call attempt | `shared-client-schedules.mjs` rejected each faulty refusal |
| Permit a diagnostic in the stack, a changed error name or an extra error property | The same schedule checked the public error shape |
| Accept edited source or installed SDK bytes, trust rehashed outputs or accept a stale application graph | `test_replay_graph.py` and the live publication cases in `check-scalar-profile-mutations.py` |
| Allow an extra K7 field or ignore a changed manifest | `CellReplyReport` rejected both mutations on the four earlier records |
| Allow a truthy refusal flag, follow the current application for an earlier record or select the earlier comparison build | Retention fixture tests for the refusal claim, archive pin and build identity |

The first shared schedule missed stack disclosure and request overflow. An existing failure also masked the error-name test. Separate inputs now exercise the stack, name and a distinct out-of-range ID. All nine application mutations failed after this change. The restored scalar profile suite passed 16 tests.

## Browser and WASM

| Bugs tried individually | Detection |
| --- | --- |
| Permit a duplicate deployment or consume the only deployment after an invalid start | `retained-target.mjs` checked a rejected start, a successful retry and a second deployment |
| Skip one cache reply, ignore a missing stage, omit refusal delivery, allow proof preparation or lose the checkpoint on retry | Browser witness refusal probes checked the complete callback sequence, terminal failure and handback |
| Reuse a request ID, permit an extra pending field or accept an advance ABI on typed success | Browser adapter tests checked status shape and callback order before the next private read |
| Decode malformed UTF-8 permissively, expose private parser errors or omit buffer erasure | Browser tests checked the fixed error and zeroed private bytes |
| Expose malformed progress, refusal acknowledgement or terminal reobservation diagnostics | Browser tests checked malformed progress and failure replies |
| Expose the source result, admit a wrong ABI or admit extra fields during completion projection | Rust `contract_completion_keeps_the_scalar_witness_result_inside_wasm` |
| Allow a result field on a retained contract completion | Browser test for exposed witness results before proof preparation |

The first browser completion double used a null value because the contract returns no application result. A live Chrome run exposed the mismatch. The source witness actually returns the ledger value. The revised Rust test uses the scalar frame and the browser rejects either a null or scalar result in the public completion. After restoration, the Rust projection test, 12 browser witness cases and three real WASM smoke checks passed.

## Compiler and runtime

| Bugs tried individually | Detection |
| --- | --- |
| Keep a failed invocation's staged state or accept a crossed attempt | Rust `scalar_provider_failure_discards_staged_writes_and_refuses_handoff` and the retry checks |
| Drop private origins, bypass the compiler agreement or omit the quoted ledger effects | Lean failed at `restore_circuit`, `admission` and `run_eq`, respectively |
| Weaken the checked source, substitute True for admission or truncate the proof export | The compiler agreement checker rejected the source, report and proof digests |
| Ignore the edition's artifact, skip the source pin or link the trace to unrelated operations | `check-sdk-operation-coverage.py` rejected crossed artifacts, changed sources and unscoped links |

The restored compiler driver checked five circuit changes, one successful frame and five refused frames. A fresh kernel accepted the four conditional theorem roots. Coverage still reports 24 development proofs and 43 strict findings.

## Worker diagnostics

`HostDiagnostics` caught disabled stdout classification, omission of preflight, refusal of a restarted worker, additional fields, numeric success, a non-boolean restart, arbitrary stage text, duplicate keys, a non-string error, parser exceptions, a browser record on Node and classification on a successful exit. Python 3.15 handled the deeply nested input without raising a recursion exception. A separate test now forces the exception and caught removal of the recursion handler. All 13 evidence tests passed after restoration.

## Typed transaction host

Test names in this table refer to `sdk/typescript/test/transaction-host.mjs`.

| Bugs tried individually | Test that caught them |
| --- | --- |
| Skip worker negotiation | Bootstrap rejects version, binding and address mismatches without opening an attempt |
| Dispatch after close, bypass the busy lease or accept crossed durable transaction and plan identities | Typed browser worker host drives existing browser attempt and receipt reader. The Node worker test runs the same sequence through the native adapter. |
| Publish late recovery reads, inspect a reply after revocation or report cancellation after revocation | Busy recovery revokes reads and prevents a late recovery from publishing read access |
| Filter structural signals through `instanceof`, retain mutable options or sample a structural signal after acquiring the lease | Fresh calls and recovery keep the original signal across the first await. Host samples only declared options and reads a structural signal once per operation. |
| Skip unit result validation or invoke an attempt ID getter | Result and attempt ID are checked and captured before native submission |
| Accept extra receipt fields, remove the uint64 bound, return the worker's mutable receipt or omit post-commit uncertainty and the attempt ID | Fresh receipts require the canonical fields and survive mutation of the native reply |
| Ignore cleanup failure | Failed native detach exposes only uncertainty and blocks another attempt |
| Ignore inherited options | Inherited options cancel before opening a deployment, call or recovery |
| Omit progress forwarding | Typed browser worker host drives existing browser attempt and receipt reader. Busy recovery revokes reads and prevents a late recovery from publishing read access. |
| Spread arbitrary option properties, evaluating an unrelated getter | Host samples only declared options and reads a structural signal once per operation |

The first revocation check missed a reply inspection after the lease changed. A `Proxy.has` probe now checks for that inspection directly. The inherited signal and unrelated getter probes exposed production defects, which the host fixed by sampling declared properties. A progress mutation initially hung the test. The revised probes race recovery progress against operation completion and assert that submission called `Prepared`. All 10 host tests passed after restoration.

## Host packaging and replay

The browser and Node adapter cases exercise the host through deployment, provider refusal, submission, recovery and receipt reads. The replay also checks crossed durable identities and dispatch after close.

The shared client build checks rejected edited application source at the reviewed byte pin. After refreshing the source pin, the exact metafile input guard rejected an unexpected `transaction.js` branch. The graph tests `test_graph_binds_sources_and_installed_modules` and `test_rehashing_tampered_outputs_does_not_make_them_reviewed` check the bytes used in the replay. Archive checks cover the public map in `test_closed_public_map`, the build output in `test_replay_package_must_match_reviewed_typescript_output` and copies served or installed for replay in `test_each_install_and_served_copy_must_match` and `test_served_browser_adapter_requires_a_separate_replay_pin`.

## Constructor ABI and scalar edition

| Bugs tried individually | Test that caught them |
| --- | --- |
| Encode a JSON number instead of a string | Lean `encode_roundtrip` |
| Wrap seed 65536 to zero | Lean `decode_iff` and `initialize_iff` |
| Forbid extra fields in the JavaScript projection | Lean `decode_iff` |
| Reverse the initialized slots | Lean `initialize_iff` |
| Initialize the spent slot to true | Constructor frame driver in `tests/ConstructorPreflight.lean` |
| Preserve a spent property during encoding or decoding, or accept an inherited seed | The generated `dist/caller.js` assertions run by `tests/typescript-bindings.sh` |
| Add JSON-equivalent whitespace to the seed 19 frame | The byte comparison with `cmp` in `tests/typescript-bindings.sh` |
| Drop the last frame, replace a seed, use a number instead of decimal text or append a frame | `test_missing_last_seed`, `test_replaced_seed`, `test_decimal_number_instead_of_string` and `test_extra_record_after_last_seed` in `tests/check-sdk-initializer-abi.py` |
| Cross the constructor plan in the registry | The constructor ABI checker rejected the crossed plan |
| Ignore extra constraints, ignore reversed inputs or always refuse compiler agreement | Lean `rejects_extra_constraint`, `rejects_reversed_inputs` and `checked_iff` in `proofs/SDKScalarCompilerAgreement.lean` |
| Omit `checked_iff` from the JSON report | The report pin in `scripts/proofs/check-sdk-scalar-compiler-agreement.py` |
| Replace the transaction host digest with a constant | The stale-source check in `check_local_pins` in `tests/check-sdk-scalar-edition.py` |
| Alias the cell-reply edition | The edition check rejected replay output unequal to the reviewed record |

The restored frame checker passed five tests, including `test_complete_canonical_corpus`. A fresh Lean kernel accepted seven compiler agreement roots. Fresh Rust runs passed `generated_constructor_initial_bytes_cover_uint16` and `generated_inspection_reads_native_cells`.

## Cancellation before native submission

Independent review reproduced three failures on the first host build. A non-unit client lost the receipt after submission, a class callback lost access to its private fields, and aborting during an asynchronous open still allowed native submission. All three regression tests failed before the fixes. All 13 host tests passed after restoration.

| Bugs introduced separately | Detection |
| --- | --- |
| Drop the unit-only marker or check recovery instead of transaction capability | The non-unit generated client test in `transaction-host.mjs` required rejection before deployment |
| Drop the progress callback receiver | The class subscriber test observed submission and recovery progress through a private field |
| Remove the abort check after opening a fresh attempt or a recovery | The abort-during-open test checked disposal and zero native work for deployment, call and recovery |
| Wait for a stalled Node callback, advance a pre-aborted witness, send an aborted reply, skip state handback or start proof after abort | Node staged-witness tests checked the native trace, restored state and late callback isolation |
| Omit the signal during the Node signing probe or block native cancellation | The signing probe tests required native cancellation before broadcast |
| Remove the post-encoding abort check, misclassify a serializer throw with or without abort, or drop the signal on a failure reply | Node tests exercised cancellation during serialization of both reply types |
| Wait for a stalled browser callback, omit state restoration, resume after serialization abort or release a proof in flight | Browser witness tests checked both pending paths, the native resume count and proof lifetime |
| Drop the signing probe signal, mask cancellation, open a client after proof cancellation or leak a client after funding abort | Browser tests held journal reads, funding replies and proof completion, then checked dispatch and cleanup |

Native proof preparation consumes the checkpoint. A callback cancelled before preparation returns the state for retry. Once proving starts, the browser waits for the native result before freeing the handle. The tests make no claim of interrupting an in-flight native proof.

## Portable package comparisons

The original checker accepted four changed members when both archive and installed copies agreed. The new cases replace the browser transaction adapter, each host's proof declaration and the generated binding declaration. All four failed the new expectations before the fix. The checker now compares the nine host modules and declarations with their sources and eight TypeScript outputs with a fresh compilation. Removing the browser branch, skipping proof declarations or skipping the generated binding declaration each failed `test_replay_package_must_match_reviewed_typescript_output`. All ten archive tests passed after restoration.

## Pending lookup and retry

The first attempt stops at lookup after two cache replies. The next attempt delivers an explicit provider failure. A third attempt succeeds. Both workers check separate attempt IDs and reuse the state returned by their own runtime.

| Bugs tried separately | Detection |
| --- | --- |
| Omit abort, allow progress, cross the callback's attempt, expose an attempt ID or reuse the cancellation ID | Shared application schedules rejected each change. A watchdog released the stalled callback in the missing-abort case. |
| Ignore callback order or resume lookup | Node cancellation tests required three callbacks and exactly two successful native replies. |
| Skip either journal hash, transaction identity, recovery file or private-state check | Node staged-witness tests injected the corresponding unexpected write. |
| Ignore missing state, skip qualification or drop the returned token | Node checked checkpoint handback before the refusal attempt. |
| Allow early cancellation, substitute a checkpoint, permit durable CAS or skip the restart check | Browser staged-witness tests checked the exact trace, returned state, durable effects and replay record. |
| Accept missing, numeric or dropped-path cancellation evidence, skip projection, omit the summary claim, accept a truthy claim or change historical scope | The host projection, publication and historical receipt tests rejected all seven changes. |
| Permit an old inventory, reuse live worker pins, change either client digest, omit the native report digest, allow missing or truthy cancellation, skip the full build digest or K7 join, or compare the prior build | The retained journal and native audit suites detected ten mutations and passed all 46 tests after restoration. |

The first Node early-abort test also changed the number of native replies. The reply-count check masked a missing callback-order check. The revised test aborts after two cache replies and before lookup. Removing the callback-order check then failed the test.

The pending lookup Lean proofs rejected a fabricated third refusal event and a cancellation label replaced with the replay exhaustion message. A cursor change from two to three passed the unmatched replay theorem. The concrete snapshot audit rejected the changed cursor. Removing the control, report or driver pin separately failed the supporting evidence tests. The restored driver passed five theorem checks and four cases each of interruption, premature completion, refusal and success.

## Deployment and archive bytes

The K7 Rust check rejected a crossed parsed seed and a changed operation-map TTL. After restoration the three tagged deployment actions matched the originals byte for byte. Seven Python tests passed and detected skipped registry, artifact, frame or ordered address checks and incorrect release credit. The standalone controls also rejected a missing last seed, a changed seed, forced K7 execution without parameters and inherited output paths.

The first independent SDK rebuild matched the contents of all 26 members but differed in tar permissions. The new mode test failed on the original archive. It also caught removing the archive check and accepting a changed manifest mode. After restoration all 11 archive tests passed. The package built identically under masks 022 and 077.

## Restart and state handoff

| Change tried separately | Test or check |
| --- | --- |
| Accept a deployment as a Call, skip the expected transaction ID, or trust a journal event over the signed action | Rust `checked_reload_requires_a_signed_call_and_the_expected_transaction` failed for each change. |
| Ignore changes to the immutable attempt body on repeated reload or only on the first trusted reload | Rust `reload_rejects_crossed_policy_context_and_immutable_attempt` caught both bypasses. The added first-load case permits the same body at a later revision and rejects a changed height. |
| Swap the native descriptor and context, return a handle after rejection, substitute a fixed target or transaction ID, or accept the matching deployment in the fixture | The Node test `Node binding keeps native handles and pending replies bound` caught all five changes. |
| Skip the second state check, accept a lookup as the first private read, lose the cancellation token or allow an unexpected attempt or CAS row | The isolated JavaScript test `baseline, guard mutations, and restored replay continuation` checked each rejection and its bypass. The restored browser suite passed 34 cases. |
| Accept an absent or non-boolean host claim, omit either scenario aggregate, skip the publication claim, validate history against live workers or admit the new claim into the previous schema | The 14 live evidence checks and 18 profile controls detected these seven changes. |
| Accept missing or truthy reuse, couple history to live workers, omit the build or native receipt pin, skip the K7 comparison or compare the prior build | The retained journal and native audit tests detected seven changes. All 49 tests passed before mutation and after restoration. |

A cached test executable skipped the initial signed-event edit. The rerun
compiled a distinct test executable and caught the change. The restored
Rust suite passed 44 client tests. The journal script supplied fresh Lean
traces for the other two persistence checks and both passed.

The live Node replay separately crossed the deployment policy, transaction
and address. Both hosts rejected the wrong Call transaction and a real
deployment offered as a Call. The correct recovery then succeeded.

## Source reconstruction and two calls

| Bugs introduced one at a time | Detection |
| --- | --- |
| Change the source program, export, cell width, entry name, circuit, write destination or result. Add a second write or a return. | The syntax check in `SDKScalarSourceReconstruction.lean` rejected all nine variations. |
| Write the expected value directly, make the seed public or change the lookup origin | `exact_declaration` failed. |
| Select the wrong entry or conflate refusal with a missing entry | `execution` failed. |
| Change the proof source, remove a theorem root or truncate the export | The fresh kernel checker refused the changed inputs. All five roots passed after restoration. |
| Start the second exchange from the initial store, write 14 again, start the competitor early or count the conflict as applied | `two_commits_then_conflict` failed. |
| Turn the aliased attempt into a fresh one, give the stale-read probe the valid staged value or move the exhaustion boundary down one | The continuation driver rejected each changed probe. The restored driver passed on the emitted control, plan and relation. |

## Second submission after recovery

The worker controls below used isolated fixtures. The restored ledger
checks exercised the real Node addon and browser WASM. The four-network
run before the durable browser checkpoint change has separate local logs.

| Change tried separately | Detection |
| --- | --- |
| Repeat a request ID, cross the callback attempt, reorder requests, change the seed, cross the opened attempt or mask the original error during close | Shared generated-client schedules checked request ownership, order, lookup arguments and error precedence. |
| Reuse the cancelled probe ID, use the old revision or overwrite the original checkpoint | The Node normal submission fixture checked the new attempt, base and checkpoint directory. |
| Ignore journal changes during cancellation, altered earlier records, a repeated commit or the wrong public total | Node continuation controls checked journal equality, retained entries, revision r3 and the finalized cell. |
| Reacquire a consumed token or submit against r0 | The Chrome fixture required the cancellation token and base r1. |
| Accept staged 2, previous durable 99, new private 19, a second commit, an altered original digest, public 14 or the earlier transaction ID | Browser continuation fixtures checked stage, predecessor, successor, commit counters, original entries, public total and new identity. |
| Skip or stop awaiting the checkpoint write or readback, omit the identity or context comparison, or skip or stop awaiting the worker's checkpoint helper | The browser submission and readback tests held each operation open, injected crossed data and checked the worker call site. |
| Use 14 for the second statement, ignore the parent state or drop the height ordering | Rust `second_claim_requires_total_eighteen`, `second_claim_extends_exact_first_state` and `strict_public_continuation_and_order` failed respectively. Seven restored tests passed. |
| Cross the address, overlap the first finalized head, reuse a transaction ID or bypass the total-18 state pin | Python continuation tests required all three distinct ordered receipts and the exact successor. |
| Skip the first receipt, accept changed state bytes, skip the parent hash or parent state, allow an unfinalized second receipt or omit the captured start | The chain recheck, canonical parent and finalized-bound tests failed. |
| Ignore the auditor's returned values or accept a repeated extrinsic position | The exact auditor response and inclusion index tests failed. All 23 Python finality tests passed after restoration. |
| Drop the host claim, omit one scenario's claim, bypass the public receipt join, allow duplicate transaction IDs or extrinsic hashes, or allow the genesis hash | The host projection and publication tests caught each mutation. All 14 projection and 19 profile tests passed after restoration. |

Independent review exposed three surviving changes to the Lean journal
theorem. The original driver checked its name and axioms. Removing the
second execution, replacing the theorem with `True`, and omitting native
acceptance all passed. The revised driver independently states both
executions and the journal conclusions, then compares the full proposition
in the kernel. Each weakened theorem now fails. The restored driver passed.

The retained corpus tests caught eight changes. They rejected a numeric
claim, missing continuation validation, historical checks tied to live
worker pins, an omitted report digest, skipped cross-run identity checks,
a missing second receipt in the inventory, a first-state digest used for
the successor and selection of the prior build. All 58 tests passed before
and after mutation. The combined native test used an explicitly matched
auditor fixture and checked rejection of a mismatched auditor.

## ScalarWitness program body

The source decoder rejected eleven individual changes. They swapped the
claim arguments, staged zero, wrote the first reply, changed the lookup
route or key, called a different provider, passed the public argument,
removed the cache assertion, returned the seed, changed the export target
or exposed the private input. Independent controls changed the helper's
return argument, only the second fetch argument, the callback site, the
stage key, the exported seed name, a declaration ID and a byte bound.
All seven failed.

`exact_program` rejected reversed arguments and a constant stage in the
reconstruction. The decoder controls caught a fixed lookup route and a
fixed return. The checker rejected a missing refusal root. Replacing each
of the success and refusal propositions with `True` produced valid Lean
proofs. The report digest and the independent proof export check each
rejected both substitutions. The fresh kernel verified all four restored
roots and their transitive axioms.

## Call-only host and checkpoint reload

| Change tried separately | Test result |
| --- | --- |
| Dispatch deployment or inspect the deployment method on a call-only worker | The no-I/O deployment test rejected each change. |
| Allow a malformed expected ID, accept a different opened attempt or permit reuse after success | The bootstrap and pre-submission tests rejected the invalid identities and the extra call. |
| Reopen after uncertainty or lose the pinned recovery ID | The uncertainty test caught both faults. |
| Retire only after success, with successful cleanup on a rejection or conflict | The first implementation allowed another submission. New rejection and conflict tests reproduced both failures. The host now retires at the start of submission. Removing retirement failed both tests and the success test. All 19 focused tests passed after restoration. |
| Accept deployment, a crossed opened ID or receipt ID, allow reuse after success, or hide a rejection behind cleanup failure | The installed consumer rejected all five mutations. A separate test against the built modules also caught retirement only on success, a crossed ID, deployment dispatch and lost rejection. |
| Supply the first identity or recovery context, submit instead of recovering, or skip the second reopen | The Node checkpoint fixture caught all four changes. |
| Skip the full receipt comparison, total check or earlier journal comparison | Node rejected the changed inclusion, wrong total and rewritten first journal entry. |
| Use the first context, change the loaded ID, submit, change committed bytes, or return total 14 | The browser recovery fixtures checked the fresh worker, journal load, observation-only provider, terminal persist and public cell. |
| Alter an earlier CAS entry, alter stored bytes under the old digest, skip the original checkpoint check, skip inclusion comparison or omit worker launch | The original-record, byte-integrity, checkpoint and parent-worker tests failed. All nine restored recovery fixtures passed. |

## Interruption during second acceptance

In the [Lean recovery model](../../proofs/SDKScalarSecondRecovery.lean),
`interrupted_second` rejected requesting a private exchange after an abort
and keeping the Submitted entry instead of Accepted. `refused` caught a
missing current-record check. `barriers` caught an omitted runtime
acknowledgement. The driver refused a theorem reduced to True, valid
evidence in a missing-evidence case, a current entry in a stale case and a
terminal reload changed to AwaitingCas. All three restored theorem checks
and four schedules passed.

## Host input projection

`bigint_refused_iff` caught an inclusive upper bound of 256. `seed_iff`
caught acceptance of 07. `reply_iff` caught an omitted cache key.
`project_iff` rejected sourcing the seed from the public object and
removing the cache callback check. The checker rejected a missing native
theorem. The restored kernel checked eight roots. Three valid and 17
invalid cases passed, along with a well-typed disagreement between lookup
results. The installed binding accepted 256 calls with 1,280 responses
and rejected 19 malformed inputs or dispatches.

## Call-only report retention

Edition checks caught both directions of an edition swap. The worker
test caught reading current pins for historical evidence. Native audit
tests rejected use of the live edition and omission of the report pin.
The build comparator caught selection of the prior package. Inventory
checks caught omitted successor identities and an incomplete expected
count. All 62 checks passed before and after the eight mutations.

## ScalarWitness coverage links

The coverage tests caught substitution of the body report for the
source report, a skipped body source digest and acceptance of crossed
host artifacts. The restored reviewer matched all six operations in JSON
and Markdown. Both policy outputs still report 24 registered development
proofs and 43 strict findings.

## Interrupted second Call on Node and Chrome

| Change tried separately | Test result |
| --- | --- |
| Drop the progress callback or signal, commit before Accepted progress, or mask uncertainty with a close error | Shared generated-client schedules caught all four changes. |
| Omit the Node abort options, ignore an early exchange, ignore undurable acceptance or skip checking the first record | The Node interruption fixture caught each writer fault. |
| Ignore another write on replay or skip the replay | The recovery fixture required a second client and the original journal entries. |
| Skip explicit client close, permit a missing exchange, permit a redundant exchange with the same result, or count a different operation | The detach and native request-count tests caught all four changes. The earlier journal comparison alone did not rule out an idempotent exchange. The final live run checked request counts. |
| Use the wrong browser schedule, omit SDK options, allow an early exchange or skip durable acknowledgement | The browser writer fixture caught each fault. |
| Accept a preexisting exchange, skip the Accepted persist or omit the committed reload | The fresh worker fixtures rejected each change. |
| Cross the exchange identity, change the terminal exchange revision or use the wrong observed inclusion | The browser exchange, commit and parent-worker tests failed. |
| Omit the live interruption check, accept an integer as a Boolean or reverse the expected schedule | The evidence test rejected the wrong flag on both hosts. |
| Cross the retained workers, use current worker pins, skip the build digest or report digest, retain the private observation, select the previous build, omit successor identities, undercount the inventory or remove the schedule check | All nine isolated retention changes failed. The restored run passed 66 retention and 15 evidence tests. |

The restored SDK passed 143 tests. The prepared build passed 66 Node
tests, six additional adapter tests and 19 transaction-host tests. The
browser and redaction group passed 68 tests. The integrated run checked
both acknowledgement modes, the installed package and all 12 receipts.

## Scalar registration and translation, 20 December

The standalone audit checks the proposition under the supplied model pin.
The combined checker also requires the source and compiler runs. Each
change below ran separately. The correct sources passed again after restoration.

| Deliberate change | Detection |
| --- | --- |
| Drop right-hand checks from a let binding or compare a predicate with itself | Lean rejected `normalize_sound` in each case. |
| Assign the fifth reply to `$helper9` or write the request's expected value instead of the result | `checked_execution` and the store proof failed respectively. |
| Ignore the lookup argument or compiled call order | The family driver rejected a changed argument and reversed calls. Dropping the refusal root also broke the pinned report. |
| Add an extra ledger map or replace a refused invocation with compilation failure | Review found the original comparison looked only at cells and bypassed `invoke`. The revised comparison rejected both mutations, then reproduced the retained report. |
| Skip the bound host check, cross lookup slots, keep the prior ledger or omit the pending stage | Lean rejected `gate`, `preservation` or `refused_iff`. Selecting `inspect` in place of `claim` failed the executable gate. |
| Change circuit name, reverse inputs or calls, use the public argument for the second fetch, or stage the first reply | The driver rejected all five. The last two passed the circuit and call checks alone. The added bound host plan check caught both. Five separate bad replies also failed. |
| Admit a changed proposition, definition, forbidden axiom, non-Prop anchor, theorem supplied only by the model or wrong trusted digest | The synthetic audit controls caught all six changes. The restored audit passed 14 cases. |
| Ignore crossed control, skip a decoder or the compiled gate, ignore a failed tool, accept a crossed model, proof or report, or omit either input check | Nine isolated checker mutations failed the combined controls. The restored suite also rejected each of the six changed fixture files. |

The final driver checked all 24 successful programs, 120 refused requests
and 120 mismatched compiler results. Fresh kernels checked five translation
theorems and the conditional registration theorem.

The optional registration coverage test caught five independent changes.
Removing the subject check admitted a crossed operation. Skipping the
artifact comparison admitted a changed manifest. Dropping the driver
digest admitted changed Lean code. Enabling the trace by default changed
the baseline, and renaming the section broke its Markdown link. Restoring
the checker preserved both formats, all 24 development proofs and the
same 43 strict diagnostics.

## Recorded callback projection, 20 December

| Change tried in isolation | Check which failed |
| --- | --- |
| Drop the pending write, freeze a batch during the wait, or record five events on a rejected first cache read | Lean rejected the local write, frozen batch and record equalities in `cache_before_handoff`. |
| Reconstruct a constant cache key instead of copying the recorded key | The normal tape equality still held. The driver's missing-key control detected the substituted key. |
| Increment the lookup seed or truncate the tape at four events | `tape_frame` failed for each change. |
| Substitute the seed for the expected final lookup reply in the successful frame | The forward implication of `registered` failed. |

After restoration, 12 recorder invocations passed. The six complete tapes
each rejected nine malformed variants. All six also distinguished a changed
last reply. The checker rejected each of six altered artifact files and
accepted the restored copies. Fresh kernel replay checked six statements
and their transitive axioms. Independent review confirmed the scope of
the field projection and the distinction between decoding and success.

## Independent callback replies, 20 December

| Change tried separately | Detection |
| --- | --- |
| Reuse the first lookup or the first cache read in the model | `failed_iff` failed in both cases. |
| Let both mismatch classes overlap or mark a failed handoff as applied | `disjoint` and `registered` failed respectively. |
| Omit the wrong second reply, shorten the third pending prefix, or require two wrong lookups for failure | The driver rejected the case count, pending trace and completion result respectively. |
| Feed the first lookup to both Rust calls or the second to both | The single wrong reply cases unexpectedly completed and failed their status checks. |
| Send one as the supposedly wrong cache reply | The Rust pending retry check caught the accepted value. |
| Run the first lookup case twice in the installed consumer | This initially passed despite skipping the second position. Added an independent expected sequence for every returned byte. The same mutation then failed at `lookup-2`. |
| Report proving during refusal or repeat the first lookup label | The consumer rejected the progress and the Node result assertion rejected the label list. |
| Admit missing, reordered or trailing refusal labels, or an extra Chrome verdict field | The installed archive verdict suite caught all four changes. |

After restoration, all 11 archive tests and five selected Rust tests passed.
Both installed clients rejected six sequences each and verified a valid
claim. The broken WASM and unavailable native dependency cases passed.
Fresh kernel replay checked three statements after the 32-case driver.

## Node process restart, 20 December

The journal test caught accepting the writer's own process ID, ignoring
the journal digest and accepting a pre-existing private receipt on the
interrupted path. The parent test caught a missing commit check, a crossed
inclusion and launching the first recovery mode twice. The child stream
test caught resolving on exit before the pipes closed and accepting a
nonzero child status despite a valid-looking result. Each change ran alone.

After restoration, all 53 staged witness tests and all 69 Node tests
passed. The live run checked both a committed reload and a second call
interrupted before private commit. The replay used two successive recovery
processes, with the first closed before the next opened the journal.

## Process report checks, 20 December

The crossed-record test exposed a gap. Two ledger runs shared all eight
offline K7 inputs. The comparison accepted the earlier Node worker. The
checker now also matches the reviewed ledger build to the selected run.

Six isolated changes failed as expected.

| Change | Detecting check |
| --- | --- |
| Skip ledger build selection | CellReplyReport crossed ledger and offline records |
| Compare a rebuild against the previous run | RetainedBuild comparison |
| Read live worker pins for historical evidence | ProcessReport independent worker pins |
| Substitute the previous build digest | ProcessReport retained receipt validation |
| Omit the process run from native report validation | ProcessReport exact pin and public fields |
| Omit four follow-up calls from inventory | K7 host checker, missing K7 runs |

After restoration the offline workflow passed 73 JavaScript tests and
all Python checks. The separate profile suite passed 19 tests, the journal
suite passed 46 and the inventory suite passed eight. The host comparison
verified 98 distinct deployments and 212 distinct receipts.

## Inspection ABI, 20 December

Each mutation ran alone. The generated binding tests initially missed a
codec which rejected extra properties on nonempty records. The new tests
exercise extra properties on every record during encoding and decoding.
The same mutation then failed with `invalid_value`.

| Deliberate change | Detecting check |
| --- | --- |
| Read spent instead of permission | Lean public_iff |
| Encode the result under the wrong key | Lean encode_roundtrip |
| Invert the spent guard | Lean agreement and refused |
| Accept a nonobject private input | Lean private_iff |
| Admit 65536 in state | TypeScript state encoder rejection |
| Exclude 65535 from results | TypeScript exhaustive result encoding |
| Coerce nonboolean permission | TypeScript permission rejection |
| Admit a leading zero | TypeScript decimal decoder rejection |
| Reject extra properties on nonempty records | Added TypeScript projection assertions |
| Reverse the order of spent flags in the oracle | Python canonical order test |
| Ignore trailing frames | Python extra frame test |
| Reverse permission order in the Lean printer | Frame comparison at line 1 |
| Omit the maximum UInt16 in the Lean printer | Frame comparison at line 262141 |
| Skip compiler artifact comparison | Coverage test for altered inspection artifacts |
| Skip operation identity checks | Coverage test for crossed inspection subjects |

After restoration the seven frame tests passed. The generated SDK and Lean
streams matched byte for byte across 262,144 rows. The kernel replay checked
ten declarations. The constructor replay verified five declarations, five
frame tests, both Rust deployment builders and seven report checks. Coverage
and registration tests preserved 24 scoped proofs and 43 strict findings.

## Generated inspection inputs in Rust, 20 December

Review identified a gap in the initial rejection check. A different
invalid call might cause the same error. Before each circuit check the
test now compares the prepared public transcript with the three SDK
values and requires empty private inputs and private transcript.

| Isolated change | Detection |
| --- | --- |
| Supply the denied public record for a successful call | Public transcript permission mismatch |
| Reuse the initial ledger for an already spent call | Public transcript spent mismatch |
| Swap permission on a spent call | Public transcript permission mismatch before rejection |
| Exchange the two ledger cells | State slot zero mismatch |
| Stop a worker at amount five | Completed amount count |
| Return an error in a worker for amount seven | Worker join propagated the error |
| Send the next constructor with the current state | Initial amount cell mismatch |
| Select a nonexistent Cargo test | Shell rejected the zero-test result |

The reader rejected four independently changed frames at amount zero.
The changes flipped permission, flipped spent, changed the result and
added a private field. The truncated stream stopped at the first missing
frame for amount 1,024. The live policy checker refused a stale coverage
report, then accepted the rebuilt report and rejected 22 altered inputs.

The restored parallel run passed all 262,144 native checks and reproduced
the retained constructor deployment bytes. The serial test took 450.30 s.
The two four-worker tests took 302.00 s and 297.22 s on the same Mac.
Runs overlapped, so these timings describe local development conditions.

## Qualified TypeScript providers, 20 December

The original compiler rejected the generated private read name at the
first dot. The provider validator now checks each name component and
retains the complete dispatch key.

| Isolated change | Detecting test |
| --- | --- |
| Restore single-identifier validation for providers | TypeScriptProviderNames distinct providers |
| Remove the duplicate provider check | TypeScriptProviderNames duplicate qualified key |
| Skip an empty name component | TypeScriptProviderNames invalid provider |
| Admit a prototype component | TypeScriptProviderNames Wallet.__proto__ |
| Accept qualified argument fields | TypeScriptProviderNames record field refusal |
| Drop the operation guard | Counter caller incorrect operation |
| Drop the capability guard | Counter caller incorrect capability |
| Accept an unqualified nextValue alias | Counter caller alias refusal |
| Widen the previous argument to include 256 | Counter caller argument bounds |
| Widen the private read reply to include 256 | Counter caller read reply bounds |
| Widen the next reply to include 256 | Counter caller next reply bounds |

The restored Lean checks, private authoring suite, 143 SDK tests, strict
NodeNext and Bundler builds, generated caller and stale caller checks passed.
The scalar edition suite rejected a changed generator source and an
unreviewed promotion. The counter Impact, witness, control and ZKIR files
matched a compile with identical emission flags and no binding. The
historical package and receipt checks passed across 98 deployments and
212 receipts.

## Private counter finality, 20 December

Each change ran alone. The first live mutation supplied two as the expected
private write for the first increment. The independent public statement
comparison rejected the mismatch before the wallet exchange. For each
correct call, the installed verifier rejected all 31 individual field
changes. Both valid statements verified.

| Change | Detecting check |
| --- | --- |
| Change the K7 parameter digest | Bundle parameter check |
| Change the verifier digest | Bundle verifier check |
| Omit witness control | Bundle assembly required role |
| Accept a boolean broadcast count | Recovery field type test |
| Accept integer one for journal reload | Recovery field type test |
| Ignore the recovered transaction digest | Crossed recovery test |
| Ignore the private revision | Changed effects test |
| Drop pairwise receipt checks | Repeated transaction and reused block tests |
| Accept any state digest | Changed public state test |
| Permit extra receipt fields | Sensitive field test |
| Ignore the extrinsic position | Node response test for index and hash |
| Skip the state digest comparison | Node response test for changed state |
| Ignore the finalized tip | Node response test for a future receipt |
| Allow an inclusion at the starting height | Separate starting height test |

The last change initially survived because the test also supplied a
mismatched block hash. The revised test uses the correct hash at the wrong
height and checks the wrong hash separately. All eleven validator changes
then failed as expected. The restored offline suite passed eleven tests.

The restored live run finalized the deployment and two calls at heights
4, 7 and 10. All three successful runs had different deployment addresses
and nine distinct transactions, intents and extrinsics. Only the restored
run supplies the retained report. The journal regression suite passed 46
tests. The earlier scalar, guarded and block-time targets compiled together
with the counter. This check did not replay those three other ledgers.

## Installed counter recovery, 20 December

The [shared client tests](../../sdk/typescript/test/counter-host.mjs) passed
nine cases before and after the following single changes. Each changed
implementation failed the corresponding rejection test. Two early tests
also failed inside the fixture. Isolating the wallet read and callback
argument exposed which check rejected each change.

| Change | Test or observation |
| --- | --- |
| Ignore the saved value | Wrong wallet revision |
| Ignore the previous value sent to nextValue | Changed nextValue argument |
| Skip the callback attempt check | Wrong attempt |
| Accept repeated request IDs | Reused correlation IDs |
| Accept a missing second callback | Skipped nextValue |
| Accept an acknowledged call | Delivered acknowledgement |
| Skip the recovered count comparison | Stale public count |
| Skip the changed state check | Stale state digest |
| Change the plan digest or wallet prefix | Emitted plan and control comparison |
| Change the callback argument schema or force revision zero | Provider schema and revision checks |
| Skip the Chrome restart check | Browser verdict test |
| Ignore the contract address or reuse a receipt | Receipt identity test |
| Accept extra fields or a wrong state length | Report shape test |
| Accept a single recovery or broadcast | Counter totals test |
| Supply one for the absent wallet cell | Live Node first submission failed |
| Deliver the acknowledgement | Live Chrome first submission failed |

Independent review found gaps in Node receipt comparison and Chrome
wallet typing. Focused checks rejected changed inclusion heights, hashes,
state digests, retry extrinsic indices and hashes, a changed hash at the
same finalized height and a Boolean wallet type. The restored live pair
used the reviewed drivers. The record of this Ledger 9 run is deleted. The run
needs new evidence on Ledger 10.

Removing the separate deployment check or allowing reused transaction
and extrinsic IDs across hosts failed the retained pair test. The restored
suite passed 20 Python tests and nine TypeScript tests. Both fresh ledgers
finalized at heights 5, 8 and 11 with six distinct transactions.

## Funded constructor checks, 20 December

The builder rejected an existing output directory and missing K7 file.
Removing each guard in isolation reached directory creation or the compiler
instead of returning the usage error. Both restored guard checks passed.
The existing deployment suite rejected registry drift, stale Impact bytes,
a changed seed frame and altered, crossed or missing tagged actions.

The Rust action preflight rejected a shifted initial amount, a set spent
flag, the constructor name in place of inspect and reversed address bytes
in the corpus hash. Independent review found the wrapper originally only
compiled the test. Preflight now runs the action check and requires the
exact named test to pass.

| Validator change | Rejecting offline check |
| --- | --- |
| Treat numeric zero as false or ignore the deployment evidence pin | Policy |
| Ignore seed identity, truncate the case list or accept extra case fields | Exact inventory |
| Accept a different address, size, size type or state digest | Receipt binding |
| Allow inclusion at the previous finalized height | Receipt binding and starting head |
| Accept reused transaction, extrinsic or block identifiers | Reused identity |
| Accept extra report fields | Policy |
| Accept a zero-test or incorrectly selected Rust run | Exact Rust selection |

Relaxing a redundant length check initially left the strict paired
iteration in place. The short list still failed. Removing the redundant
check left one count check. Changing the strict iteration to truncate
then failed the missing and extra case tests. All changes were isolated
and the restored checks passed.

The first ledger finalized the three deployments at heights 4, 7 and 10.
The fresh build and restored replay finalized at 5, 8 and 11. Both runs
matched the same pinned addresses and state digests. The six transaction
IDs and six extrinsic hashes were distinct. Only the restored run supplies
the retained report. All eight constructor tests and twenty related
counter tests passed.

## Funded inspection, 20 December

The first and restored ledgers each finalized three deployment and call
pairs at heights 4, 7, 10, 13, 16 and 19. All twelve transactions had
distinct IDs and extrinsic hashes. Both runs matched the independently
derived state digests. The [retained report](sdk-inspection-finality.json)
comes from the restored run.

Changing the expected return commitment from the seed to the seed with
its low bit flipped stopped the first inspection at the sealed statement
check before broadcast. The deployment had already finalized. Restoring
the verifier allowed all three calls. Each installed key rejected all
40 single-field changes to its proof statement, including the binding.

Review identified a gap in the local rejection checks. A generic preimage
error would also cover a malformed amount. The restored test checks all
three reads against the requested permission, seed and finalized spent
flag. Each refusal also needs a passing control after changing only the
guard reads on a copy.

| Validator change | Offline test |
| --- | --- |
| Allow a deployment-only operation label or floating-point size | Required inspection mode |
| Accept extra entry fields or truncate the seed list | Exact inventory |
| Skip the address, byte length or digest check | State and identity binding |
| Share a block between successive actions | Call finality before next deployment |
| Reuse transaction or extrinsic identities | Distinct cross-seed transactions |
| Check a spent state against the original unspent digest | Valid ordered actions |

All ten validator changes failed individually. The restored inspection,
initializer and counter suites passed 36 tests.

## Constructor argument proofs, 20 December

Changing the generated parameter name broke the lookup equality in
`normalized`. Discarding earlier cells on every write lost initialAmount
and broke the equality with the existing evaluator. After restoring the
source, all seven exported theorems and their transitive axioms passed
fresh kernel replay.

Skipping digest checks failed the changed-input tests. Skipping replay
failed the omitted-theorem test. Removing the three supporting source
pins initially passed because the test derived its file inventory from
the checker. An independent six-file expectation now rejects that change.

The restored initializer, inspection and counter suites passed 40 tests.
The coverage check rejected missing and crossed reports and 24 stale
bindings. It counted 24 development proofs and 43 strict findings across
the six operations. Supporting trace declarations receive no release role.

## Generated inspection client

The Node host suite ran each changed driver separately against the compiled
binding. The positive case and all 18 rejection cases passed after restoration.

| Bug introduced | Test that caught the bug |
| --- | --- |
| Drop the receipt address comparison | Deployment from another contract |
| Allow equal inclusion heights | Call at the deployment height |
| Allow an unchanged state digest | Call with the deployment state digest |
| Skip the immediate post-call read | Unspent call state |
| Skip the decoded amount comparison | Wrong call result |
| Ignore a refusal attempt ID | Permission refusal from another attempt |
| Accept either refusal reason | Spent refusal during the permission check |
| Accept extra refusal keys | Permission refusal carrying a receipt |
| Hash the deployment twice | Successful exchange with a fixed expected transcript |
| Allow trailing output, oversized requests or an unpinned driver, separately | Isolated Rust channel harness, exit, frame size and wrong-source cases |
| Skip staging hash checks or select the native test | Staging and test selection checks in an isolated replay harness |
| Ignore report digest values, missing pins or additional files | Generated report inventory and changed-pin tests |
| Drop the SDK binding dependency | Independent six-path inventory |
| Allow either report mode to accept the other mode's metadata | Swapped-mode tests |

Review found a native receipt set with the six hashes added passed the
first validator. The client now emits a digest after completing each
sequence. The per-seed completion test rejects native rows carrying only
the hashes and a transcript copied from another seed.

Disabling the per-seed digest comparison failed the crossed-transcript
test. After restoration, 45 Python tests, 19 Node cases, the Rust native
cell reader and the funded replay passed. Two fresh networks produced
12 distinct transactions. Only the second report includes the transcript
digests.

## Constructor deployment corpus

The first exhaustive Rust pass compared both builders for all 65,536
seeds. Review identified a shared field conversion in the Rust reference.
A separate Python encoder now compares every deployment byte, including
the charged-state copy of the seed. The two operation-map payloads stay
pinned to the reviewed fixture.

| Bug introduced separately | Check which rejected the change |
| --- | --- |
| Narrow the Rust reference amount to eight bits | Deployment address comparison at seed 256 |
| Encode the seed in big-endian order | Python byte comparison at seed 256 |
| Extend the compact integer header to 32 | Python byte comparison at seed 32 |
| Reverse each binary address before hashing | Independent address digest comparison |
| Omit the inspect artifact comparison | Crossed ZKIR digest in the coverage join |
| Omit the constructor schema comparison | Crossed schema digest in the coverage join |

The 11 corpus cases cover baseline replay, swapped and missing rows,
out-of-bounds length, truncated data, extra bytes, crossed samples,
duplicate addresses, a changed nonce, a 256/257 payload swap and a
changed retained digest. All passed after restoration. The second Rust
run reproduced the first corpus byte for byte. The mint case already
reported stale assembly source before this change. Only the constructor
test differed from the pinned revision. Updating the live pin restored
all 41 mint checks. Historical pins stayed unchanged.

Both coverage suites passed with 24 scoped proofs, six fixture identities
and 42 strict findings. The constructor deployment gate stays open.

## Constructor ABI conformance

| Bug introduced separately | Check which rejected the change |
| --- | --- |
| Invert the spent bit or narrow the UInt16 readback bound | Lean readback_slots, with an extra type error for the bound |
| Drop unexpected arguments at the native boundary | Lean extra_refused |
| Initialize seed 256 as zero | Rust initialAmount Cell comparison at 256 |
| Substitute the current digest for a crossed digest | Rust rejection assertion at seed 0 with seed 19 |
| Lower the generated integer bound or shift the decoded seed | Node codec round trip at the upper boundary or seed 20 |
| Force the encoded spent flag to true | Node initial state encoding |
| Accept padded decimal or inherited seedValue | Node decimal and own-field controls |
| Bypass deployment validation | Node invalid-input dispatch check |
| Reuse an earlier read | Generated client read at seed 1 |
| Swap states 19 and 20, append a constructor row or omit the last state LF | Ordered row comparison and exact stream inventory |

The isolated Node mutations used generated inputs and synthetic state
rows. The restored run used both native Cell values for all 65,536
initial states. The fresh kernel checked six roots. The first scoped
coverage replay reported 25 development proofs and 41 strict findings.

The stream tests caught removal of the EOF check and omission of the
native Cell comparison. An independent inventory rejected an omitted
constructor implementation pin. All six constructor Python checks passed
after restoration. The offline operation and registration suites passed
against the existing scalar profile.

## Inspection ABI and successor readback

Each trial changed one behavior. The restored proof and native replay
passed twice across 65,536 seeds. The kernel checked five roots.

- Lean's successor_readback caught a retained read log and a zero result.
  native_readback rejected the wrong first transcript entry.
- Rust caught the pre-call snapshot and swapped spent frame at seed 0.
  The return comparison caught a constant zero at seed 1.
- Generated inputs with synthetic Node rows caught shifted results,
  stale state, malformed calls reaching dispatch, false success on refusal,
  an undeclared witness, reordered or extra frames, crossed result and
  state records, and a missing final newline.
- Real native rows exposed stale results and successors at seed 1 and
  early exhaustion of either stream. Stopping each iterator at the expected
  count initially hid extra rows. check-sdk-inspect-readback-eof.py now
  appends a valid row to each stream separately and checks the exact Node
  error. Each cap failed its own test. Both restored checks passed.
- Python rejected skipped EOF validation, length-only result comparisons,
  a missing Rust pin, reversed client order and a retained count of 65,535.

All 13 constructor and inspection unit tests passed after restoration.
Operation and registration checks reported 26 scoped proofs, 16 missing
roles and 24 open gates. The 24 stale replay bindings still failed.

## Constructor source reconstruction

The restored parser accepted the original fixture and a comment and
whitespace variation. All 21 negative controls failed as expected.

- exact_declaration caught missing disclosure and a false spent write.
  unreviewed caught unconditional acceptance. initialization caught
  routing both writes to spent.
- An appended definition caught a missing EOF check. A flipped assertion
  caught skipped token comparison. A private input, malformed command and
  swapped opens exposed missing shape, parser error and scoped-open checks
  through their expected diagnostic checks.
- Ten isolated checker cases used captured exports and a kernel stub.
  Changed-file tests caught removal of each of four pins. The success
  control caught a wrong proof digest and skipped kernel invocation.
  A fixture change during replay caught missing post-audit validation.
  The harness initially confused two equal basenames. All cases ran again
  with full paths before and after the seven individual mutations.
- check_trace_rejections caught skipping the inspection subject.
  check_reports caught omission of the parser driver from the support pins.

The restored integrated driver passed all controls. A real fresh kernel
checked all six roots and their transitive axioms. Both offline coverage
suites passed with 40 strict findings. No additional role received credit.

## Scalar witness ABI

Each trial introduced one change. The private seed mutation exposed a
gap. Overwriting the prepared seed with zero passed the circuit and cell
checks at expected 0 and seed 1. The new transcript comparison rejected
the same mutation on row two. The restored code consumed both rows and
stopped at the deliberate end of the two-row fixture.

- Lean callback_frame caught a seed in the public slot. claim_iff caught a
  seed result and a bypassed success check. successor_readback caught a
  constant-zero cell. Comparing emitted records caught swapped public and
  private fields and a seed in the second lookup reply on row two.
- The native refusal test caught removal of the first lookup assertion
  and removal of the staged cache assertion. Writing the seed instead of
  the result failed native checking at expected 0 and seed 1.
- The generated client controls caught a non-unit result, a skipped state
  decoder and a widened total bound. Each lookup control independently
  caught bypassed reply validation. The skipped decoder trial used
  synthetic rows. The other changes also failed with real native rows.
  Truncated and extra native rows failed the client count checks.
- Python exact_end_of_file caught ignored trailing bytes and crossed_fields
  caught length-only validation. reviewed_support_pins detected a missing
  Rust test pin and skipped compiled client checks. Independent review
  also added the shared cell snapshot helper to the pinned inputs.
- check_trace_rejections rejected a join ignoring the operation's artifact
  hashes. check_reports caught omission of the scoped ABI role.

The restored operation and registration suites passed with 27 scoped
proofs and 39 strict findings. All 20 scalar, constructor and inspection
Python tests passed. The original six profile reports still list 24 roles.

Removing the snapshot helper pin also failed reviewed_support_pins.
The restored focused replay passed a second fresh kernel audit, both
native tests and 65,536 generated client decodes with 11 malformed
cases. The result stream matched the first run byte for byte.

## Version 2 root Cell reads

The generated pair plans failed the original getter with invalid argument
at expected 14 and request (7, false). Both plans use shared bindings.
The corrected getter validates the complete version 2 environment.
A test-only lock keeps concurrent snapshot calls within the shared
native work limit.

- Disabling version 2 Cell reads failed reads_pair_claims_initial_and_written_uint8_bounds.
- Skipping environment validation admitted absent shared bindings.
  Permitting a schema downgrade admitted version 1 with shared bindings.
  rejects_malformed_pair_plan_bindings_and_schema_versions caught each
  fault separately.
- Allowing version 2 for map size failed rejects_schema_two_collection_size.

The restored 3.2.1 build passed four collection tests and four generated
pair tests. The 3.3.0 collection suite passed six tests after the fixture
adopted the linked profile's native relation. The version 1 constructor
and inspection readbacks reproduced both retained reports across all
65,536 seeds. The source pin now covers the new reader.

## Pair claims and caller ABI

The pair replays used 131,072 inputs per operation. The first native
run checked the successor directly. After the schema fix, a second run
also checked the full aligned cell and the snapshot getter. Each output
matched the corresponding first stream byte for byte. Both generated
clients decoded every row and rejected 52 malformed cases in total.
The fresh kernel checked one witness root and three argument roots twice.

- PairWitness claim_iff caught returning the private amount and bypassing
  reply validation. successor_readback caught a constant-zero cell.
  PairCallArguments claim_iff caught missing header, amount and flag
  checks individually and returning the request amount. tampered_header
  also detected removal of the header comparison.
- The Lean frame decoder rejected a crossed provider request. The
  frame-value comparison rejected a false reply flag. Independent
  enumeration caught omitted amount 255 at frame 511.
- Client checks caught the wrong nominal identifier, accepting 256 as a
  named result, a flipped committed flag and reversed Boolean row order.
  The order mismatch appeared in the first frame.
- The native positive control in generated_pair_claims_reject_each_wrong_reply
  caught a changed private amount, reversed call arguments and reading
  the initial cell as the successor. The same test rejects stale request
  IDs and independent wrong reply leaves.
- Python exact_end_of_file caught ignored trailing bytes.
  swapped_arguments_and_flags caught length-only comparisons.
  unexpected_route_or_tag caught an unknown route treated as a witness.

The caller sweep fixed opening 101 and route bytes 0 through 31. Both
native runs produced identical results for 131,072 rows. Four roots
passed two fresh kernel audits. The client rejected 24 malformed cases.

- decode_iff caught a flipped flag, skipped address validation and
  rejection of opening zero. Frame projection rejected a numeric flag.
  Decoded route equality caught reversed bytes. Independent enumeration
  caught a missing expected return 255 at row 256.
- The client controls caught admitting the field modulus, a numeric
  Boolean, amount 256, a 33-byte route, a non-unit response and an
  undeclared provider. The client mutations used synthetic transport rows.
- generated_pair_caller_readback_smoke caught forcing the private flag
  true, reversing the commitment arguments and supplying a different
  aligned snapshot to the getter.
- Python exact_end_of_file caught surplus data. route_kind_values_and_order
  caught length-only comparisons. The canonical stream rejected reversed
  route bytes on the first row.

The operation join rejected crossed artifact inventories for both pair
and caller evidence. Role checks caught omission of the caller role and
the second pair role. The revised scalar edition rejected a crossed
readback hash, omitted ABI record and substitution of the previous
edition. The old record remains unchanged. All 36 focused Python tests
passed after restoration. Both coverage suites reported 30 scoped proofs,
12 missing roles and 24 open gates. No release approval follows.

## Constructor, pair source and caller source proofs

Separate mutations against the three new proof modules were restored before
rerunning their Lean checks. `SDKConstructorElaborationAgreement`'s
`initializer_agreement` caught reversed writes and rejection of seed 65535.
`inspect_agreement` caught a spent value forced false and a changed spent
error. `SDKPairSource`'s `exact_circuit` caught a widened reply flag;
`exact_declaration` caught reversed arguments; execution and
`exact_declaration` caught writing or returning `request.amount` instead of
`expected`. `SDKCallerSource`'s `exact_declaration` caught using the return as
the request, reversing the route read, removing disclosure, changing the
target, and exposing the private flag. `crossed_arguments` caught removal of
the argument and return checks. The restored Lean checks passed. The pair syntax driver passed 32 controls
after review caught five accepted changes: provider operation, stage key,
removed `answer.okay` assertion, renamed pair type, and explicit empty
arguments. Strengthened helper token checks and empty-clause rejection caught
those faults. Separate mutations to the pair guards were caught for ignored
`pairType`, ignored `pairProgram`, an allowed empty clause, reversed argument
extraction, ignored write destination, ignored result cast width, and omitted
export linkage. The caller syntax driver passed 18 controls. It caught parser
mutations that normalized a changed route, accepted a `UInt16` expected value,
and normalized the `forward` selector to `claim`. Both restored drivers passed,
and the pair report stayed unchanged.

The source agreement suite caught six independent changes. Missing or changed
support files caught skipped support hashes. The preflight and postflight
tests caught either omitted input check. Invocation tests caught running the
theorem source as its driver and using the model digest for the proof export.
A crossed report caught trusting the generated report's own digest.

The scalar registration receipt suite caught skipping final validation,
bypassing the evidence join, ignoring the byte pin, writing a receipt before
its proof report, and using the body digest for the wrapper. A fresh compiler
run reproduced the retained report and receipt. Coverage rejected a proof
report in place of a fresh receipt and a changed retained receipt when the
respective checks were independently removed from in-memory copies of the
reviewer. The edition tests caught substituting a static digest for either
the selected proof report or the selected receipt.

The role tests caught accepting another scope, ignoring the operation,
accepting duplicate roots, substituting inspection for initialization and
overwriting an existing credit. All 18 source, registration and role tests
passed again after restoration. The two offline coverage suites passed with
33 development proofs, 33 strict findings and 24 rejected stale bindings.

## Pair registration and caller route

The first pair gate accepted a binding built with the wrong lowering options.
The emitted ZKIR comparison exposed extra range constraints. Using production
pruning, ledger read bindings and call inputs restored byte agreement.
The circuit round trip caught reversed constraints. The gate caught swapped
provider slots and binding the first wrapper twice. The preservation proof
caught staging the request amount. The two corollaries caught retaining the
old total and reversing argument slots.

The executable checks caught a crossed wrapper, ineffective stage and route
mutations and a valid reply supplied in refusal cases. Each altered control,
witness binding and ZKIR file failed separately for each operation.
The replay tests caught a crossed artifact map, delayed input validation,
ignored compiler diagnostics, skipped kernel audit, stale artifact snapshots
and a changed report after audit. Fresh replay reproduced both retained files.

The caller route theorem caught clearing the route cell, inspecting an
unrouted environment and hashing the caller name. The role tests caught a
swapped pair theorem, substituting the joint gate for a wrapper proof, a
missing receipt digest and replacing route preservation with inspection.
The offline coverage test also caught a scalar receipt in the pair slot
when the reviewer skipped checking the fresh pair receipt. All 27 focused
tests and both coverage suites passed on restored code.

## Retained deployment identity

The constructor and inspection checks caught disabled report digests,
network and state validation, artifact matching and verifier identity.
An independent change to a transaction ID passed structural validation
alone. The retained report digest rejects the changed transaction. The
fixture restoration check was repaired and rerun across all three seeds.

Scalar tests caught swapping the bundle manifest with compiler metadata,
crossing cold rebuild editions, replacing the verifier, ignoring host
metadata, skipping the initial block check and accepting changed state
bytes. Edition tests caught substituting the retained identity for measured
data, masking changed release credit, scope, verifier or genesis, and
selecting the earlier edition.

The role tests caught disabled checks for operation name, artifact map
and network genesis, accepting zero as false for release credit and changing
the recorded scope. All 13 focused deployment tests passed again on restored
code. The checks use retained local evidence. No new chain or verifier
generation was required for these comparisons.

## Pair deployment identity

The bundle tests caught bypasses of the registry pin and the selected
artifact check. A crossed real verifier failed its digest check. The Rust
tests caught reversed address bytes, a same-length verifier substitution,
an ignored genesis and reversed receipt order. The shared Cargo wrapper
placed a test variant in the generated output directory. A production
rebuild removed every mutation module. All three offline tests and the
real bundle preflight passed on the restored executable.

The Python tests caught ignored release credit, an unchecked installed key,
a route to the wrong claim, unchecked chronology, unchecked artifact bytes,
missing post-audit input validation and duplicate successful test selection.
The coverage checks caught ignoring the full artifact map and accepting a
different transaction ID without verifying the retained digest.

The restored live replay finalized all three deployments on a second
disposable ledger. Both ledgers used the same key identities and different
contract addresses. A third run added a direct aligned-cell comparison. The state test caught
an expected total changed from zero to one and a reversed route byte order
in separate builds. All three Rust checks passed after restoration. The
third report is retained. Comparing all three reports showed nine distinct
addresses and the same three installed verifier digests.

## Funded PairWitness call

Rust controls caught a crossed callback, premature staging, the wrong
committed type and a changed amount in the 20-field statement. The two
restored Rust tests and the real bundle preflight passed. The Python
tests caught an unchanged successor, an early private commit, omitted
canonical block or final input checks, a wrong endpoint, open journal
permissions and duplicate output markers. The retained-report test
caught skipping its digest and trusting the reported control digest
instead of the selected artifact. All seven Python tests passed again.
The live replay checked one broadcast, journal recovery and one private
commit. Its receipt omits private values and revisions.

## Funded caller and callee

Each control ran separately. The Rust witness preflight rejected the
request amount as the reply and rejected a missing Boolean input slot.
The composed preflight regression caught skipping this Rust check.
The first Python mutation harness loaded a separate registry and failed
before the intended check. Reusing the test registry isolated the failure
to the missing witness preflight.

`test_crossed_calls` caught a wrong caller, comparing the caller state
against itself, a call at deployment height, an unchanged callee and a
wrong result. `test_one_inclusion_two_addresses` caught returning the
caller snapshot for both addresses.

Coverage rejected assigning composition to PairWitness, borrowing the
deployment-only receipts, skipping the composition digest and dropping
the Markdown pin. The restored checks passed both offline coverage suites,
65 focused Python tests, the Rust bundle and witness preflights and the
scalar edition check. The live run finalized both calls at block 10.

## Terminated Chrome workers

The Chrome journal replay caught each isolated change. Omitting the
terminal write before termination left the wrong phase. Omitting the
recovery write lost the committed record. Repeating the private exchange
after a terminal load changed the recovery counters. The restored run
passed both interruptions. All 46 Python journal tests and the full
Lean, Rust and Chrome journal script passed.

## Pair assembly and independent inclusion

The offline witness preflight now checks each native offer before testing
the pair. Changing the request flag preserves the successful callee result
and state, but breaks the link to the caller. The other cases change the
opening, reverse the calls and change the route. Substituting the matching
value or order in each negative case made the corresponding rejection
assertion fail. The restored authenticated bundle preflight passed.

The Rust inclusion test caught ignoring the transaction ID and ignoring
the intent ID in separate runs. Its restored run passed. The Python
snapshot test caught giving the observer an empty report and skipping
the observer inside the helper. Removing the call to the helper from
the replay itself survived the first 15 tests. The new
`test_live_run_requires_cold_observer_before_publication` injects a failed
observation and requires the entire replay to fail. The same omission
now fails this test. The comparison test rejected altered report bytes and
reuse of the second ledger as the original. The restored Python suite
passed 68 checks.

## Node writer termination

The first live writer run recovered a committed attempt after process
termination. Two separate changes made the parent reject recovery.
One exited normally. The other stopped at Submitted, before durable
acceptance. A restored live run passed. Review then found a timing gap.
A five-second timeout let the writer unwind before the main thread
terminated the process if stdout stalled. The revised writer waits
on a private latch. The Node test caught a finite timeout, an incorrect
expected latch value and a missing wait. All 70 Node tests passed.

The interruption checks rejected a numeric termination flag, requiring
a crash for the ordinary dropped-acknowledgement scenario and ignoring
the private interruption flag. Publication checks rejected accepting an
unrequested termination claim and treating integer 1 as Boolean true.
A misplaced conditional briefly broke the historical checker. Removing
the extra branch restored all 19 profile tests. All 16 evidence tests
passed, and the prepared policy gate rejected 22 changed inputs.

The retained crash tests caught removal of the termination requirement,
acceptance of numeric truth, reliance on the live edition and a missing
native report pin. The journal tests caught a bypassed build digest and
selection of the earlier process report as the default. The host inventory
caught omitted follow-up receipts. After restoration, 95 tests passed.
The scalar checker verified 31 reports. The inventory counted 102
deployments and 224 receipts.

## Native comparison after Node termination

The pairing test caught bypassing the SDK digest check. The lower-level
auditor then rejected the mismatched report. Omitting the SDK receipts
let a reused deployment pass, which tripped the native rejection controls.
The inventory rejected omission of the two fresh native deployments and
the earlier expected count in separate runs. After restoration all five
crash tests and eight inventory tests passed. The fresh comparison refused
20 changed inputs. The complete inventory counted 104 deployments and
228 receipts.

## Composed callee recovery

The Rust constructor test rejected a missing parent link. The cold recovery
test caught acceptance of a changed secondary state and a wrong trusted
digest. The funded witness preflight failed with a stale attempt ID and
again with a staging grant for the wrong prefix.

The restart schedule test caught a skipped phase check and an unchecked
exchange count. The private state test caught a wrong value. On a disposable
ledger, dropping the request before the write left the wrong revision.
Returning success instead of losing the reply failed the acknowledgement
check. An extra terminal exchange failed the schedule check. Each live
fault ran on a separate copy of the private journal.

The Python composition tests caught reordered restart stages, reuse of
submitter evidence, missing snapshot checks before a stage and after the
last stage, private traceback disclosure, inherited journal settings,
boolean and integer substitution, and continuation after a failed restart.
The restored deployment and SDK suites passed 74 tests.

The Lean driver checked five theorems, delayed retry and 14 refusals on
each side of the write. Removing the identity, callee, route, header,
snapshot, batch or native check broke the corresponding refusal case.
Bypassing authorization broke the missing receipt case. A duplicate
write broke the lost reply case. The restored driver passed.

Skipping the first successful host acknowledgement survived the original
cold recovery test. The journal held a commit receipt, but the host still
awaited a reply. The strengthened test checks the host outcome and revision
immediately. The same mutation then failed. The funded replay also checks
the pending host after a lost reply and the committed host after both
successful reloads. After restoration the Rust library passed 189 tests
with 103 opt-in tests ignored. The six offline pair checks passed.

The operation coverage test caught moving the recovery record to the
caller, mixing in deployments from the earlier ledger, bypassing the
report digest and omitting the Markdown digest. Both restored coverage
suites passed with 36 scoped proofs and 24 strict findings. The scalar
edition check and the Lean, Rust and Chrome journal replay also passed.
The final funded replay settled at block 16. All three restart stages
passed with the host acknowledgement checks enabled.

## Abrupt callee interruption

The restart driver tests caught a skipped interruption, skipped commit
and substitution of the ordinary lost-reply summary. Binary selection
tests caught accepting a non-test build, wrong manifest, ambiguous
executable or non-executable file.

The child-process controls refused a foreign PID, a marker inside another
line and an unterminated marker. The timeout case caught an unbounded
wait. A child closing stdout caught skipped cleanup. Process stubs caught
signalling an exited child and accepting a normal exit.

Coverage checks caught unpinned bytes, a substituted summary, a reused
transaction ID, attribution to the caller and omission of the Markdown
digest. Both the ordinary and interrupted reports stay pinned separately.

The Rust private state test caught skipping the durable value check,
omitting the flush and treating a checkpoint timeout as success. The
restart schedule caught using the ordinary lost reply path for SIGKILL.
After restoration six focused Rust tests passed with six opt-in ledger
tests skipped. The live replay observed SIGKILL and one private write.
All 83 focused Python tests passed. The staged checkout passed operation
and registration coverage with 24 strict findings.

## Native to Bool map reads

The Lean ledger kind test rejected non-Native keys, non-Bool values,
an extra tuple element, extra fields in a map or cell declaration and
a scalar codec in place of the map. Six earlier generated bindings
matched byte for byte. The restored binding script passed, including
the PrivateClaim type check and 156 TypeScript tests.

The native schema test caught bypassed environment validation, acceptance
of UIntRange keys and extending schema 2 to collection size. Two focused
map tests and 17 existing collection tests passed. Nine gated cases
required separate fixtures. A shared target later selected a scratch
test binary. Recompilation and an explicit test name check confirmed
the three intended tests ran, including fresh PrivateClaim emission.

The TypeScript recovery tests caught bypassed key validation, missing
entries returned as false, a constant lookup key, map dispatch as a cell,
access after revocation and an unchecked ABI version. The transaction host
test caught missing forwarding to the worker. Restored lookup tests passed.
Node binding tests caught substitution of the snapshot, use of the cell
getter and use of the private result API. All 70 Node tests then passed.
Six retained target tests passed on a rebuilt WebAssembly module, including
rejection before finality.

The generated PrivateClaim client rejected reversed snapshots, replacement
of stored false with absence, a crossed campaign cell and a missing spent
entry. Restoring the Rust responses passed on Node and headless Chrome.
This comparison uses recorded native responses and synthetic receipts.

## Installed map counter

The bundle checks caught ignored map selection and wrong plan, circuit
size, parameter and verifier pins. Both restored bundles verified. The
shared client tests caught a skipped schema match, false at key 1,
premature key 2, absent key 2 after the second advance and a stored
false instead of absence at key 0. Restored suites passed 15 map and
10 cell cases.

An initial preflight compared the final bundle payload with the Lean
source pin because the loop reused the source variable. The driver now
checks the source separately. The full command passed on fresh ledgers.
The input test caught removal of K8, verifier, source and parameter
checks. Snapshot tests caught a skipped length check, a missing length
and an unpinned state digest. The retained pair test caught a skipped
fixture identity check. All 12 restored counter tests passed.

The archive checks caught an old edition, stale binding and transaction
host digests and a missing host check. Edition tests caught assigning
the old edition to a current run and the new edition to historical
crash receipts. After correcting a stale synthetic profile fixture,
the graph, profile and evidence tests passed. The new archive failed
comparison with the older crash build as required.

The [map source proof](../../proofs/SDKMapCounter.lean) and
[source replay](../../scripts/proofs/SDKMapCounter.lean) passed before
mutation. Writing false broke `lookup_mark` and `write_result`.
Returning false for an absent key failed `spent lookup`. Substituting
a fresh request for the stale retry failed `stale retry`. All three
changes were caught independently. After restoration the replay and
kernel check passed for all six roots. No test gap surfaced here.

Review found a schema downgrade missing from the native refusal suite.
Relabeling a shared-binding plan as schema 1 returned a stored false.
The new `downgraded shared bindings` case reproduced the bug.
After the fix, both focused tests passed. Restoring the old branch
failed the new case. With the fix back in place all three native cases
passed with the generated fixture, followed by Node and Chrome readback.

## Scalar callback success

The proof rejected swapped replay inputs and substitution of a
reconstructed request for the host request. Ignoring the second lookup
failed the replay driver's agreement check. Each mutation ran separately.
After restoration all 12 cases passed. A fresh kernel accepted
`frozen_replay_iff` with the three allowed axioms.

## Qualification stage ordering

The full SDK suite first failed six cases because the simulated checkout
lacked the new map readback stage. The fixture now requires this stage
after the binding checks and before packing. With a passing baseline,
`test_only_a_checked_archive_reaches_the_ledger` caught removal of the
map stage and then suppression of its failure. After restoration all
253 repository cases and 18 SDK Python cases passed.

## Recovery with the map-capable archive

The scalar qualification check first accepted the new four-ledger
report. Four isolated changes then selected the wrong report date,
selected an older application identity, substituted the earlier Rust
comparison or changed the report digest. The report lookup and the
application, comparison and qualification checks rejected each change
respectively. The restored report passed.

The Python comparison test caught forced use of the historical record.
The shell test caught dropped selector arguments and acceptance of an
arbitrary path. The historical comparison refused the map build. The
explicit map comparison matched 32 build inputs and 26 installed files.

The retained identity test caught merging both crash scenarios and
selecting the earlier edition. The termination test caught skipping the
full build digest check and accepting an integer in place of true.
The restored replay tests passed. The broader suites passed 253 repository
cases and 21 SDK Python cases. A fresh build under file creation mask
022 matched the original mask 077 package and all checked inputs.

The K7 inventory initially missed the new second calls. Restoring this
omission or the previous deployment count failed the aggregate check.
The native audit refused the prior native report. Reusing the previous
output label lost one comparison in the output. The new uniqueness check
now rejects this directly. Removing the SDK report pin check allowed the
wrong historical pin, which the new pairing test rejects. Restored
checks verified 110 deployments and 244 receipts across retained runs.
The fresh six-ledger comparison rejected 20 altered inputs.

## Two-writer storage boundary

The independent recovery theorem failed when a stale second request
committed or the first retry counted as another write. The mixed-outcome
witness failed when the transaction IDs differed. After restoration,
three examples passed and a fresh kernel accepted both roots.

The independent commit test caught a missing cached reply and receipt
deduplication by transaction ID alone. The mixed-outcome test caught a
skipped base revision check. Each mutation ran separately in a scratch
copy. Both tests now check the first revision on disk before retrying
the lost reply. All four filesystem journal tests passed after restoration.

## One dispatch with two private journals

Review found a crash window between the two rejection writes. The
interrupted rejection test reproduced a state error instead of a
durable rejection. Recovery now finishes the second write before any
new observation. The test covers both submission and observation.

All 14 composition tests passed before the isolated mutation run.
The crossed-peer test caught an omitted peer digest check. The
one-submission test caught a missing dispatch guard and returning the
caller receipt for both writers. The incomplete-finality test caught
a skipped receipt check. The interruption test caught ignored durable
rejection, and the namespace test caught acceptance of a shared namespace.
Each change ran separately. All 14 passed after restoration.

## Funded caller and callee journals

The Lean source check compiled three separate changes successfully.
Its stage check rejected the missing caller write. The relation check
caught comparison against the expected return. The typed claim check
caught forwarding the expected return in place of the request amount.
The native linked-call test separately caught removed caller and callee
writes through the two private key checks. Its mismatched callback case
caught removal of the caller equality constraint. Both restored runs passed.

All four bundle tests passed before and after mutation. The source test
caught separate omissions of the caller and imported WitnessSource pins.
The artifact test caught a skipped digest across five outputs. The
parameter test caught omission of the K8 parameter pin.

The driver tests caught a crossed caller source, release credit, a
substituted manifest pin, skipped chain audit, ignored restart marker
and a changed registry. The original corruption example changed file
length. A same-length substitution now catches a length-only check.
The retained report tests rejected an unchecked total, crossed installed
verifier, integer substitution for a Boolean, replaced transaction under
a skipped file pin and an extra registry credit field. Each bug ran in
isolation. All 21 private replay and 11 existing replay tests passed.

The first preflight exposed an incorrect test expectation for a scalar
Boolean. The fixture now checks the native Boolean independently of
aggregate field encoding. With a passing baseline, substituting the
request amount for the provider reply and reversing the request flag
each failed the native input comparison in sdk_pair_dual_preflight.
The first fault reached this comparison before the outer refusal check.
The restored preflight passed.

All three offline restart checks passed before and after four isolated
changes. The private state test caught ignored JSON values. The durable
phase test caught a skipped phase check on a submitted record. The
receipt test caught unordered exchanges and an unchecked retained value
in separate runs. A fresh shared build passed all three. The updated
journal suite passed the Lean kernel, native linked-call test, store
schedules, composition tests and Chrome recovery checks.

## Caller interruption after sync

Ten offline Rust tests passed. In an isolated build the checkpoint
test caught a missing private state check, a conflict treated as a
commit and a checkpoint delayed until both commits. The restored
test passed.

The Python interruption schedule test caught a repeated lost-reply
stage and an ordinary report after termination. Separate evidence tests
caught skipped snapshot checks before and after termination. The failure
test caught a bypassed interruption helper. The preflight test caught
skipped binary validation. The retained report test caught skipped exit
and checkpoint comparisons separately. All 36 private replay tests
passed after restoration. Seven helper and eleven legacy replay tests
also passed. The live test confirmed SIGKILL and two recovered commits.

## Independent SDK policy reviews

The five unit tests passed before and after isolated mutations.
The changed observer test caught removal of the review digest check.
The scope test caught independent omissions of the release flag and
registry checks. All six profile cases caught an omitted profile digest.
The refreshed profile test caught an unchecked privacy declaration.
All 15 supporting file cases caught missing verification. Bypassing
the entire review call failed the coverage entrypoint regression.
The restored CLI reproduced the prior development coverage bytes.
The full coverage check rejected 24 stale replay bindings. The live
qualification checker refused 22 altered inputs in the prepared workspace.

## Scalar processor comparison

The 512-row Lean driver caught a stale completion write at mask 0
and an early lookup assertion at mask 12 through the exact outcome
comparison. The batch check caught freezing a pending overlay at mask 1.
The source result check caught a wrong successor ledger at mask 0.
Restoration reproduced the same TSV.

In a cloned Rust build, normalizing the second lookup failed the host
terminal comparison. Replacing a wrong read with one failed the upstream
rejection check. Swapping the public header fields failed the reconstructed
statement comparison. Skipping all invalid prover calls failed the final
coverage count. The restored K7 run verified 16 proofs and rejected 496
assignments.

The Node-hosted WASM test caught a corrected first read at mask 1,
an incorrect callback count at mask 2 and a corrected second lookup
at mask 16. The digest check also refused a trailing newline. The
qualification stage test caught omission of the entire WASM check.
The live reviewer regression caught a skipped matrix digest check.
Restoration passed both stage tests and rejected 23 altered inputs.

## Pair processor comparison

The Lean driver caught a provider request replaced by the reply,
reversed argument order, a missing amount return, an unchanged total
and success without a true reply flag. The respective provider view,
argument, return, ledger and disclosure checks failed. The restored
driver reproduced all 128 rows.

The Rust session caught a forced true callback flag. Reversing the
request fields failed the private transcript comparison for PairWitness.
Limiting the change to PairCallArguments failed the header comparison.
Replacing the changed reply with expected failed the private tape check.
Reversing commitment fields failed commitment reconstruction. Skipping
the rejection count failed the coverage check. A crossed verifier pin
failed the generated key check. Each mutant ran alone in a copied tree.
The restored K7 test verified 32 proofs per operation and rejected 96
assignments per operation at the upstream assertion.

The installed WASM comparison caught an inverted callback argument flag
at provider validation, an inverted reply flag at the Lean status check
and a crossed response ID at the control ABI. The wrapper refused a
changed archive, a changed generated binding and a skipped WASM run.

Independent review found a nested SDK installation could supply the
generated pair client's import. A deliberately different nested package
reproduced the problem. The loader now checks the generated bytes and
imports a fresh copy beside the reviewed installation. The resolution
test caught direct loading from the compiler directory and a skipped
digest check separately. A second review fix checks the return status
of the final archive verification before comparing the two digests.
The restored wrapper passed both operations with the nested package
present and again with the clean installation.

## Caller and inspection processor matrices

Each test started with a passing baseline. Isolated changes ran one at a
time. The restored Lean schedules reproduced the same 72 and 24 rows.

- The Lean caller evaluator caught swapped amount and expected inputs
  at the hash preimage check. A reversed route and reversed selector each
  failed observation equality. Simulated successful foreign dispatch
  failed the refusal check.
- The Lean constructor and inspect evaluator caught a seed narrowed to
  one byte at 256, a cleared prior spent flag, a removed permission
  constraint, a bypassed spent guard, a missing return and a cleared
  spent write. Clearing optional guard metadata left the actual guard
  intact. Replacing the guard effect triggered the intended failure.
- Rust `caller_processor_matrix` rejected a changed selector, swapped
  amount and flag, a shifted commitment opening and a wrong claim sequence.
  The commitment check caught both preimage changes.
- Rust `inspect_processor_matrix` caught reversed failure precedence,
  a cleared spent write in the public statement and a skipped verification
  count for seed 256. The restored tests verified 72 K8 and six K7 proofs.
- The TypeScript ABI assertions caught reversed route bytes, an inverted
  private flag and an incremented result. Review found row counts allowed
  duplicate dispatches. Per-request counters now catch duplicate reads,
  duplicate proof requests and dispatch of a malformed input even when
  the SDK swallows the transport error. The restored SDK passed 96 rows
  and six decoded result fixtures.

Two additional mutations skipped the verifier call itself. Omitting
K8 verification for expected value 14 and K7 verification for seed 256
both survived the original tests. The caller counted inspected rows.
The inspect loop counted successful cases outside the verifier. Both
counters now advance inside the verifier after successful verification.
The same mutations failed the proof coverage assertions at 48 of 72
and five of six respectively. Each restored native matrix passed.

The inspect matrix also submits each invalid assignment to the upstream
K7 prover. Skipping spent calls failed the rejection count. Submitting
the valid preimage instead failed the unexpected acceptance check.
Expecting an unrelated error failed the exact assertion check. After
restoration, six proofs verified and 18 direct assertions failed during
preprocessing.

## Processor replay retention

The 12 focused tests passed before and after the isolated changes.

| Change | Detecting check |
| --- | --- |
| Allow a path ending in processor-crash | Shell record selection refuses paths |
| Force the Python selector to the historical crash run | Python record forwarding |
| Accept integer 1 as termination evidence | Replay graph requires a Boolean |
| Accept another scenario name for the processor record | Distinct build identities |
| Use the map build digest for the new run | Retained receipt validation |
| Load the old offline proof comparison | K7 comparison digest |
| Load the old native report with the new pin | Native audit digest |
| Skip auditor equality for the new run | Crash report test swaps the complete native report and pin |

Independent review prompted the last test. The restored aggregate also
rejected 20 individual changes to the new native evidence.

## Funded Chrome writer interruption

The page and writer suites passed 18 tests. Six additional Python
tests cover the runner and retained evidence. Each mutation ran alone.

| Change | Detecting check |
| --- | --- |
| Terminate before inspecting the lock, start recovery before release, or change the run ID | Page lifecycle and identity |
| Accept an unrelated lock | Exclusive writer lock check |
| Accept an ordinary restart or malformed transaction digest | Malformed writer message cases |
| Accept a different recovered transaction | Crossed recovery result |
| Drop the original save await, return from the lock callback or leave loaded bytes unwiped | Writer durability and lock barriers |
| Return from a failed save | Missing checkpoint case |
| Cross the checkpoint, retry marker, submitted predecessor or serialized transaction | Corresponding writer identity cases |
| Accept a stale revision, altered digest, early exchange or private state | Writer journal rejection cases |
| Treat integer 1 as a positive signal | Live projection requires all flags |
| Remove history or starting head checks | Reused receipts and invalid start tests |
| Omit the report digest or compare decoded values with Boolean and integer equality | Scope and writer evidence |
| Permit extra served files or linked inputs | Staging inventory test |
| Copy current driver bytes after the original digest check | Driver change during preparation |

Review found a timing gap between initial report validation and driver
staging. The runner now checks each copy against the hashes from the
retained report and checks the staged files again after execution.

A fresh funded replay after the fix also finalized at heights 5, 8 and
11. The two runs had distinct deployment addresses, transaction IDs and
extrinsic hashes. The first report supplies the retained reference.

## Chrome main process interruption

Each isolated change below caused the indicated test to fail. The page,
driver, provider and report tests passed before and after the changes.

| Mutation | Detecting check |
| --- | --- |
| Terminate the writer from the page or delete its database | Page preserves the writer and journal |
| Signal before checking the lock, accept another lock or accept two pending signals | Page writer marker tests |
| Start recovery before lock release, switch run ID or accept a missing lock | Page recovery probe tests |
| Accept an ordinary restart, malformed finality or repeated phase parameter | Page message and URL checks |
| Change profile or run ID across launches, or advance the server before SIGKILL | Driver launch and ordering checks |
| Accept a different exit signal, reuse the original PID or accept a dead replacement | Driver SIGKILL and liveness checks |
| Ignore the phase or first call ID, accept integer flags or skip cleanup | Driver report and timeout checks |
| Allow duplicate or excess submissions, reuse an earlier observation or omit fresh finality | Provider recovery sequence |
| Accept a crossed marker or third submission from the writer | Provider writer sequence |
| Accept a rejected submission or a receipt for another transaction | Provider response tests |
| Count submissions without matching IDs or omit follow-up observation | Ordered audited receipt test |
| Accept integer evidence flags from the live browser | Live projection test |
| Drop the worker run or all prior runs from duplicate checks | Retained history test |
| Ignore the outer digest, accept integer flags or trust driver hashes from the report | Reviewed inputs and release scope tests |

Review narrowed the evidence labels to the Chrome main process, lock
availability on restart and first-call observation before follow-up
submission. The first local run finalized at 4, 7 and 10. The retained
run finalized at 5, 8 and 11 with distinct addresses and receipt IDs.

The live runner test also caught omission of the provider comparison,
bypass of the independent Rust receipt audit and failure to remove
the process-specific page before rechecking the common web directory.
The final process replay repeated heights 5, 8 and 11 on another ledger.
The restored suites passed 26 JavaScript tests, 45 SDK Python tests
and 259 repository tests.

## Accepted second call

Each trial changed one behavior in isolation. The restored suites passed
52 JavaScript tests, 54 SDK Python tests and 259 repository tests.

- The page's initial-result tests caught decorated and truthy restart
  markers. The marker test caught the wrong durable stage. Write sequencing
  caught terminating the parked worker, deleting the database and posting
  before checking the lock. The writer-lock test caught a crossed lock.
- The recovery success test caught starting before lock release, choosing
  ordinary resume and forwarding a raw receipt. The probe test caught an
  unavailable lock. Recovery refusal caught private observation fields.
  Mode validation caught extra phase flags.
- The durable hold test caught early publication, normal return releasing
  the lock and failure to wipe Accepted bytes. The named rejection cases
  caught skipping the early exchange guard, accepting advanced state or
  a wrong total, crossing the prior exchange identity, crossing checkpoint
  transaction or attempt, allowing revision zero and permitting extra
  report or receipt fields. The lock test caught shared access.
- The fresh-observation test caught allowing another operation, observing
  the wrong transaction, accepting one observation and treating a truthy
  lock result as success. The incomplete-marker test caught a fourth
  submission, missing prior observation and unchecked marker rows.
  The reload test caught accepting the retry as the recovery observation.
- The launch sequence test caught skipping the kill and skipping the head
  wait. Removing the signal check initially survived because a later
  rejection masked the error. The clean-exit test now also verifies the
  driver never starts the head wait after normal exit.
- Writer handoff caught duplicate replacement sites. Head advancement
  caught allowing equal height. Inclusion tests caught mutable extrinsic
  identity and accepting a recovery head equal to the writer head.
  Earlier-run tests caught dropping history, ignoring the pin and using
  loose JSON equality for booleans and numbers.
- Review reproduced acceptance of the deployment hash at height 12 with
  a recomputed test pin. The verifier now checks both directions of the
  height and hash mapping. Removing the hash index failed the reuse test.
  Removing the height index initially survived because receipt validation
  already rejected the sample. A direct conflicting-height test now catches
  the missing index. All 20 Python mutations failed as expected on rerun.

## Independent PairWitness audit

The restored Rust example passed three tests. The Python suite passed
274 tests, including 12 focused audit tests. The coverage checks exercised
six operations, 36 scoped proofs and 24 strict findings. A separate copy
of the prepared SDK policy rejected 23 altered inputs.

- Rust exact_pair_statement caught removing the communication comparison
  and the Impact comparison separately. strict_public_pair caught missing
  checks for a shared transaction ID, overlapping heights, a crossed
  contract, an incorrect state digest and noncanonical heights. The
  duplicate transaction initially survived. The new case uses the same ID
  for both events. exact_v4_envelope caught ignoring the version and
  ignoring a truncated payload inside an otherwise valid envelope.
- The Python scope test caught accepting a boolean schema version. The
  metadata test caught skipping identity checks. The public pair test caught
  equating a boolean with an integer. Freshness tests caught dropping the
  contract comparison, dropping intent IDs and skipping the identity set
  comparison. The echo test caught omitting the negative auditor result
  check. The CLI test caught ignoring preflight.
- Coverage trace rejection caught skipping the report digest and skipping
  semantic validation independently. A recomputed test pin let the crossed
  transaction reach the semantic check.
- The live driver changed one hex digit in the call extrinsic hash and
  required a failure with empty output before checking the valid pair.
  The Rust verifier rejected each single-field change to the 22 public
  inputs. The public check makes no claim about private commit timing.

## Installed PairWitness transaction hosts

The restored suites passed 281 repository Python tests, 57 SDK Python
tests and 22 JavaScript tests. The retained run followed an earlier
combined trial during which a worker briefly mutated the shared validator.
The retained run used restored sources throughout. Both combined runs
passed offline review with distinct deployments and receipts.

- The host config fixture caught changing the callback operation to v2.
  The fresh-state test caught starting at 1. The generated-client tests
  caught requiring two callbacks, omitting the request ID upper bound,
  skipping receipt height progression and skipping the finalized total.
- The Node finalized-state test caught dropping the state digest check
  with a same-length replacement. The browser wire test caught allowing
  the wrong pair amount. The test harness clones values across JavaScript
  contexts to compare their contents and preserve primitive types.
- Removing the broadcast count comparison initially survived. The old
  case checked only the integer type. The host-count test now rejects
  zero and two. Omitting the restart flag comparison also survived since
  the original test removed the field entirely. The test now rejects
  false and integer 1. Distinctness tests caught omitted receipt checks.
  The length test caught accepting oversized states. A wrong state pin
  failed the valid-host fixture.
- The offline review tests caught ignoring the report pin, loose boolean
  and number equality, allowing extra host fields and skipping cross-host
  identity checks. The fresh-ledger test caught skipping the Python chain
  check and skipping the independent Rust auditor in separate trials.
  Both live audits also rejected a changed call extrinsic hash.

## Named application results

Each trial started from a passing implementation. Restore the original
before the next change and rerun the checks on the restored sources.

- The K7 PairCallArguments proof test caught replacing the declared
  output with an empty map. The named and unit tests both caught leaving
  the result readable after the call client took ownership. A rejected
  descriptor still permits retry. Reading the result preserved the bytes
  of the public proof.
- The Node binding fixture caught amount 15 in place of 14 and an ordinary
  token on the private result channel.
- The browser adapter tests caught skipping the byte wipe, omitting
  cleanup on a failed result read, accepting an extra result field and
  letting a named result through the unit path.
- The generated TypeScript client caught an alias changing 14 to 15
  during submission. The mismatch and legacy tests caught removing the
  codec identity check and the unit requirement separately.
- The public report tests caught accepting integer 1 as a result flag,
  accepting true as a count and accepting any positive state length.
- Inverting the Chrome restart requirement failed the launcher test.
  The first live drivers queried a client during a pending request.
  The Node test now checks the durable journal. The browser test checks
  acceptance through the progress callback and requires a subsequent
  private write. The recovery launcher still requires a worker restart.

All 15 changes failed the intended checks. No mutation survived. After
restoration, 222 TypeScript, 92 focused JavaScript, 328 repository Python
and 57 SDK Python tests passed. The Rust library passed 206 tests with
108 ignored by default. Both K7 result tests passed separately. The
combined live replay passed on Node and Chrome.

## Named result recovery

Review found two gaps in the prior tests. The browser released a private
result if cancellation arrived during proving. The Node fixture allowed
proof before completion and cancellation after proof. New regression
tests failed before the fixes. The browser now frees both proof owners
without reading the result on late cancellation. Node tests also cover
retry after a failed client start.

Seven isolated changes failed their intended checks.

- The abort test caught removing the post-proof signal check.
- The Node binding test caught permitting proof before completion and
  permitting cancellation after proof in separate runs.
- The generated recovery test caught returning a worker exception
  carrying a private extra field.
- The host evidence test caught ignoring the worker restart flag,
  counting only one Node recovery and accepting a second broadcast.

After restoration, 222 TypeScript package tests, 95 JavaScript host tests,
330 repository Python tests and 57 SDK Python tests passed. Both replay
modes passed on fresh Node and Chrome ledgers.

## Independent named call audit

Ten deliberate implementation changes failed the intended checks.
Each trial restored the original source or discarded the isolated copy.

- The Rust callee profile test rejected the unit contract verifier key,
  initial state hash and final state hash in three separate trials.
- The host wiring tests caught skipping the chain check, skipping the
  Rust check and selecting the unit auditor. The first in-memory harness
  copied the module globals and lost the mocked worker. That trial gave
  no mutation evidence. The corrected harness shared the test mocks.
- Offline tests caught bypassing the report digest, trusting the supplied
  auditor digest, accepting a repeated address and skipping the receipt
  uniqueness check.

Both Rust examples passed four tests each. All 63 SDK Python tests passed.
Each of four live audits independently rejected a changed extrinsic hash
and 22 changed proof statements. The rebuilt named auditor matched the
binary used for the live checks byte for byte.

## Named SDK qualification inputs

The graph, readback and live preflight checks ran on isolated copies or
in memory. Each trial started from the original implementation. No
retained receipt or proof report changed.

| Bug introduced | Test that caught the bug |
| --- | --- |
| Accept the historical finality edition as live | `test_crash_records_have_distinct_build_identities` |
| Skip the live edition digest | `test_live_evidence_requires_current_edition_and_graph` |
| Compare the number of browser outputs instead of exact files and hashes | `test_live_evidence_requires_current_edition_and_graph` |
| Accept an unknown predecessor binding | `test_client_replaces_only_the_pinned_binding` |
| Follow a readback symlink | `test_read_rejects_symlink` |
| Allow a historical or absent report set in live mode | `test_history_and_empty_directory_are_offline_only` |
| Skip the last named readback | `test_reject_each_omission_or_mixed_edition` |
| Drop the live flag at the qualification entry point | Isolated preflight with all six archived readbacks and current offline coverage |

The first entry point trial also hit a stale coverage file. The repeat
used a temporary copy of the processor profile and regenerated offline
coverage. Only the mutant accepted the archived reports. The restored
entry point rejected them before any ledger started. The live controls
now replace all six reports together and also remove all six. Each
control runs in a disposable copy.

The restored graph suite passed five tests. The readback suites passed
nine. The restored replay suite passed 64 tests. The first repository
run skipped the pair deployment class because the fixture paths were
unset. With the deployment inputs configured, all 339 repository
tests passed. The scalar profile suite passed 19 negative controls.

## K7 receipt inventory and named readback summary

Removing the recovery-repeat registration initially reduced the accepted
K7 inventory from 116 deployments and 260 receipts to 112 and 252.
Removing the followup registration instead produced 112 and 248.
The aggregate now checks the registered scenarios plus the separate
recovery-repeat run before counting receipts. Both omissions fail.
The full retained audit still produces the same bytes.

| Bug introduced | Test that caught the bug |
| --- | --- |
| Check only the number of SDK report names | `test_complete_inventory_rejects_missing_reports_even_when_counts_shrink` substitutes another name |
| Accept a subset of native runs | `test_native_inventory_rejects_omission_and_reassigned_modes` removes each native run |
| Ignore the lost submission acknowledgement mode | The same native inventory test flips the mode |
| Count only the first call after deployment | The complete inventory test checks 260 receipts |
| Allow additional named readback files | `test_rejects_incomplete_and_extra_readback_inventories` |
| Select archive mode for a current summary | `test_rejects_a_report_changed_after_live_validation` checks the mode |
| Trust a file reopened after validation | The same test changes a count between reads |
| Hash normalized JSON instead of the actual bytes | `test_cli_summarizes_verified_files_without_an_archive` |
| Report the number of files as the total row count | The same CLI test sums the six fixture counts |

The restored suites passed 32 inventory and native comparison tests,
14 readback tests and 64 replay tests. The readback tests use temporary
fixtures. Only a fresh runtime replay supplies measured readbacks.

## Local and Linux qualification preflight

A current set with a seventh readback originally passed the live check
and failed the offline summary. Both entry points now use the same
inventory check. A temporary fixture exercised 23 changed inputs and
three invalid readback sets. No ledger used this fixture.

| Bugs introduced one at a time | Test that caught each change |
| --- | --- |
| Allow additional readbacks, then separately treat every JSON file as a readback | `test_unreviewed_report_cannot_join_current_inventory` |
| Skip local preflight, run the ledger first, ignore a refusal, or check a different directory | `test_only_a_checked_archive_reaches_the_ledger` |
| Skip Linux preflight, omit the readback summary, run preflight before preparation, or continue after failure | `test_workflow_requires_preflight_in_the_selected_policy_before_ledger` |

All ten changes failed their targeted tests. The restored suites passed
32 focused tests and 64 SDK replay tests. Shell syntax, actionlint and
the diff check passed locally. The workflow tests inspect the Linux job
and use local stand-ins for expensive stages.

## Measured readback summary

The test `test_retained_summary_matches_all_six_measured_reports`
caught three independent changes to the summary result in memory.
The first replaced the input total with the number of files. The
second granted release credit. The third substituted a zero digest
for the measured inspection report. All six summary tests passed
after restoration. No measured file changed during these checks.

## Named-result ledger retention

The measured summary test caught three altered values as described
above. Seven further changes targeted the retained ledger checks.
Each ran separately in memory.

| Bug introduced | Test that caught the bug |
| --- | --- |
| Select the changing current edition for the retained named-result run | `test_retained_named_result_survives_live_edition_changes` |
| Skip the full build digest | `test_later_crashes_require_their_full_builds_and_termination_claims` |
| Accept integer 1 for the termination flag | The same termination test |
| Pair the named SDK record with the earlier processor native run | `test_crash_reports_keep_separate_native_sdk_and_k7_evidence` |
| Omit four second calls from the expected inventory | `test_complete_inventory_rejects_missing_reports_even_when_counts_shrink` |
| Default the CLI to the processor archive | `test_python_passes_the_selected_record_to_comparison` |
| Default the Python comparison to the first crash archive | `test_build_comparison_is_separate_from_live_evidence` |

The first selector trial copied the module namespace and missed the
test's build stub. Repeating with the original module globals isolated
the selector change. All seven mutations failed their intended checks.
After restoration, 372 repository tests and 65 replay tests passed.
A fresh package comparison matched the 32 build fields and 26 installed
files. The combined K7 check rejected 20 changes to the native companion.

## Unacknowledged browser write

The live test passed on two disposable ledgers. The second run used a
distinct writer signal. Each mutation below ran separately in memory,
with the original code restored and checked after each case.

| Injected defect | Detecting test and case |
| --- | --- |
| Allow an additional private write | ExchangeTests.test_recovery, duplicate |
| Permit a missing cache hit | ExchangeTests.test_recovery, uncached |
| Accept a conflicting receipt | ExchangeTests.test_recovery, conflict |
| Ignore a different contract in the receipt | ExchangeTests.test_recovery, crossed |
| Ignore the changed private value | ExchangeTests.test_recovery, changed |
| Ignore the writer's changed Accepted revision | ExchangeTests.test_recovery, revision |
| Let the writer use an existing receipt | ExchangeTests.test_recovery, cached |
| Read the journal reply before the promise resolves | ExchangeTests.test_recovery, valid writer |
| Accept the earlier worker signal | ExchangeTests.test_recovery, page signal check |
| Compare only receipts during offline review | ExchangeTests.test_report, seven rejected report changes |

No mutation survived. Two writer assertions gained case names for clearer
diagnostics. All 67 SDK replay tests passed after restoration. The offline
review matched the retained run and all three earlier interruption records.

## PairWitness SDK edition

Each change ran separately in memory. The original function passed before
and after each mutation.

| Change | Detecting test |
| --- | --- |
| Compare live inputs with the processor edition | PairHosts.test_live_build_selection |
| Accept the earlier native auditor | PairHosts.test_preflight_rejects_prior_binaries |
| Accept the earlier generated client | PairHosts.test_preflight_rejects_prior_binaries |
| Skip the previous host receipts when checking reuse | PairHosts.test_named_edition, both host substitutions |
| Validate the current record against the earlier archive | PairHosts.test_named_edition, current record |

The first preflight mocks lacked installed files and driver hashes. Those
incidental exceptions obscured the cause of failure. Adding both fields
and isolating file reads made both binary mutations fail on the missing
rejection. All five mutations failed for the intended reason. All 70 SDK
tests passed with the restored runner.

## Named result preflight

Seven isolated mutations failed. NamedResultInputs.test_installed_inputs
caught selection of the processor build, a skipped archive digest and a
skipped package file comparison. Restoring the valid file map before the
archive case isolated the two checks. NamedResultInputs.test_staged_identity
caught skipping the adapter, reversing recovery mode and comparing only
the archive. Rebuilding from the parent directory with an absolute
package path caused live preflight to reject transaction.mjs before any
ledger started. Restored preflights passed for both modes and all 72 SDK
tests passed. No retained ledger evidence changed.

## Installed inspection bundle

The installed module passed 19 frame cases and a funded three-seed Node
replay. The Rust channel passed two focused tests. A review identified a
missing final reply which kept the bridge waiting after the parent closed
its pipe. The new test reproduced the timeout. Counting all five input
frames fixed cleanup and preserved normal completion.

| Isolated mutation | Detecting check |
| --- | --- |
| Require equal deployment and call transaction IDs | Generated module, valid four-operation transcript |
| Remove the mock keychain flag | InspectBridge.test_eof |
| Remove the disposable password store selection | InspectBridge.test_eof |
| Skip profile removal | InspectBridge.test_eof |
| Count outgoing requests instead of incoming replies on EOF | FinalReply.test_interrupted_final_reply |
| Accept only four incoming frames | FinalReply.test_final_reply_then_eof |
| Accept any client identity | InspectionBundle.test_host_identity |
| Skip transcript reconstruction | InspectionBundle.test_transcript_and_scope |
| Allow reused receipts from the earlier Node run | InspectionBundle.test_reject_old_receipts |
| Invoke browser tool capture in Node mode | InspectionBundle.test_node_mode, mocked probe |
| Accept the other host's transport | channel::inspection_host_selection |
| Skip generated bundle digest validation | channel::altered_bundle_rejected_by_both_hosts |

All twelve changes failed their checks. The restored SDK suite passed
81 tests. The four bridge tests use a disposable stand-in and never start
Chrome. The funded evidence covers Node only.

## Staged verifier upgrade

The [K6 sequence](staged-verifier-upgrade.md) passed all three Rust tests.
Each change below ran alone. The post-call replacement test caught every
Rust change. The restored suite passed 3/3. Independent funded runs settled
at 5/8/11/14/17 and 4/7/10/13/16 on different disposable deployments.
Ledger WASM checked all ten states. Only the first report is retained.

| Fault | Check which failed |
| --- | --- |
| Reset data in the predicted replacement | Predicted and applied state bytes differed |
| Ignore counter drift | Prior state with advanced counter passed admission |
| Skip scalar decoding | Out-of-range value 256 passed admission |
| Reject prior call recovery | Reconstructing the first call binding failed |
| Reject locking changed storage | Lock after the successor call failed |
| Require counter 1 for retirement | New owner failed to lock after rotation |

Review exposed the last failure on the original implementation. The test
now forks the committed successor, rejects the retired signer and checks
the new signer locks at counter 3 with value 15. A deliberate return to
counter 1 failed this regression.

The [WASM reader](../../scripts/zkir/check-staged-upgrade.mjs) rejected
five separate wrong expectations. Resetting 14 to zero failed the saved
cell check at receipt index 2. Delaying replacement failed the verifier
check at 2. Omitting the final increment and expecting an active owner
failed the counter and owner checks at 4. Substituting the prior key for
the sibling failed at 0. All five states passed again after restoration.

The [receipt tests](../../tests/test_staged_upgrade.py) passed 11/11.
The scope test caught a loose false comparison, skipped genesis check
and skipped manifest checks separately. The stage test caught trusting
the receipt event. The length, encoding and digest tests each caught
removing the corresponding validation. The address test caught allowing
a second contract. The order test caught using inclusion instead of
finalization. The hash test caught allowing the starting block or genesis.
The nonadjacent duplicate test caught checking adjacent receipts only.

The [bundle builder tests](../../tests/test_verifier_maintenance_bundles.py)
passed 5/5 with fixture tool responses. The K6, verifier, manifest,
assembler failure and publication tests respectively caught skipping the
parameter check, skipping the replacement verifier check, ignoring the
manifest pin, skipping assembler verification and publishing early.
The real builder produced all three pinned bundles for the funded runs.

The only observer source difference in `collection_ffi.rs` exposes
`root_cell_value` inside the crate. Reverting each reviewed digest
separately failed `test_reviewed_support_and_reports` for constructor,
`test_caller_evidence` for caller and `test_common_support` for pair.
All 52 readback tests passed after restoration.

## Worker reply loss and Rust call identity

Both Node and browser adapter cases in `transaction-host.mjs` failed
when a post-commit exception lost its uncertainty status, dropped the
attempt ID or permitted another submission. Marking the attempt submitted
before opening the worker initially escaped. A new startup failure check
requires a redacted provider error, zero dispatches and one successful
retry. Both adapters caught all four faults on repeat. The restored
generated host suite passed 19/19. The SDK suite passed 222 tests.
These adapter tests run in Node and do not exercise a Chrome process.

In Rust, `single_call_binds_only_the_signed_target` caught validating
only checkpointed calls and binding a journal before rejecting the wrong
entrypoint. The first allowed a mismatched target. The second left a journal
after refusal. The restored client suite passed 59 tests with two
fixture-dependent tests ignored.

The named-result record retains its own application graph. In three
separate in-memory changes, `test_crash_records_have_distinct_build_identities`
caught a wrong application output, installed transaction host and recovery
source digest. The restored graph suite passed 6/6. The previous build
passes its original graph checks and fails current graph validation.

The Node receipt test caught five isolated changes. Selecting the old
edition or reversing the interruption expectation failed the identity
or scenario assertion. Replacing the follow-up with the first call
failed continuation validation. Using deployment as the starting head
failed ordering. Comparing a receipt with itself failed distinctness.
The [instrumented worker](../../sdk/typescript/test/proof/lost-after-commit.patch)
also exercised reply loss after a real commit on a separate ledger.
The restored graph suite passed 7/7. The ledger runs used a build of
20 December and were [not repeated on the current build](typescript-sdk-replay.md#runs-not-repeated-on-the-current-build).
