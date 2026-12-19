# Big Bang 11 mutation checks

Each row lists changes tried separately. The reviewer restored each change before the next run. These controls test the checks themselves. The ledger reports record execution of the restored builds.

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
