# Big Bang 11 SDK lifecycle and recovery

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

The circuit sizes on this page are from Ledger 9 with ZKIR 3.2.1,
[an earlier target](../guide/README.md#the-target-profile).

## Merged qualification update

[PR #2688](https://github.com/awjreynolds/noctium/pull/2688) merged into `main` on 20 December 2026
at [`344f30a6`](https://github.com/awjreynolds/noctium/commit/344f30a691b97a361862b08b0e4b29601b08412d).
The SDK preserves the original attempt ID when a worker loses a reply.
A replacement worker checks the finalized receipt before committing private
state. Rust also checks the signed call target before binding the journal.

- [Linux SDK qualification](https://github.com/awjreynolds/noctium/actions/runs/50648863712) passed on
  `4d48d5bf` in 2 h 1 min 34 s. Node and Chrome each ran normal submission
  and dropped-acknowledgement recovery on separate development ledgers.
- [Compiler and contract examples](https://github.com/awjreynolds/noctium/actions/runs/50639207663)
  passed on `3f8a3b4d`. Only the Linux job timeout changed afterward.

The [clean checkout checks](big-bang-11-mutations.md#clean-checkout-regressions)
cover the build and loader fixes. The following sections preserve local
results for specific historical builds. The 24 strict release checks remain
open. [Big Bang 12](big-bang-12-handoff.md) extends recovery to signed
verifier replacements and contract locks.

## Local integration checkpoint

At `e333aa24` the local branch was 95 commits ahead of the cached
`origin/main`. The last code change was `dac9f8f0`. The subsequent
commits add evidence, checks and reproduction instructions. Review found
three defects in the initial implementation. The corrected code preserves
recovery identity after worker reply loss, rejects a mismatched signed call
before journal binding and allows a rotated owner to lock changed storage.
The [mutation log](big-bang-11-mutations.md#staged-verifier-upgrade) records
the regression tests.

The full local `prepare-localnet.sh` run finished at 12:20 UTC on
20 December. Fresh Lean replay and native comparisons checked six
operations across 589,824 readback cases. The SDK matched 14 pending
progress schedules and 67 transaction schedules. The rebuilt archive,
32 build fields and 26 installed files matched the parallel build used
on the three Node ledgers. Both preparations rejected 23 altered inputs
and three invalid readback sets. The fresh strict policy exited 1 with
six findings each for policy review, processor agreement, host behavior
and deployment.

The offline workflow group passed 74 Node tests and 145 Python tests.
Rust passed 207 library tests with 110 ignored. The separate K6 sequence
passed all three selected tests. Both workflow files passed actionlint.
These local runs used macOS. The separate ARM64 Linux verifier rebuild
requires 2 GiB of available memory. The local probe measured 1,225,684 KiB.
The hosted Ubuntu workflow above ran on a separate runner.

## Current local evidence

The worker reply edition changed only the transaction host source digest
relative to the named-result edition. It was for Ledger 9 and is deleted. An unclassified exception after dispatch now preserves the
attempt ID and requires recovery. A failure opening the worker still
allows retry. The Rust client checks the signed call target before
binding a journal. See the [regression results](big-bang-11-mutations.md#worker-reply-loss-and-rust-call-identity).
The [replay checks](typescript-sdk-replay.md#run-the-check) use the new edition.
The historical named-result receipts and browser bundle retain their
original pins. They give no funded qualification to the newer build.

Eight SDK runs named in this handoff used builds of 20 December 2026 and were
not repeated on the current build. The [SDK replay guide](typescript-sdk-replay.md#runs-not-repeated-on-the-current-build)
lists three of them with their archive. The records of the other five are deleted: these
runs need new evidence on Ledger 10. All eight are history and close no gate.

The Node receipt record covered three fresh K7 ledgers on Ledger 9. The
record is deleted.
The parallel package build used the reviewed six-operation reports
and regenerated coverage. Its preflight refused 23 altered inputs
and three invalid readback sets. The native auditor checked the
deployment and both calls on each chain before teardown.

| Node run | Deploy | Call | Follow-up |
| --- | ---: | ---: | ---: |
| Normal | 5 | 8 | 12 |
| Lost acknowledgement and process termination | 4 | 7 | 10 |
| Exception after commit | 5 | 8 | 12 |

The first two runs used the packaged build with the standard Node worker.
For the third run a [test patch](../../sdk/typescript/test/proof/lost-after-commit.patch)
saved the committed receipt in the test harness and threw before the SDK
received the reply. The SDK returned uncertainty with the attempt ID and
refused another submission. Fresh process recovery matched the saved
transaction identity and kept revision r2. The Node-only diagnostic
used the same application, SDK and auditor. The offline check
`python3 -B sdk/typescript/test/test_replay_graph.py` checks the recorded build
digests, nine receipts and distinct ledgers. It applies the test patch to the
current worker only to show that the patch still fits.
No browser or Linux qualification accompanies these runs.

The [installed inspection bundle](sdk-operation-coverage.md#installed-inspection-bundle-on-node)
passed on Node at heights 4/7, 10/13 and 16/19. All six receipts matched
the prior Node run on contract and state. The [mutation log](big-bang-11-mutations.md#installed-inspection-bundle)
covers the SDK, report checker, Rust channel and disposable process cleanup.
Chrome inspection remains unqualified. A Keychain prompt interrupted the
initial synthetic tests. The test browsers and profiles were removed.
The revised launcher has only run against a stand-in. Keep browser launches
out of unattended inspection checks.

The [named-result SDK run](typescript-sdk-replay.md#scalar-recovery-with-the-named-result-sdk)
finished at 10:33 UTC on 20 December. Six fresh ledgers produced 16
receipts across Node, Chrome, Rust and C++. The K7 inventory of that
day covers 122 deployments and 276 receipts. Including all four Chrome interruption
runs gives 126 deployments and 288 receipts. The [last of them](typescript-sdk-replay.md#chrome-restart-after-the-private-write)
killed Chrome after the second private write and before acknowledgement.
Recovery read the saved receipt once, kept revision r2 and submitted
nothing. All [ten mutations](big-bang-11-mutations.md#unacknowledged-browser-write)
failed as expected.
The [mutation checks](big-bang-11-mutations.md#named-result-ledger-retention)
exercise build and evidence selection. The run adds development
evidence only. All 24 strict findings remain open.

The PairWitness rerun passed on Node and Chrome with the package of that
day. The native receipt auditor checked both proofs. The separate PairWitness inventory covers six deployments and
twelve receipts including the earlier SDK and native records. See the
[mutation checks](big-bang-11-mutations.md#pairwitness-sdk-edition).

A separate local package rebuild reproduced all 32 build fields and all
26 installed files. The offline K7 comparison
matched eight inputs across the package and the Rust reference. Two
fresh native ledgers finalized Rust and C++ deployments at height 5
and calls at height 8. Both recovered after losing the submission
acknowledgement. The receipt auditor matched the rebuilt SDK auditor.
The native run and the SDK use different runtime binaries.

The local outputs under `build/experiments/bb11/named-qualified/` are
`rebuilt-identity.json`, `k7.json` and `native-k7.json`. The combined review passed.
A separate Linux ARM64 preflight after
native teardown measured 1,206,524 KiB available against the 2,097,152 KiB
minimum. The four development services stayed up.

Installed WASM matched 512 scalar cases and 128 cases
for each pair entry point. The caller and inspection checks covered
72 caller inputs, 24 inspection inputs and six decoded results.
The [eight mutation checks](big-bang-11-mutations.md#named-sdk-qualification-inputs)
cover the separation of archived and live inputs. These checks grant
no new ledger or Linux qualification.

Live qualification requires six measured readbacks. Each must match
the retained report byte for byte after substituting the reviewed
binding hash and updating the inspection link to the current constructor
report. Offline coverage keeps the original ABI evidence. Compare a
current archive only with a record from its own build. The processor
crash record belongs to the earlier package.

The [independent named-call audit](typescript-sdk-replay.md#independent-named-call-audit)
verified four new calls against their deployed keys using the package
with the revised README from 20 December 2026. It was not repeated on the
current build. Both hosts deployed at 4 and called at 7
in the control runs. Both recovered calls at 8 after deployment at 5.
The offline check counted ten distinct deployments and twenty receipts
across all three named-call records. Only the four new calls have this
additional proof audit. See the [mutation results](big-bang-11-mutations.md#independent-named-call-audit).

The [named recovery run](typescript-sdk-replay.md#recovering-a-named-call)
checked four fresh deployments and eight receipts on the package prepared
for that run.
Both hosts recovered a lost acknowledgement with one broadcast and one
private commit. The [mutation log](big-bang-11-mutations.md#named-result-recovery)
covers the late cancellation fix and the corrected Node fixture.
The Linux ARM64 builder reported 1,212,960 KiB of available memory after
ledger teardown. The guard requires 2,097,152 KiB. All 24 release checks
remain open.

The [named result replay](typescript-sdk-replay.md#named-results-on-node-and-chrome)
used a new 26-file package on two disposable Ledger 9 nodes. The generated
PairCallArguments client returned 14 after one call broadcast and one
private commit per host. Node deployed at 4 and called at 7. Chrome
deployed at 5 and called at 8. Python checked both receipt pairs
against canonical blocks and state. This run covers uninterrupted calls.
The earlier recovery evidence below belongs to its original SDK archive.
This local run did not qualify the package on Linux.

The 20 December local run finished SDK preparation at 07:52 UTC and
the [four-ledger replay](typescript-sdk-replay.md#scalar-recovery-with-the-processor-replay-build)
at 07:58 UTC. The combined check used both K7 and K8 and the SDK
boundary checks. All six readback reports matched the retained bytes
across 589,824 records. The installed scalar WASM matched 512 rows.
The prepared policy refused 23 altered inputs. The pair, caller and
inspect processor matrices ran separately against the same archive.

A separate rebuild matched all 32 build inputs and 26 installed files.
The two native ledgers brought this run to six deployments and 16
receipts. The aggregate inventory checked 116 distinct deployments and
260 receipts. The [mutation log](big-bang-11-mutations.md#processor-replay-retention)
covers record selection and cross-run refusals. The restored suites
passed 259 repository tests and 21 SDK tests. The Linux ARM64 builder
had 1,244,660 KiB available against a minimum of 2,097,152 KiB. The
development containers stayed running. No new Linux result is claimed.

All six operations have scoped ABI agreement evidence. The current
[coverage review](sdk-operation-coverage.md#read-the-findings) records
36 development proofs across six operations. Each operation now has
fixture-specific elaboration evidence. [Retained deployments](sdk-operation-coverage.md#retained-deployment-identity)
cover all six operations on disposable ledgers. The three [pair deployments](sdk-pair-deployment-replay.md)
passed on three fresh ledgers. The caller route points to the deployed callee.
Four release gates per operation give 24 strict findings. The scalar edition
bound the retained local identity, registration theorem and [compiler receipt](sdk-scalar-registration-replay.json)
alongside the earlier ABI proof and readback hashes. It was for Ledger 9 and is deleted.

Fresh kernels checked two [constructor roots](sdk-constructor-agreement.json),
four [pair roots](sdk-pair-source.json), three [pair registration roots](sdk-pair-registration.json)
and five [caller roots](sdk-caller-source.json).
The syntax drivers rejected 21, 32 and 18 changes respectively.
The decoders and fixture source locations remain trusted.

The combined replay included translation and registration with both
compiler receipts. Coverage and edition checks passed. The two pair
clients and caller each decoded 131,072 native result and state records.
The caller checks one recorded claim with a fixed opening and route.
Foreign dispatch, authentication of caller intent and settlement remain
outside these checks. See the [mutation log](big-bang-11-mutations.md#pair-claims-and-caller-abi).

A separate [funded PairWitness call](sdk-pair-witness-call.json) finalized
at block 8 after deployment at block 5 on Ledger 10. The Rust client dropped the
submission acknowledgement, reopened its journal and recovered the same
transaction. One broadcast led to one private commit after finality.

An [independent Rust audit](sdk-pair-deployment-replay.md#independent-pairwitness-receipt-and-proof-audit)
checked a new PairWitness deployment at height 5 and claim at height 8.
The read-only process matched both receipts, verified the proof against
the deployed key and confirmed only the total changed from 0 to 14.
Coverage now includes this separate record. Regenerate sdk-coverage.json
for new prepared runs. The previous prepared archive keeps its own report.
See the [mutation results](big-bang-11-mutations.md#independent-pairwitness-audit).

The [installed PairWitness replay](typescript-sdk-replay.md#funded-pairwitness-recovery-on-node-and-chrome)
used the same generated client and archive on Node and Chrome. Node
deployed at 5 and called at 8. Chrome deployed at 4 and called at 7.
Each recovered after one lost submission acknowledgement and committed
one private write. Both passed the independent Rust receipt audit.
With two native runs this gave four
deployments and eight distinct receipts. The records of these Ledger 9 runs are
deleted. The runs need new evidence on Ledger 10. See the [mutation log](big-bang-11-mutations.md#installed-pairwitness-transaction-hosts).

The [funded composition](sdk-pair-deployment-replay.md#funded-caller-and-callee)
settled PairCaller and PairCallArguments in one transaction at block 10
after deployments at blocks 4 and 7. The route stayed fixed and the
callee total reached 14. A second replay
settled at block 11. A fresh process reconstructed the transaction
and intent IDs from the three included extrinsics. Both runs cover one
fixture. The records of these two Ledger 9 runs are deleted.

A [third run](sdk-pair-deployment-replay.md#callee-journal-recovery)
deployed at blocks 10 and 13 and settled at block 16. After independent
inclusion verification, three fresh Rust processes recovered the callee
journal. One private write survived a lost reply. The final reload issued
zero exchanges. The separate Lean kernel accepted five theorem roots.
This covers one private writer. A caller and callee with independent
private journals still need a recovery protocol.

## Verified on macOS

- The [transaction host replay](typescript-sdk-replay.md#pending-lookup-cancellation)
  covered four fresh Ledger 9 networks. Both Node and Chrome cancelled a
  pending lookup, refused a later lookup and retried from the same deployment.
  Each accepted call committed private state once. Normal recovery preserved
  inclusion after head advancement. Lost acknowledgements required no resubmission.
- The ledger report, the termination replay and the fresh Rust and C++
  audit brought the earlier corpus to 104 deployments and 228 receipts.
  The two reports used the same receipt auditor. Their native runtime
  builds differed. The three records were of Ledger 9 and are deleted.
  The package built identically under two file creation masks. A fresh
  local rebuild matched all 32 build inputs and all 26 installed files.
- The restart replay covered the subsequent build. Its record was of
  Ledger 9 and is deleted. On four fresh networks Node and Chrome authenticated
  the original deployment, recovered the saved Call and released its state
  once after finality and durable commit. Both started another witness and
  cancelled at its first pending read. Neither journal changed. A second
  build reproduced all 32 inputs and all 26 installed files.
- The [second call replay](typescript-sdk-replay.md#finalizing-a-second-call-after-recovery)
  continued from the returned state handle. All four networks finalized a
  second Call on the original address. The independent auditors checked
  total 14 before the second Call and total 18 afterward. All twelve
  receipts and the corresponding build inputs passed verification.
- The [call-only host replay](typescript-sdk-replay.md#recovering-a-committed-second-call)
  verified the installed package on Node and Chrome. Both reopened the
  second committed Call and read total 18 without another submission. A
  clean rebuild matched 32 inputs and 26 installed files.
- The [interruption replay](typescript-sdk-replay.md#interrupting-the-second-call-before-private-commit)
  stopped after acceptance, before private commit. Both hosts observed
  the same second Call without resubmitting. Recovery issued one private
  exchange and a further reload issued none. The rebuilt package and
  application matched the new reports.
- The [operation replay](sdk-operation-coverage.md) checked six operations
  and 24 development proofs. Seven compiler agreement roots characterize the
  checked circuit, including the reverse implication. The pending lookup
  replay checks five additional propositions on an explicit interrupted
  transcript. Runtime checks establish the separate cancellation behavior.
- The [inspection ABI replay](sdk-operation-coverage.md#inspection-abi)
  matched all 262,144 Lean and generated TypeScript frames. A fresh kernel
  checked ten declarations. The focused replay reused the same compiled
  client for the constructor and reproduced the tagged deployment report.
  Native execution accepted 65,536 inspections and rejected the other
  196,608 combinations. Every prepared public transcript matched the
  permission, initial amount and spent flag from its generated records.
- The constructor comparison matched all 65,536 Lean and TypeScript frames.
  Both Rust builders produced the same [tagged deployment bytes](sdk-initializer-deployment.json)
  for three seeds. The [funded replay](sdk-initializer-finality.json) then
  settled all three deployments on a fresh ledger. Each included action
  matched its prepared bytes and installed the expected amount, unspent
  flag and inspect verifier.
- The [constructor argument trace](sdk-initializer-elaboration.json)
  covers source lookup, refused frames, both ledger writes and agreement
  with the selected canonical host argument. Seven statements passed
  fresh kernel replay. The trace adds supporting evidence only.
- The [inspection replay](sdk-operation-coverage.md#funded-inspection-after-deployment)
  settled a deployment and an inspect call for each seed. All three
  calls returned the initial amount and set the spent flag. The
  installed keys rejected 120 altered statements.
- The [generated inspection client](sdk-operation-coverage.md#generated-inspection-client)
  completed the same sequence on a separate disposable ledger. The client
  checked both refusals, the typed result and native snapshots at all three
  seeds. The test transport is specific to this fixture.
- The [private counter caller](portable-artifacts.md#generate-typescript-from-lean)
  exercised the qualified read and next-value callbacks. The compiler replay
  changed only the generator source digest relative to the call host
  edition, which was for Ledger 9 and is deleted. Fresh WitnessSource
  compiler outputs matched the previous files byte for byte. The comparison
  reused the earlier boundary and K7 statement evidence. Historical ledger
  runs and fixed-commit rebuilds retain their original editions.
- The [private counter replay](typed-witnesses.md#private-counter-recovery-on-ledger-10)
  used one Rust deployment and two calls. Recovered clients verified
  both K9 proofs and rejected all 62 altered statements. The wallet
  advanced from r1 to r3.
- The [installed counter replay](typed-witnesses.md#installed-counter-client-in-node-and-chrome)
  ran the same generated TypeScript client on two fresh ledgers. Node reopened
  its directory journal. Chrome used fresh workers with IndexedDB. Each host recovered
  two lost acknowledgements, committed once per call and repeated recovery
  without a second exchange.
- The [mutation record](big-bang-11-mutations.md) lists the rejected changes,
  test gaps and restoration checks.

The [registration replay](sdk-operation-coverage.md#scalarwitness-registration-and-translation-checks)
checked the selected claim against both source decoders, the compiled host
plan and six files. A separate validator exercised 24 program variants.
The full six-operation replay at `b3bbbc23` passed with the registration,
translation and callback checks. The run verified 24 scoped proofs and
reported 43 outstanding strict findings.
The current default view joins the conditional theorem to the executed
compiler check and the selected artifact hashes.

The [callback replay](sdk-operation-coverage.md#recorded-callbacks-and-sdk-fields)
used the compiled fixture from the interruption run. Six additional kernel
statements connect the recorded callbacks to the projected SDK fields and
the checked claim. The later Node process test ran separately on four new
local networks. The rebuild matched 32 inputs and 26 installed files.

Both [installed proof clients](typescript-sdk-replay.md#independent-callback-replies)
refused six independent reply sequences and then verified a valid claim.
The Rust test retried each refused cache read on the same session. Three
more kernel statements cover independent replies. The new Rust and Lean
checks passed separately from the full replay at `b3bbbc23`.

The [exhaustive deployment check](sdk-deployment-corpus.json) adds the
sixth fixture identity. Both builders and the Python encoder agreed on
65,536 actions under fixed test entropy. Two local replays produced
identical framed bytes. The funded evidence still covers three seeds.
The offline reviewer verified the retained reports against the existing
scalar replay and rejected crossed schemas, artifacts and stale reports.

The [constructor conformance check](sdk-operation-coverage.md#constructor-conformance)
adds one scoped ABI proof. Six new theorem roots passed fresh kernel replay.
Every generated constructor input initialized a Rust snapshot. Node read
all 65,536 native cell pairs through the generated client. The four
registered roles in each existing proof profile stay unchanged.

## Local checkpoints

| Revision | Scope |
| --- | --- |
| `e4a9f039` | Constructor wire comparison and compiler agreement |
| `a5172bfb` | Worker-owned transaction hosts and cancellation |
| `24ad5813` | Pending witness replay and tagged deployment actions |
| `84fe594c` | Four-ledger cancellation replay, reproducible package and audit records |
| `0f21bb17` | Checked deployment and Call recovery, one state transfer and four new ledger audits |
| `be673a22` | ScalarWitness source reconstruction and two successive journal exchanges |
| `7f63a11d` | Second call on four networks, durable checkpoints and twelve audited receipts |
| `8b4d0a0b` | Four kernel roots for the witness program body |
| `1101e4a0` | Second-call interruption before private commit in the Lean model |
| `772c1b7e` | Host fields and callbacks, eight roots and 256 binding calls |
| `ff87e3d1` | Call-only host and reload of a committed second Call |
| `7d13dd69` | Operation-specific coverage links for 17 supporting propositions |
| `8f54526b` | Second Call interrupted after durable acceptance on Node and Chrome |
| `205d4e19` | Registration gate and translation checks on 24 variants |
| `b3bbbc23` | Projected recorder events and the checked SDK callback frame |
| `a43e7cc9` | Independent cache and lookup replies in Lean, Rust, Node and Chrome |
| `b5129211` | Recovery in a second Node process and distinct ledger build checks |
| `5d19c022` | Inspection record semantics and exhaustive generated codec comparison |
| `31dd5ba0` | Native inspection replay for every generated state and permission |
| `4d494145` | Qualified provider names and generated private counter callbacks |
| `a2f47443` | Rust private counter recovery, proof checks and audited receipts |
| `b7c91713` | Installed SDK counter recovery on Node and Chrome |
| `70ee64d3` | Funded deployments at three pinned constructor addresses |
| `0345ff67` | Funded inspection calls and both local refusal cases |
| `f1b5fc62` | Seven constructor argument and host projection theorems |
| `03d98318` | Funded generated Node inspection and per-seed transcript checks |
| `8802a8e2` | Exact fixture deployment bytes for every UInt16 constructor argument |
| `82caed65` | Constructor ABI agreement and both native cells for all 65,536 seeds |
| `e75bd77a` | Inspection ABI agreement and native results and successors for all seeds |
| `f1f4591d` | Fixed constructor source reconstruction and 21 syntax controls |
| `5ca924e1` | Scalar witness callback, native transcript and total agreement |
| `4c7354d6` | Root Cell reads for validated schema 2 plans |
| `0980ec82` | Pair and caller ABI agreement |
| `194af7e7` | Scalar registration replay and constructor translation |
| `6aa2e53f` | Pair registration and caller route preservation |
| `9dc8f73c` | Retained ScalarWitness and ConstructorPreflight identity |
| `4f1861c3` | Three pair deployments with direct finalized cell checks |

The [constructor source check](sdk-operation-coverage.md#constructor-source-reconstruction)
passed 21 rejection controls and six fresh kernel checks separately from
the full replay. Both operation rows use the same fixture evidence.

The focused [inspection replay](sdk-operation-coverage.md#inspection-abi)
verified five kernel roots and all 65,536 native results and successors
through the generated client. The combined replay repeated these checks.

The [scalar ABI replay](sdk-operation-coverage.md#scalar-conformance)
checked 65,536 pairs through the generated SDK and Rust. Four kernel
roots cover the supplied callbacks, successful write and refusals.
Independent review exposed an unchecked seed after native preparation.
The new assertion compares every private transcript element. The full
focused rerun reproduced the result and state digest. Both the Rust
test and its cell reader are pinned. This adds one scoped development
proof and leaves all 24 release gates open.

## Review of six SDK source policies

The [agent reviews](sdk-operation-coverage.md#agent-reviews-of-the-development-policies)
bind the six policies to their proof profiles and 15 supporting file
references. Rechecking the combined replay reproduced the previous
coverage bytes. All 24 strict findings stay visible. The new check
runs in both the offline CLI and the live qualification reviewer.

## Scalar processor and host comparison

The [512 rows](sdk-operation-coverage.md#scalar-processor-comparison)
matched the Lean model, native Rust sessions and the installed WASM
witness under Node. Fresh compiler output passed with and without K7.
The upstream prover verified 16 successes and rejected 496 invalid
assignments during preprocessing. SDK preparation now requires the
WASM comparison. A newly prepared profile includes
`sdk-scalar-matrix.tsv`. Earlier profiles lack this file and fail the
new live check. Preserve historical reports with their original editions.

The local run used existing Lean imports and the previously installed
map edition for WASM. The prepared-copy check refused 23 changed inputs.
The 259 repository SDK checks and 21 TypeScript package Python checks
passed. No new funded or Linux result accompanies this comparison.

## Pair processor and host comparison

Both [pair operations](sdk-operation-coverage.md#pair-processor-comparison)
matched the 128 Lean cases on native Rust and the Node-hosted WASM witness.
Each K7 verifier accepted 32 proofs. The upstream prover rejected 96
invalid assignments per operation. The wrapper rechecked the installed archive and generated binding
identities. This comparison used local previews and required no ledger.

## Caller and inspect comparisons

The [standalone comparison](sdk-operation-coverage.md#caller-and-inspection-processor-comparison)
verified 72 caller proofs and six inspect proofs against the SDK archive
prepared for that run. The native checker and upstream K7 prover both rejected 18 inspect cases.
The installed clients handled all 96 input frames with synthetic transport
replies. See the [mutation results](big-bang-11-mutations.md#caller-and-inspection-processor-matrices).
These tests ran separately from the integrated development replay.

## Outstanding work

The strict policy reports 24 open gates covering policy review, processor
agreement, host behavior and deployment qualification. The
supporting proofs and development receipts give no release approval.
Run the [full replay](typescript-sdk-replay.md#run-the-check) after changing
the native driver, generated code or worker inputs. Keep each receipt set
with its original archive, application and worker digests.

The [abrupt Node restart](typescript-sdk-replay.md#terminating-the-node-writer)
passed on four fresh ledgers.
The Node process stopped after durable acceptance on the interrupted
schedule. Recovery issued one private exchange. The next reload issued
none. The comparison matched 32 build inputs and 26 installed files.

The [second-call restart](typescript-sdk-replay.md#second-call-across-node-processes)
now covers an orderly Node process exit and a fresh Chrome worker. On the
interrupted path each issued one private exchange and none on reload.
The [IndexedDB worker test](typescript-sdk-replay.md#terminating-a-journal-worker)
also covers abrupt termination after two durable writes using synthetic
records. A [funded Chrome replay](typescript-sdk-replay.md#terminating-a-funded-chrome-writer)
terminated the writer after durable uncertainty and the retry marker.
A new worker recovered the original transaction. The standalone
inventory includes 123 deployments and 279 receipts. The restored
suites passed 18 interruption tests and 27 SDK Python tests.
See the [mutation results](big-bang-11-mutations.md#funded-chrome-writer-interruption).

A [separate funded test](typescript-sdk-replay.md#recovering-after-chrome-main-process-termination)
killed the original Chrome main process after the retry marker committed.
The replacement recovered the same first call. The provider saw two
submissions before SIGKILL and only the follow-up after restart.
The process report adds a distinct deployment and three receipts,
bringing the combined inventory to 124 deployments and 282 receipts.
See the [mutation results](big-bang-11-mutations.md#chrome-main-process-interruption).
Wider operations and power loss still require evidence.

The [second-call replay](typescript-sdk-replay.md#chrome-restart-after-second-call-acceptance)
killed Chrome after durable Accepted and before the private exchange.
Recovery at head 11 preserved inclusion at block 10, advanced r1 to r2
once and made no submissions. The retained inventory now covers 125
deployments and 285 receipts. See the [mutation results](big-bang-11-mutations.md#accepted-second-call).

The [abrupt callee interruption](sdk-pair-deployment-replay.md#interrupting-the-callee-writer)
also passed on a separate Ledger 9 chain. Rust recovered after SIGKILL
between private journal sync and acknowledgement. The recovery and
interruption records have disjoint receipt identities. Only the callee
receives this evidence.

## Generated map lookups

The [PrivateClaim readback](typescript-sdk-replay.md#reading-a-spent-key)
used freshly compiled artifacts, native execution and two serialized
snapshots with synthetic receipt metadata. The separate
[map counter replay](typed-witnesses.md#recovering-a-map-on-two-hosts)
used a typed wallet witness and real receipts on two disposable ledgers.
Node and Chrome checked three keys after each recovery. The K8 map
fixture has no release credit. The older K7 counter receipts retain
their original driver hashes.

The edition of that date changed the generator, TypeScript binding and
transaction host source digests, plus the scalar readback identity. The
edition before it kept the earlier client identity. Both editions referred
to the same six ScalarWitness artifacts and proof declarations. Both were
for Ledger 9 and are deleted.

The Lean kernel accepted six [map source theorems](../../proofs/SDKMapCounter.lean).
They cover writes to keys 1 and 2, preservation of other entries,
the count update and rejection of a stale retry. The
[source replay](../../scripts/proofs/SDKMapCounter.lean) also checked
replacement, malformed and missing maps, bad witness replies and a stored
false versus an absent entry. Native encoding and ledger finality have
separate execution tests outside these theorems.

The native refusal suite now rejects schema 2 shared bindings relabeled
as schema 1. The generated PrivateClaim replay passed after the fix.
The [scalar success proof](../../proofs/SDKScalarSuccessfulReplay.lean)
at `b188c260` passed a separate kernel check and 12 replay cases.
The combined run had already passed the callback stage when this
additional check joined the script.

After the schema downgrade fix, the installed and journal checks passed. Node recovered at heights 8 and 11 after deployment
at 5. Chrome recovered at 7 and 10 after deployment at 4. The retained
map report belongs to this rebuilt archive. All 12 counter checks passed.

The [map edition scalar replay](typescript-sdk-replay.md#scalar-recovery-with-the-map-capable-archive)
used the previously checked scalar profile with coverage regenerated
against current sources. All four fresh development ledgers passed.
A second build under a different file creation mask reproduced the
archive and matched all 32 build inputs and 26 installed files.
The historical termination record keeps its original edition and archive.

The native companion added two fresh ledgers. Its record was of Ledger 9
and is deleted. Rust and C++ used the same receipt auditor as the SDK.
At the map checkpoint the inventory covered 110 deployments and 244 receipts.
The independent comparison rejected 20 altered inputs. The map checkpoint predates
the hosted run above. All 24 strict release checks remain open.

## Two private writers

The [store checks](sdk-pair-deployment-replay.md#two-private-writers-in-the-development-store)
show how two journals with the same transaction ID recover independently.
A stale second writer receives a durable conflict. The first write stays
committed. The tests supply acceptance on a single-action fixture.
The original funded two-action replay exercised only the callee writer.

The native ComposedPair API in abf0b93b binds two attempts to one
transaction and requires a fresh full observation before private writes.
All 14 composition tests passed, including recovery after interruption
between durable rejection records.

The [separate funded replay](sdk-pair-deployment-replay.md#replay-one-funded-call-with-two-private-writers)
links the private caller to the claim. The [public record](sdk-private-pair-finality.json)
records Ledger 10 deployments at heights 4 and 7 and a call at height 10. Three fresh
processes verified a lost caller reply, recovery of both commits and
a terminal read with zero exchanges. This schedule injects a store
error after sync. A [second transaction](sdk-private-pair-interruption.json)
verified SIGKILL after the caller sync and before its reply. Both
commits recovered and terminal replay issued zero exchanges. The fixture adds no registry entry or release credit.
Earlier SDK archive checks keep their original build identities.


## Contract maintenance boundary

The [Rust client](../../runtime/src/witness_execution.rs) supports installation,
authority rotation, verifier replacement and circuit IR insertion and removal.
A [funded K6 sequence](staged-verifier-upgrade.md) used the explicit
[staged call API](../../runtime/src/proof/staged_calls.rs). The predecessor
wrote 14. Replacement preserved 14 at the same address. The successor
wrote 15 and the final lock preserved 15. An independent Ledger WASM
decoder checked all five [states](sdk-staged-upgrade.json).

The native in-memory tests recovered the call binding on both revisions.
A separate branch of the test rotated the signer after the successor
call. The retired owner failed to lock and the new owner succeeded.
The [earlier rotation run](second-authority-rotation.md) covers two handoffs.
See the [mutation results](big-bang-11-mutations.md#staged-verifier-upgrade).

The [capability register](../compatibility/compact-feature-matrix.json)
classifies `C-SDK-MAINTENANCE` as a subset. The test uses compatible
schemas, one mutable scalar, a single signer and one staged replacement.
No migration, interrupted maintenance submission or TypeScript maintenance
entry point was exercised. The offline Linux workflow regression group
passed locally (74 Node and 145 Python tests). The [next batch](big-bang-12-handoff.md#prepared-maintenance-submission)
adds interrupted maintenance submission and Node recovery.

## Named result build comparison

Both PairCallArguments modes [reproduced the named-result build](typescript-sdk-replay.md#reproduce-the-named-result-clients)
including the generated browser adapter. The previous working directory
changed source labels. The runner now rejects mismatches before ledger
startup. The four previously audited calls used the same SDK archive.
See the [seven mutation checks](big-bang-11-mutations.md#named-result-preflight).
