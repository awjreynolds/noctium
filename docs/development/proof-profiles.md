# Shared proof profile reports

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.
Steps that run a ZKIR 3.2 tool or checker do not accept current output.

The [public mint summary](mint-proof.md#save-and-review-a-public-mint-report)
uses a separate schema, `noctium-mint-assurance-v1`. Its replay evidence
supports bounded claims. A shared proof profile also requires declaration
exports, proposition identities and axiom provenance for each role.

`scripts/proofs/proof-profile-v1.py` defines a deterministic JSON and Markdown
report contract for checked proof roles. Each report binds one operation and
target profile to an exact set of roles. A role records its obligation,
policy, proof declaration, proposition, normalized proposition, kernel axioms,
and provenance. Provenance includes source, model, proof-export, target-profile,
and emitted artifact SHA-256 identities. Roles can carry separately expected
model and proof-export pins while sharing the same source and artifact pins.
Profiles that omit those role-specific expectations keep the original shared
provenance check.

The validator rejects missing, duplicate, unexpected, or crossed roles. It
checks every role's axiom list against the assumption list and checks that each
role provenance repeats the exact operation, profile, role identity, source,
model, proof-export, and artifact identities. Missing gates require a repair
action. JSON and Markdown render from the same validated in-memory report.
Outputs contain no timestamps or temporary paths.

In these reports, source means the typed program after elaboration. No general theorem
relates it to the text. Some fixed fixtures are also compared with their parsed text, such
as [PrivateClaim and BoundedScalars](../../proofs/FoundationSourceBridge.lean) and
[ScalarWitness](sdk-operation-coverage.md#scalarwitness-source-and-successive-calls).

## ConfidentialToken.mint kernel replay

The mint profile checks four statements. Each statement definition serves
as its own policy. The exported propositions include the premises below.

| Role | Starting evidence | Result |
| --- | --- | --- |
| Source | Successful entrypoint execution | Source mint postconditions |
| Credit | Encrypted balance, key and group model | Recipient credit equals the supply increase |
| Processor | Checked artifact, admitted typed execution and ledger reads | Source execution and recipient credit |
| Packed | Decoded artifact, tagged execution, bounded initial memory, oracle laws and account, caller and preview premises | Checked public statement and atomic caller and mint transition |

The [packed theorem](mint-proof.md#one-accepted-processor-run) uses a Lean
model of VM execution. The kernel checks its proof under the listed
premises. The [coordinate controls](mint-proof.md#coordinate-admission) compare
the native VM with the model on 14 coordinate pairs. On ZKIR 4.0.0-rc.2, both
accept the three valid points and refuse the 11 wrong pairs. Agreement with the Rust VM for all inputs is not
proved.

From the repository root, use Python 3.11 or newer and the pinned Lean toolchain.
The local statement export for this revision has SHA-256
`294ff25bb3eae2e4e5ee5a67525e37669f8622bc57d2e754ea4b48d35c40499c`.
Reviewers should inspect the model independently before accepting a pin.
To produce the model for review, use a new file. The export is about 62 MiB.

```bash
export NOCTIUM_PROOF_JOBS=4
bash scripts/proofs/replay-mint-proof-profile.sh --export-model build/experiments/mint-model.ndjson
```

Supply the approved digest separately as `trusted_sha256`. The replay rebuilds
the model, checks its digest, exports the four proofs and compares
each theorem type with the corresponding model definition in a fresh kernel.
The checker walks each proof's dependency closure for axioms. It also checks
fresh compiler output and the artifact substitution controls.

```bash
bash scripts/proofs/replay-mint-proof-profile.sh --trusted-model-sha256 "$trusted_sha256" build/experiments/mint-kernel-profile
python3 -B scripts/proofs/verify-proof-profile.py --operation OpenZeppelinPort.ConfidentialToken.mint --report-dir build/experiments/mint-kernel-profile --check-record
```

Only the JSON and Markdown reports persist after a replay. Remove the optional
model export after review. The offline check compares report bytes, source and
target identities. The runtime and independent review gates stay open.
Use the [funded replay](mint-proof.md#save-and-review-a-public-mint-report)
for ledger evidence.

To run small rejection checks after the build, source
`scripts/noctium-dev-env.sh` and run
`lake env python3 -B scripts/proofs/test-mint-proof-profile.py`.

## Generate reports

Run these commands from the repository root in bash or zsh. Each sources the
shared local toolchain and build-cache settings before running the report.

For BoundedScalars, run the fresh source and operation replay report:

```sh
source scripts/noctium-dev-env.sh
python3 scripts/proofs/report-bounded-scalars.py \
  --output-dir build/experiments/bounded-scalars-report
```

The directory contains the existing detailed `report.json` and `report.md`,
plus `proof-profile.json` and `proof-profile.md` from the shared contract.

For PrivateClaim, request the shared profile alongside the fresh source audit:

```sh
source scripts/noctium-dev-env.sh
python3 scripts/proofs/check-private-claim-audit.py --report \
  --proof-profile-output-dir build/experiments/private-claim-proof-profile
```

The command still prints its source audit JSON. The directory contains the
shared `proof-profile.json` and `proof-profile.md` pair. Both output commands
require an empty destination and write local generated evidence only.

## Review saved reports offline

Use a trusted checkout. The verifier pins the exact JSON and Markdown bytes
for each operation before reading claims. It checks both renderings, the target
profile, listed Lean sources, the PrivateClaim model pin and the BoundedScalars
receipt where referenced. A changed report needs fresh replay and independent
review before updating the pins. Never take replacement hashes from a submitted
report alone.

```sh
private=build/experiments/private-claim-proof-profile
bounded=build/experiments/bounded-scalars-report
python3 -B scripts/proofs/verify-proof-profile.py --operation PrivateClaim.claim \
  --report-dir "$private" --check-record
python3 -B scripts/proofs/verify-proof-profile.py --operation BoundedScalars.apply \
  --report-dir "$bounded" --require-gate source-functional --require-gate source-privacy
python3 -B tests/check-retained-proof-profiles.py --private "$private" --bounded "$bounded"
```

Choose one mode. `--check-record` accepts a matching record with disclosed
gaps. Repeat `--require-gate` to require specific checks. `--require-all`
requires every listed gate and currently fails for both operations. Exit 1
lists unmet requirements and repairs. Exit 2 signals invalid input or drift.
The JSON output names the proof declarations and propositions. Offline review
does not run Lean, rebuild artifacts, inspect a live ledger or approve release.

### Check both Foundation operations together

The [optional BoundedScalars completeness replay](bounded-scalars-completeness.md)
checks the decoded execution model. All 18 strict requirements stay open.

Using the same directories, run the local policy check from the repository root.

```sh
python3 -B scripts/proofs/review-foundation-records.py --policy source-v1 \
  --record "PrivateClaim.claim=$private" --record "BoundedScalars.apply=$bounded" \
  --private-claim-ledger-record docs/development/private-claim-ledger-review-2026-12-18.json \
  --private-claim-ledger-sha256 b58c2af9cf4bdd98d340fafbbb4b1e4afc4eb84393f2580335b6a399c348b3bc
```

The [PrivateClaim ledger review](private-claim-ledger-review-2026-12-18.json)
adds exact-byte preservation and eligible completeness to the two open
native roles. Both reviewers check the approved policy, source, observer,
proof exports, target and ledger files. The fresh replay also compares the
raw source report digest. The retained source profiles omit those raw bytes.
Both native theorems assume [HashAgreement](../../Noctium/Verification/NativeRelation.lean).
The source context must use the native field modulus and agree with the
modeled Poseidon2 hash on every scalar triple. Each report links this
premise to the theorem and the corresponding ledger review field.
The axiom list covers the combined artifact audit. Production execution
correspondence and all 18 strict requirements stay open. Omit both ledger
options for a source-only review.

`source-v1` requires the exact operation set, registered functional and privacy
declarations, policy identities, target, and checked source and artifact gates.
Both audit drivers read the fresh ledger manifest before matching the
compiler inventory with the Lean registrations. Each admits one selected
entrypoint. An unexpected constructor, alias, auxiliary plan or artifact
fails the check. Each registration must name the selected proof and policy.
Privacy covers the successful source executions specified in each report.
Missing, repeated, extra or crossed records fail. Output follows the pinned
Foundation order regardless of argument order.

Run `bash scripts/proofs/replay-foundation-supplement.sh` to check the
[32 additional propositions](foundation-supplement.json) in a fresh kernel.
Six cover [PrivateClaim Impact lowering](private-claim-native-state-proofs.md#production-impact-lowering).
Seven cover [BoundedScalars inputs](bounded-scalars-policy.md#sorted-inputs-and-the-prior-cell).
Six cover [raw configuration bytes](bounded-scalars-policy.md#from-raw-configuration-bytes-to-a-source-call),
including escaped duplicate names and a well-formed but incorrect sum.
Four cover [replay after intervening claims](private-claim-proofs.md#replay-after-intervening-claims).
Nine cover [linked VM executions](private-claim-native-state-proofs.md#linked-claim-executions).
The script compiles both contracts, checks the emitted plans and
relations, runs two linked claims and generates 27 parsed scalar cases and 16 raw
configurations. The [Rust replay](../../tests/scalars/replay-bounded-scalars.sh)
checks both sets against the runtime.
The export pins bind the exact statements, proof dependencies and allowed
axioms. The offline reviewer checks the retained report digest and groups
the statements by operation in `supportingChannels`. The Markdown view
shows the same statements, axioms and limits. The seven input map statements
start after parsing. The six raw configuration statements use Lean’s
ASCII parser and a synthetic initial cell. Agreement with the Rust parser
is limited to the exercised fixtures. The nine VM history statements assume
matched native steps. None of the 32 statements changes a gate decision.
Only the separate replay rebuilds this evidence.

The [source syntax replay](../../scripts/proofs/replay-foundation-syntax.sh)
uses a parser check which leaves both fixtures’ Noctium commands unevaluated.
A separate elaboration step supplies the typed contracts for comparison.
The parser check compares
the ordered inputs, expressions, state fields and effects with two
[handwritten programs](../../scripts/proofs/FoundationSourceSyntax.lean).
Six changes exercise reordered declarations, unsupported forms and
trailing commands. The [typed comparison](../../proofs/FoundationSourceBridge.lean)
interprets these two programs and proves equality with the imported typed
contracts after erasing source locations. An empty Lean kernel replays both
[equalities](foundation-source-bridge.json) from pinned exports. The
standard library export includes `String.toList` for literal comparisons.
The checker compares the reconstructed propositions and transitive axioms
with the retained report. Both proofs use only `propext`. This comparison
trusts Lean’s parser and covers only these two fixtures. The replay also
rejects a model in place of a proof, an unrelated operation mode and a
proof export missing the required string conversion definition.

The offline review attaches each syntax equality to the corresponding
open elaboration role in JSON and Markdown. The record digest covers both
propositions and their axiom lists. The review rejects a swapped or edited
statement and a missing axiom. These checks leave all 18 strict requirements
open.

The [execution replay](foundation-source-execution.json) checks five
[theorems](../../proofs/FoundationSourceExecution.lean) for these two fixtures.
For arbitrary environments and initial ledger states, each named entrypoint
matches its typed implementation under the stated context assumptions.
The decision proofs use canonical inputs and the specified initial states.
A missing entrypoint returns `none`. A selected call which refuses returns
`some none`. Four incorrect name combinations fail selection.

Both review formats include the execution, decision and name checks for
each operation. These proofs cover neither general argument decoding nor
the full compiler frontend. The strict requirements stay open.

The manual Foundation workflow runs both policies on freshly generated
inputs. A fresh kernel replays the [four PrivateClaim declarations](private-claim-elaboration.json)
and [five BoundedScalars declarations](bounded-scalars-elaboration.json).
The workflow compares each result byte for byte with its retained record.
Both review modes print theorem statements and axioms under the open
elaboration role. The proofs start from typed declarations after parsing.

The workflow compares the aggregate JSON and text, then checks the JSON and
Markdown for each operation against the reviewed bytes. An independent
BoundedScalars replay supplies the operation proofs. The workflow compares
all 18 strict diagnostics in order before returning the selected policy's
status.

Use `--policy strict-v1` for a full review. The fresh and retained commands
share one ordered list of Foundation roles and repairs. Each operation has
five missing roles and four broader requirements. The JSON field
`records[].unmet` lists those nine gaps per operation. The separate
`records[].unmetGates` lists five open gates for PrivateClaim and four for
BoundedScalars. Some cover the same obligations. Each open gate still blocks
strict approval. This policy excludes constructors, generic operations,
generated operations and aliases.

The offline verifier also knows the separate mint profile. Its presence
does not change the two required Foundation records. Submitting a third
record, including a valid mint report, fails the Foundation review. A
missing reviewed pin for either required operation also fails.

Add `--format markdown` to either policy command to read the checked
propositions, assumptions, observer, exclusions and remaining requirements.
The JSON output includes each full verified record under `records[].evidence`.
Both views use the same policy result. Exit status 0 means the selected
policy passed, 1 means required evidence is missing and 2 means the
inputs failed validation. Use the strict policy for a release check.

To exercise both policies against the two freshly generated reports, run

```sh
python3 -B tests/check-retained-proof-profiles.py --private "$private" --bounded "$bounded"
```

Add `--fresh-strict-stderr PATH` to compare the ordered diagnostics and
repairs against standard error from a fresh strict replay. The checker
accepts surrounding build logs and requires all 18 diagnostics.

### Apply the policy during fresh compilation

The [source replay](../../scripts/proofs/replay-foundation-source-profile.sh)
checks both kernel exports and fresh ledger artifacts. The default source
workflow requires the pinned source and artifact evidence. To require every
assurance role and Foundation prerequisite in CI, run

```sh
bash scripts/proofs/replay-foundation-source-profile.sh strict-v1
```

The [manual CI workflow](../../.github/workflows/foundation-source-evidence.yml)
offers the same two policies. Choose strict-v1 for full review. Runs for
different policies do not cancel each other. Both run the profile rejection
tests. During replay the private-claim audit also checks the
[disabled policy](../../tests/PrivateClaimReachability.lean) against the
freshly built claim. Its progress condition holds vacuously, but the
functional obligation requires an enabled invocation. The baseline shows a
successful invocation followed by rejection on reuse.

Both manual policies also test the exact proof exports. The
[comparison check](../../scripts/proofs/CheckPrivateClaimWeakened.lean)
requires Lean to finish comparing a theorem of True with the registered
functional obligation and return false. A kernel error fails the test.
A second candidate uses a forbidden axiom. The audit must reject the
specific axiom before emitting the normal source report.

The source report still describes the checked evidence when strict review
fails. Treat every nonzero status as a failed gate. Each outstanding role
names the operation, policy, target and repair. The current two operations
each lack five assurance roles and four broader requirements. These overlap.
A source proof does not establish the native operation or deployment.

### Check the generated SDK inventory

[The binding workflow](../../tests/typescript-bindings.sh) checks a separate
identity profile for WitnessSource and ConstructorPreflight. A
[Lean reader](../../scripts/proofs/SDKOperationRegistry.lean) visits the
selected contracts directly. The [manifest checker](../../scripts/proofs/check-sdk-operation-registry.py)
compares all five entrypoints and the explicit constructor against the
declarations. It checks the constructor initializers against the Impact
plan, then binds each callable operation to its own circuit file, plan and
ABI 1 TypeScript module. PairWitness.claim and PairCallArguments.claim
share a source witness declaration. Their emitted circuits and bindings differ.

The Lean reader also proves the exact ConstructorPreflight initializer
expressions for any evaluation context with modulus above 65535. The
amount expression returns the supplied seed from 0 through 65535 and
rejects larger natural numbers. The spent expression returns false.
The generated TypeScript test checks the decimal wire format and round
trip for all 65,536 seeds, plus invalid inputs. These checks cover Lean
expression evaluation and the SDK codec. Native deployment and ledger
state transitions fall outside this proof.

The report pin covers the source, manifest, target and emitted files for
both fixtures. The workflow checks missing or extra entries, a wrong Lean
declaration, changed circuit, omitted constructor, changed initialization,
invalid ABI and crossed bindings. The identity profile adds no proof roles
to Foundation and grants no SDK release approval.

## Eligibility registry in a two-contract build

Run the [author exercise](proof-registration.md#author-exercise-with-the-eligibility-registry)
to check the functional and privacy roles against the real source.
To inspect the model digest or render the selected operation's report,
run one of these commands.

```sh
bash scripts/proofs/replay-eligibility-workbench.sh --model-digest
bash scripts/proofs/replay-eligibility-workbench.sh --profile "$MODEL_SHA256"
bash scripts/proofs/replay-eligibility-workbench.sh --markdown "$MODEL_SHA256"
```

The first command prints a candidate digest. For a trusted review, supply
a digest from an independently approved model export. Recomputing a digest
and passing the value straight back checks consistency only. The two report
commands export both roles from fresh source modules, replay the exports,
and join the Lean coverage rows to both emitted entrypoints. The
`source-entrypoint-inventory` gate checks registry registrations and records
both vault source roles as missing in this report. The replay compares both
contracts’ emitted plans and circuits with the [escrow receipt](eligibility-escrow-funded-receipt.json).
The `funded-receipt-reference` gate pins the complete saved receipt by SHA-256.
The report lists the historical compiler revision, height and statement sizes.
Related evidence includes the two recorded statement digests and the fresh
vault artifact digests. A new receipt requires review and a new pin.
This offline comparison neither replays the proofs nor checks finality.
Each command removes the temporary exports and artifacts on exit. Redirect
stdout to retain the JSON or Markdown.

The 16 December local replay used model SHA-256
`36890c6d154dfaee3a5afdc4543b802b6c1bed8a003a201a9572c4b2e7509a3b`.
The report covers `EligibilityRegistry.authorize` only. The
`registry-preservation` check compiles the [operation proof](../../proofs/EligibilityRegistryOperation.lean)
and compares both fresh files with the selected lowering and independent
decoders. This local check is separate from the two exported source roles.
Independent model and policy review, equivalence with Rust execution,
host behavior, deployment identity and whole-compiler preservation are open.
The source privacy result
excludes failures. The vault artifact match gives no source proof for `EscrowVault.release`.
The [joined authorization and payout proof](eligibility-escrow.md#joined-authorization-and-payout)
runs separately in the composition replay.

## Pinned proof exports

A replay compares the SHA-256 digest of each Lean export with a pinned value. A change in the
compiler or in a shared proof module can change an export, so its pin becomes stale. Pull requests
do not run the replays. The Foundation source evidence workflow runs each of them once a week.
[proof-export-pins.json](../compatibility/proof-export-pins.json) lists every pinned export with the
replay that rebuilds it.

```bash
python3 -B scripts/proofs/check-export-pins.py
python3 -B scripts/proofs/check-export-pins.py --rebuild
python3 -B scripts/proofs/check-export-pins.py --rebuild linked-escrow corpus
```

The first command needs no Lean and takes about 3 seconds. It fails for a new pin that is not in the
list, for a copy of a pin with an old value and for a replay without a scheduled run. It cannot find
a stale pin. `--rebuild` runs every replay in the list, or only the named ones, and continues after
a failure. A replay stops at its first stale pin, so run it again after you correct one.
`sdk-operations` needs the [three inputs](sdk-operation-coverage.md#reproduce-the-review) in the environment.

## Scope and limits

The BoundedScalars profile includes the freshly replayed source functional and
privacy propositions, plus the generic relation soundness and completeness
propositions. Lean prints each operation proposition and its own axiom closure
during the fresh checker run. The checker pins the exact operation model and
proof-export digests, then verifies the exported wrappers against the named
roles. This only checks those generic relation roles. It does not establish
that native ZKIR or Impact execution preserves the source operation.

The profile marks native semantic preservation, Rust host and ABI behavior,
finalized ledger identity, and whole-compiler preservation as missing. Each
gate names the evidence needed for that specific operation. PrivateClaim also
marks independent review of its policy and public observer as missing.

Kernel axioms report the exact dependencies from fresh Lean output. A pinned
model digest establishes which declarations the replay checked. It does not
establish that the business policy or admitted preconditions received
independent review. Privacy remains limited to successful source outcomes
under the recorded precondition and observer. No host, proving, native, or
ledger claim follows from this report.

These scripts run locally. This increment does not add a GitHub Actions job or
change CI.

## Verified BoundedScalars snapshot

On 17 December 2026 we replayed the reviewed baseline at `ada1574c` and
the Lean model at `c1bfd3f5`. All four files matched byte for byte after
replacing only the operation model and wrapper export digests. The model
adds a bounded parser and an assertion update helper. The constructor JSON
panic location also moved. The remaining differences concern generated
binder names and reducibility hints. The audit runs
[`BoundedScalarsModelReview.lean`](../../proofs/BoundedScalarsModelReview.lean)
to check the original byte limit and assertion updates starting from an
empty list. The equivalence excludes arbitrary duplicate initial lists.

On 24 December 2026 a fresh replay changed only the operation model and
wrapper export digests again. Putting the two old digests back gives the old
four files byte for byte. The compiler's coin list fix changed five definitions
in the exported model and added two. None of them is a statement of this profile.

The shared profile contains four
roles. Each role has the exact axiom closure `[propext, Classical.choice,
Quot.sound]`.

| Role | Proof declaration | Proposition SHA-256 | Model SHA-256 | Proof-export SHA-256 |
| --- | --- | --- | --- | --- |
| `functional` | `Noctium.BoundedScalarsVerification.functional` | `686224e5e672bdeca2008ea8f9a4cb77889362d2419d41e76ed8a4766ab6ec5f` | `10a314b3bfe7b40e457da6c1af8265ff3576e911c9df0c88aae14d794ec4ee3b` | `3ce0f9df162c81358e2d0ae7ad629c701b4616796ddd08a575806831531cd1b7` |
| `privacy` | `Noctium.BoundedScalarsVerification.privacy` | `eae82866076eb4e52f13c35e1fdb2a5fa46ba5f93a3b557a353eab34b00a3577` | `10a314b3bfe7b40e457da6c1af8265ff3576e911c9df0c88aae14d794ec4ee3b` | `3ce0f9df162c81358e2d0ae7ad629c701b4616796ddd08a575806831531cd1b7` |
| `operation-soundness` | `BoundedScalarsAuditFixtures.soundness` | `67bbe7bf82db68f8de397a53973da534ac9a432dbb2f73c6ec83c7e296810d9f` | `0bee924d658619770bd183fcec14dfdf86a70f6da2e42feec63935484091fa7f` | `50e15f58ea8cf0bdbaf0cec48c5504fde94c258b24613962dc5b2012ec17d6ef` |
| `operation-completeness` | `BoundedScalarsAuditFixtures.completeness` | `db19ca98f354ebea7f3c3079a2bb78a3260ce9366bf12e044b9c84f62e6819f3` | `0bee924d658619770bd183fcec14dfdf86a70f6da2e42feec63935484091fa7f` | `50e15f58ea8cf0bdbaf0cec48c5504fde94c258b24613962dc5b2012ec17d6ef` |

The operation rows name the audited wrapper declarations. Each wrapper has the
original theorem's type and a proof term referring to that theorem. The
proposition hashes come from fresh inspection of the original soundness and
completeness declarations.

The run checked source-functional, source-privacy, the named operation roles,
and artifact identity. The `funded-receipt-reference` check compares the
fresh manifest, Impact plan and ZKIR with the [pinned receipt](bounded-scalars-funded-receipt.json).
Only the two operation roles include the receipt, bundle, K7 parameter and
verifier-key digests as related evidence. The source roles carry no receipt
dependency.

The [development chain run](bounded-scalars-finality.md) rejected 509 before
submission and finalized 510 at block 8. The report does not repeat the
network audit. Native semantic preservation, host ABI, finalized ledger
identity and whole-compiler preservation remain open in this profile.

The four output files have the following SHA-256 digests.

| Output | SHA-256 |
| --- | --- |
| `report.json` | `7ef6d0f1fe8dba3d0899aa3a90faad791965fea6d3a46ee014f05e7d994bb571` |
| `report.md` | `fbfae9fa71ed378ae84219b0151de60b6ac4f5724d7a4847ee1d2155983b1c33` |
| `proof-profile.json` | `3200a21051f29d6861d3d1922e6ad5874a2f63830f1da29fee9b7672d6f41bcf` |
| `proof-profile.md` | `63159d30158fd54794e2d71793bcf53a836f8e1db8086d820629953bb5267c68` |

On 16 December 2026 the sequential replay took about 448 seconds. The
parallel replay took 210 seconds on the same 48 GiB Mac. All four files
matched byte for byte. The second run also benefited from a warm build
cache, so the difference includes both effects.

The report driver builds shared Lean dependencies first. It runs the source
and operation checkers in separate workspaces and checks two rejection
cases at a time. Both readers finish before the next pair reuses the
scratch export. Add `--serial` to the report command to run one checker at
a time on a machine with less memory.

## ScalarWitness.claim development profile

Run from the repository root with the pinned Lean toolchain and Python 3.11
or later, with the [three inputs](sdk-operation-coverage.md#reproduce-the-review). Choose a new output directory.

```sh
bash scripts/proofs/replay-sdk-scalar.sh build/experiments/scalar-audit
```

The command stops at once if the source part of the
[ScalarWitness review](sdk-operation-coverage.md#the-two-parts-of-the-scalarwitness-review) is not
signed. Add `--first-pass` to make the report that a reviewer reads. That pass ends with an error.

The command compiles [WitnessSource](../../tests/WitnessSource.lean) and
checks the generated SDK inventory, the 30 decoded ZKIR instructions and the
five Impact operations. It rebuilds the proof modules and exports declaration
data. Two fresh Lean kernels replay the proofs against separate model pins.
The command rejects exchanged source roles. The [privacy test](../../tests/check-sdk-scalar-privacy-vacuity.sh)
substitutes a theorem allowing every release and requires the kernel audit to
reject the substitution with `wrong_obligation: privacy`. The replay rechecks
source and artifact hashes before writing proof-profile.json and proof-profile.md.
The same directory holds sdk-registry.json. The [SDK coverage report](sdk-operation-coverage.md)
checks all six operations against this registry. The table below describes ScalarWitness.claim.
The pair-witness and pair-arguments subdirectories hold independent reports. The Foundation release check
evaluates a separate set of operations.

| Role | What the kernel checks |
| --- | --- |
| [Functional](../../proofs/SDKScalarVerification.lean) | For any UInt8 seed, expected value, prior total and five UInt8 callback replies, success requires all three cache replies to equal one and both lookups to equal expected. These replies suffice. The source result and total equal expected. |
| [Privacy](../../proofs/SDKScalarPolicy.lean) | Successful source calls with identical public input, starting ledger and context have equal outputs and final ledgers. The private seed and replies need no equality premise. |
| [Native soundness](../../proofs/SDKScalarOperation.lean) | For the admitted UInt8 fields, a satisfying assignment and accepted plan imply the corresponding source execution. The public operand and proposed write both equal expected. The modeled machine reaches the specified successor. |
| [Native completeness](../../proofs/SDKScalarBridge.lean) | Each successful admitted source execution yields a satisfying assignment and an accepted plan for the same six private fields, public expected value and encoded prior total. |

The [source model](../../proofs/SDKScalarPolicy.lean) selects entrypoint zero
of TypedWitness.ScalarWitness. The export includes both name projections so
the kernel identifies the contract and entrypoint. The checker rejects an
unresolved subject. The two model SHA-256 values are development pins.
The program needs a new development review on Ledger 10. The source part of the
[review](sdk-scalar-policy-review.json) records the exact scope: the report, the operation, the
models and the nine named source files. A changed subject or broader observer requires another review.
The review describes the development specification only. The release policy gate stays open.

The [caller observer](../../proofs/SDKScalarObserver.lean) separately models
a failure as absence of a result. For equal public inputs, this observer
agrees exactly when callback validity agrees. Changing the second lookup
from 14 to 13 changes the success signal at the same seed. This excludes
an unconditional claim about failed calls. The observer proof runs during
compilation and has its own axiom check outside the four exported roles.

The [native model](../../proofs/SDKScalarImpact.lean) uses one byte cell and
the checked ordered schedule. It assumes the JSON reader and decoder match
the intended Midnight interpretation. The report leaves independent policy
review, upstream synthesis and processor correspondence, provider traffic,
storage, timing, proof metadata and deployed identity open. The Foundation
strict policy still runs separately.

To review a saved report without Lean or a running chain, use the same
directory for both commands.

```sh
python3 -B sdk/typescript/test/check-scalar-profile.py build/experiments/scalar-audit
python3 -B scripts/proofs/verify-proof-profile.py --operation TypedWitness.ScalarWitness.claim \
  --report-dir build/experiments/scalar-audit --require-all
```

The first command checks both report files, local sources, the target and the source part of
the review. The second requires all gates and exits 1 for policy review, processor, host and
deployment. The Foundation registry still contains only PrivateClaim.claim
and BoundedScalars.apply.

### Scalar provider and staged-write observations

The same replay compiles a [closed Lean model](../../proofs/SDKScalarControl.lean)
for the generated control program. The [artifact check](../../scripts/proofs/SDKScalarControl.lean)
compares the embedded binding bytes with the witness file and its decoded
relation with the ZKIR file. It rejects seven changes to stages, assertions,
routes and lookup arguments. This supplemental check has a separate axiom
scan. The four exported proof roles above do not include host execution.

The private provider sees three reads of `cache/last` and two lookups with
the private seed. Public request metadata includes parameter names and
types. For successful runs the private request traces agree exactly when
the seeds agree. The final staged writes agree exactly when the public
expected values agree. A mismatched read leaves its request pending and
retains the staged one. A failed lookup assertion after all five replies
drops the invocation writes. With valid replies the second stage replaces
one with the result. The model proves completion agrees with acceptance in
the decoded native model under its stated operand and successor conditions.

Run the focused [Rust host cases](../../runtime/tests/witness_host.rs) with

```sh
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --test witness_host scalar
```

The case checks each pending retry, the separation of argument
schemas from private values and a repeated success notification after the
last write. The case invokes the host directly. The localnet replay
separately exercises the full application. Neither proves the Rust
interpreter equivalent to Lean for every input.


## PairWitness.claim development profile

The [SDK replay](../../scripts/proofs/replay-sdk-scalar.sh) emits a separate
report under `pair-witness/`. The [policy](../../proofs/SDKPairWitnessPolicy.lean)
selects entrypoint zero of TypedWitness.PairWitness. The private request
and the provider reply each carry an amount and a flag. Their values vary
independently.

The [source proof](../../proofs/SDKPairWitnessVerification.lean) establishes
success exactly when the reply amount equals the public expected value and
the reply flag is true. The result discloses this pair. The total becomes
the expected value. Successful calls with equal public inputs, starting
ledger and context agree on the disclosed result and final ledger. A failed
call reveals a different outcome. The provider sees the request.

The [native bridge](../../proofs/SDKPairWitnessBridge.lean) uses typed
private fields, any field value for the two plan operands and one prior
UInt8 cell. An operand of 256 or more is never accepted. The checker
regenerates the production circuit and Impact plan, compares the exact
bytes and checks all 36 instructions and five operations. The source result
has two fields. The native call commits no arguments or return values.
PairCallArguments uses the same witness circuit declaration with different
call arguments and returns. Its [separate evidence](#paircallargumentsclaim-development-profile) covers those differences.

A [fresh kernel](../../scripts/proofs/AuditSDKPair.lean) checks soundness
and completeness against independently measured model declarations. Each
role rejects the opposite theorem and a source-only theorem. The native
claim assumes the decoded model agrees with Midnight. Processor agreement,
policy approval, host behavior and deployment remain separate checks.

### PairWitness input bounds and host checks

The [source evaluator proof](../../proofs/SDKPairWitnessElaboration.lean)
starts with five arbitrary Lean values in the declaration's input order.
Success fixes a unique typed request and reply, establishes admission and
determines the result and successor. Five wrong tags and two invalid private
fields fail in the executable checks. This leaves parsing, input order and
general frontend preservation outside the theorem.

The [field reconstruction](../../proofs/SDKPairWitnessReconstruction.lean)
starts with arbitrary field streams. A satisfying call fixes the public byte,
both private amounts and both flags. Two different requests still yield the
same public result. The prior ledger value needs a separate bound. This call
overwrites the cell without reading it, so a native prior of 256 succeeds
even though no UInt8 represents it.

The [control replay](../../scripts/proofs/SDKPairWitnessControl.lean)
compares the callback routes and binding to the Lean program. It evaluates
27 focused calls and replays, with separate checks for refused host permissions.
The [provider comparison](sdk-operation-coverage.md) adds 1,536 recorded
and replayed calls. It checks the argument and reply visible to the
provider separately from the invocation journal. Each generated Rust
control consumes the same cases. No durable store participates.
The [Rust checks](../../scripts/proofs/check-sdk-pair-runtime.sh) use the
same freshly emitted directory. For request (7, true) and expected 14,
the provider response (14, true) stages `cache/last = 14`. A wrong amount
or false flag refuses completion.

The historical 47-instruction control and the current 36-instruction
control embed different native relations. The current lowering
removes nine repeated range checks and two repeated assertions. Each
fixture uses its own circuit in the control test. The current Rust test
rejects the old binding. The comparisons cover selected executions,
without establishing universal host or ABI conformance.

### PairWitness native proof

The manual workflow downloads and checks the official K9
parameters, then runs the [Rust proof test](../../runtime/tests/witness_checker.rs)
against the SDK replay's fresh artifacts. For the same test offline, run
`scripts/proofs/replay-sdk-scalar.sh` with the [three inputs](sdk-operation-coverage.md#reproduce-the-review).

On 18 December 2026 the CLI and Rust generated the same keys from the
36-instruction circuit. The prover used fresh randomness. The verifier
accepted the original statement and rejected a change to its first public
push from 14 to 13. The test also rejected a mismatched reply amount and
a false flag. A separate run on ZKIR 3.2.1 rejected K8 parameters.

| Input or product | SHA-256 |
| --- | --- |
| 3.2.1 CLI | `79af7ed59269715ffdba3f356c986c8b89dda813607ca1d6c9d16997dffe81bc` |
| Call | `7b20626911c207f51fadca82ae381432abf01c793383a4fea74e007a108069ab` |
| K7, ZKIR 3.2.1 | `e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d` |
| Prover key | `6602598a58f0779c2c202a080ded7e3236ec1bed2eeea4989edfbadf6177dc45` |
| Verifier key | `09fbb2cbba08107900bf453d988c275d7903a142eefa19753abbd9de738161bd` |

To repeat the independent key generation, put the K9 file named
`bls_midnight_2p9` and the generated call in a fresh directory. From
there run the following with the reviewed CLI.

```sh
MIDNIGHT_PP="$PWD" "$ZKIR" compile TypedWitness.PairWitness.claim.zkir claim.prover claim.verifier
shasum -a 256 claim.prover claim.verifier
```

This test uses one prepared execution. The processor and deployment gates
stay open.

## PairCallArguments.claim development profile

The [source policy](../../proofs/SDKPairArgumentsPolicy.lean) selects two
ordered inputs for the caller commitment. The request amount precedes the
flag. The provider reply uses two private fields. On success, the reply
amount equals the public expected value and its flag is true. The contract
discloses the pair, returns the amount and writes the amount to total.
Successful source outputs and final states agree for equal public input,
context and initial state. The observer excludes argument openings,
commitments, provider traffic and errors.

The [decoded bridge](../../proofs/SDKPairArgumentsBridge.lean) covers the
matched 34-instruction circuit and five Impact operations. Soundness
requires `HeaderMatches`. Completeness constructs the header from the
source request. The [reconstruction test](../../scripts/proofs/SDKPairArgumentsReconstruction.lean)
keeps one accepted reply fixed and checks all 512 typed request pairs.
Exactly one header matches the selected request. Swapping (1, 0) and (0, 1)
produces two valid raw headers for different requests.

### Pair argument elaboration

The [five-slot proof](../../proofs/SDKPairArgumentsElaboration.lean) starts
with arbitrary Lean values in the declared order. Success requires a unique
typed request and a valid reply. Both quoted entries write the same ledger.
PairCallArguments additionally returns the expected UInt8 amount.
[Executable controls](../../scripts/proofs/SDKPairArgumentsElaborationControls.lean)
check four successful frames and twelve refusals across the two entries.

For a matched plan and checked circuit, [frame_iff](../../proofs/SDKPairArgumentsFrame.lean)
relates source success to the existence of an accepted decoded call whose
public input, two header fields and two private replies reconstruct exactly
those five slots. It checks the returned amount and successor state.
The proof constructs a matching header. It does not authenticate an
independently supplied header.

In particular, `crossed_source` starts from any accepted decoded call with
a byte-sized prior total. For any request amount, changing the request flag
between false and true yields two different successful source frames with
the same disclosure, return and ledger write. The reply flag must still be
true. The caller must independently bind the intended request. The
[retained statements](sdk-pair-arguments-elaboration.json) cover decoded
scalar values and quoted entries, excluding byte parsing and frontend correctness.

### Linked caller and callee proofs

The [Rust integration test](../../runtime/tests/witness_control.rs) assembles
PairCaller.forward and PairCallArguments.claim in one native intent.
Both proofs use its Ledger 9 preimages. The 22-field callee statement
includes a communication commitment over the opening, ordered arguments
and return. The separate public transcript output of 14 comes from the
Impact Popeq operation. The caller's 36-field statement binds the route,
entrypoint and callee commitment. Changing the opening, argument order,
return, route or entrypoint invalidated verification.

To run the linked proof offline, supply both reviewed parameter files and the
boundary report, and choose a new output directory.

```sh
export NOCTIUM_PAIR_WITNESS_PROOF_SRS="$PARAMETERS/bls_midnight_2p9"
export NOCTIUM_PAIR_CALLER_PROOF_SRS="$PARAMETERS/bls_midnight_2p9"
export NOCTIUM_SDK_BOUNDARY_REPORT="$PWD/build/experiments/sdk-boundaries.json"
bash scripts/proofs/replay-sdk-boundaries.sh > "$NOCTIUM_SDK_BOUNDARY_REPORT"
bash scripts/proofs/replay-sdk-scalar.sh build/experiments/sdk-linked
python3 -B tests/check-retained-proof-profiles.py --sdk-only --scalar build/experiments/sdk-linked
```

The replay runs all named Rust tests. It stops when one of the parameter files is missing.

| Product on ZKIR 3.2.1 | Callee K7 | Caller K8 |
| --- | --- | --- |
| Rows | 108 | 234 |
| Prover key SHA-256 | `a7140ddfd7d2794b5c9f878d07d60865e5066fd324cc9fe7857940a5864536fc` | `0de88fedb6b19fe7406a9f33e833f66f644a0047573bff9f907e77711c6bba0e` |
| Verifier key SHA-256 | `89f837b0267514c3cb9bedf2a79931194e72e3e7a49f9829b8cd7876aa8643ad` | `a3832c731ad7901307b31a3af8a50e0e09cf17d65fb4ccf3964c137070da889c` |

These proofs cover one assembled intent. They establish neither settlement
nor a general caller preservation theorem. The SDK report keeps processor,
policy, host and deployment gates open.

The [composition proof](../../proofs/SDKPairComposition.lean) derives
the callee header from the selected caller's ordered commitment input.
The driver checks both generated plans and circuits, the entrypoint
identifier and seven changes to the commitment input. Equality of
digests alone does not establish equality of inputs. The proof inspects
the caller's expressions. The reference evaluator rejects foreign dispatch.
The standalone callee profile still requires `HeaderMatches` for soundness.

## ConstructorPreflight.inspect development profile

The [source policy](../../proofs/SDKConstructorInspectPolicy.lean) admits
either public permission and any two-cell ledger with a UInt16 amount
and a Boolean spent flag. Inspection succeeds exactly when permission
is true and the flag is false. The call returns the prior amount,
preserves the amount and marks the state spent. Another inspection fails.
Equal public inputs, context and prior ledger give equal outcomes including
errors. This entrypoint has no private inputs.

The [decoded proof](../../proofs/SDKConstructorInspectOperation.lean)
checks both directions for the matched 23-instruction program and 11
Impact operations. The driver compares both generated files and exercises
33 refusals. The [Rust replay](../../runtime/tests/constructor_preflight.rs)
initializes state from seeds 0, 19 and 65535. Each K9 proof verifies
against a separately reconstructed statement. All 24 altered statements
fail. Disabled calls, spent state and seed 65536 also fail.

The host initializes the two slots. The inspect proof covers the later
call and uses diagnostic zero binding and opening. The profile gives
no constructor credit. Processor agreement, policy review, cross-host
execution and authenticated deployment stay open.

## Caller and initializer obligations

The [dedicated checker](../../scripts/proofs/AuditSDKDedicated.lean)
compares each theorem type with its exact named proposition. Each operation
has separate source and decoded models, with separate exports for the proofs.
The checker rejects a swapped role, a weaker theorem and a different name
for an equivalent proposition. Neither operation uses the generic
`Entrypoint.run` progress obligation.

[PairCaller.forward](../../proofs/SDKPairCallerPolicy.lean) reads a
32-byte address and evaluates the operands of the cross-contract claim.
The public claim includes a selector and digest. The
[observer proof](../../proofs/SDKCallerObservers.lean) checks the selector
against the actual callee name. Two different openings give identical
transcripts under a constant test oracle. A selective oracle reveals a
difference through failure alone. These examples distinguish a disclosure
policy from a cryptographic secrecy claim.

The [decoded caller](../../proofs/SDKPairCallerOperation.lean) covers
84 instructions, four operations and twelve transcript groups. Both
directions assume the source and native hashes agree on the opening,
amount, flag and expected value in order. The specialized matcher requires
the selected plan. The proof excludes runtime interpreter equivalence,
route ownership, foreign dispatch and settlement.

[ConstructorPreflight.constructor](../../proofs/SDKInitializerPolicy.lean)
discloses the complete seed on success. Inputs above 65535 give a common
error. The [decoded initializer](../../proofs/SDKInitializerOperation.lean)
accepts a parsed map containing only the canonical decimal `seedValue`.
The two slots hold the amount followed by zero. They match the starting
state of inspect. The driver checks three valid initializations, 26 altered
plans and 20 malformed arguments. The proof starts after parsing and
excludes deployment encoding and on-chain identity.

The [constructor ABI profile](sdk-initializer-abi.json) checks five theorem
roots. After JSON parsing, projection selects `seedValue` and emits a
singleton argument map. Decoding returns a UInt16 seed exactly when the
selected field holds its canonical decimal string. Every encoded seed
round trips. Under the checked Impact plan, initialization succeeds exactly
when decoding succeeds and the resulting machine holds the seed followed
by zero. Failed decoding yields refusal. At the field modulus, the source
constructor produces the matching ledger for each encoded seed. Projection
ignores unrelated parsed fields. The native argument reader rejects a
map containing those extra fields.

The [Lean ABI driver](../../scripts/proofs/SDKInitializerABI.lean) exercises
malformed inputs and field projection and emits 65,536 ordered JSON records
under the exact generated Impact plan. For every seed it checks decoding,
the modeled slots and the source ledger. The profile replay checks the
complete canonical frame sequence.

The [joined trace](../../proofs/SDKInitializerInspection.lean) passes the
constructor's actual two-cell result to inspection. Under the checked
initializer, Impact plan and CALL relation, a trace succeeds exactly for
a canonical UInt16 seed, permission set to true, the corresponding reads
and return, and the spent successor. A different seed in the inspection
environment fails. The source returns the same amount and rejects a
second inspection. The decoded model also rejects a new inspection
of the spent state, even with fresh witnesses. These statements start
after JSON parsing and assume the selected plans. They do not authenticate
a deployment or establish processor agreement.

The first inspection releases the parsed seed to the caller when
allowCall is true. A malformed constructor argument or a denied call
yields a single refusal in this model. Two runs with the same checked
plan and circuit have equal releases exactly when they admit the same
observations and successor states, even with different hash functions.
This observer excludes deployment, refusal reasons, host logs and timing.
The constructor already discloses the seed in public state.

The source history model runs each Boolean request as a separate
transaction. A failed call keeps the previous ledger. Any number of denied
calls can precede the first permitted call, which returns the amount and
sets spent. Every later call fails. A denied call fails the circuit check
even after the amount has been spent. An allowed retry fails the state
guard. For the same request sequence, two seeds give identical ordered
replies, including exact error strings, precisely when the seeds agree
or no call was permitted. This caller view excludes the public ledger.

The final ledger keeps the original amount. Its spent flag records whether
any request was permitted. Starting a fresh decoded inspection from those
cells succeeds exactly when the next request is allowed and the flag is
false. This statement assumes a fresh transcript per attempt. It does not
model persistence of failed native executions or network settlement.

The [Lean driver](../../scripts/proofs/SDKInspectionHistory.lean) executes
all Boolean request lists of length zero through four for seeds 0, 19 and
65,535. The [Rust comparison](../../runtime/tests/constructor_preflight.rs)
independently enumerates the same 93 histories and checks 294 attempts.
Each successful circuit check must give the Lean return and eleven active
groups. Both Lean errors correspond to the same native circuit rejection.
The harness discards the proposed write on refusal. Each history ends with
a comparison of both native cells, including the empty history for each seed.
This exercises local preparation and checking without submitting a transaction.

The scalar replay checks [twelve exact propositions](sdk-initializer-inspection.json)
and their transitive axioms in a fresh Lean kernel. They supplement the
separate operation reports without changing any release decision.

The [SDK runtime replay](../../scripts/proofs/check-sdk-pair-runtime.sh)
also checks the [serialized initial state](../../runtime/tests/constructor_preflight.rs)
for all 65,536 UInt16 seeds against the pinned inspect plan. Each seed
passes through the private JSON configuration parser. The native test
replays all 20 malformed argument cases from the Lean driver. A second
duplicate with an escaped name fails during parsing, even when both values
agree. Escaping the name and digits of a single valid member preserves
the bytes for seed 19.

Run `bash tests/typescript-bindings.sh --native-constructor` after installing
the SDK dependencies, building the compiler and caching the locked Rust
dependencies. This check compiles the generated TypeScript
binding and compares its ordered JSON records byte for byte with the Lean
driver output from the same generated Impact plan. The Rust test pins the
plan digest and places each unchanged TypeScript record in the private
configuration's `state` field alongside empty `inputs`. The parser and
initializer must produce the expected state at each position. Missing and
extra records fail. The [native proof workflow](../../.github/workflows/native-proofs.yml)
runs this check. The standalone Rust replay builds its own inputs.

The same command sends the generated records for seeds 0, 19 and 65535
through the Rust initializer and inspection circuit checker. The
[generated client test](../../sdk/typescript/test/generated/inspect-native.mjs)
decodes the Rust return and reads both cells through the SDK recovery
transport. The native Cell getter checks each snapshot against its
state and plan hashes. A stale state hash fails for either cell. For
each seed, the amount stays fixed and `spent` changes from false to true.
The client rejects an amount reply in the Boolean slot and a return
with leading zeroes. The recovery receipt metadata is synthetic. This
check covers the wire format and excludes ledger finality. The separate
K9 test proves and verifies the three successful inspections.

For each seed, the test builds an independent two-cell array containing the seed and a
zero spent flag. Both paths use the Ledger 10 tagged serializer with default
contract metadata. At seed 19, changing either value or reversing the cells
changes the bytes. The initializer rejects 65536.

In ascending order, the test hashes each seed and byte length as little-endian
64-bit integers followed by the tagged contract state. The SHA-256 digest is
`deb1c8c03578c45ace6053ef301773274879f976114098f6ef2ece7eaea07009`.
This pins the shared encoding for the fixture. A real deployment includes
installed keys and transaction data outside this check. The separate [constructor deployment comparison](sdk-operation-coverage.md#retained-deployment-identity)
covers artifact bytes for this fixture. General deployment qualification
remains open.

The [deployment replay](sdk-initializer-deployment.json) uses the
pinned constructor fixture and compares all 65,536 generated TypeScript
frames with the Lean oracle before deployment preparation. The
[Rust test](../../runtime/src/assembly.rs) checks the complete frame
sequence and parses the records for seeds 0, 19 and 65535 through the
production private configuration parser. At those three seeds, the
single-operation and operation-map builders each emit one deploy action
with the expected test TTL. The test generates the inspect verifier from
the pinned circuit and checks its digest against the CLI key. Both builders
match the tagged bytes of a separately constructed two-cell state with
the inspect key and a fixed test nonce. The test also checks the tagged
decode and re-encode and compares each returned address with the SHA-256
digest of the raw bytes. The SHA-256 digest of the three concatenated
raw addresses in seed order is
`408a26c9811c7d5dd82c274998de9c3e78706858190d1b77228bf818c3906bdc`.

Changing the amount, removing the key from inspect or changing the nonce
changes each address. The comparison uses the same Ledger 9 serializer on both paths. The
[deployment checker](../../scripts/proofs/check-sdk-initializer-deployment.py)
verifies the registry, embedded schema, target and artifact pins and
recomputes the corpus digest and the three addresses from the exported
public deploy action files. The K9 runtime path exercises local action
preparation. Consensus acceptance, finalized identity and release approval
require separate evidence.

## ScalarWitness processor controls

The [pending lookup profile](sdk-scalar-pending-lookup.json) checks five
theorem roots in a fresh kernel. The first lookup follows two cache reads
in the typed schedule. Its acknowledged tape contains only the two cache
replies. A terminal provider refusal adds a third event. Under the checked
replay gates, production replay of the projected interruption exhausts
the tape at lookup and reports a different error from the snapshot's
cancellation label. The erased execution has no staged state, journal,
completed witness inputs or circuit frame. Labeling the same prefix a
successful recording fails because it lacks required witness bindings.

The [Lean driver](../../scripts/proofs/SDKScalarPendingLookup.lean) checks
four input and seed pairs for interruption, premature success, terminal
provider refusal and completion. It checks the generated control schedule
when supplied an artifact directory. The snapshot models the acknowledged
prefix for synchronous replay. Host cancellation and cleanup require
separate evidence.

The [scalar compiler agreement profile](sdk-scalar-compiler-agreement.json)
checks seven theorem roots for the typed fixture. The circuit shape check
passes exactly when the circuit equals the quoted `ScalarWitness.claim`
circuit after normalizing its generated name. The closed compiler check
passes exactly when replay admission succeeds with that circuit. A separate
theorem checks eligibility for the initial native subset.

Both execution theorems assume the closed compiler check passes. At the
field modulus, running the admitted circuit with the quoted ledger effects
succeeds exactly when the typed helper schedule gives the same result and
total update. The equivalence covers every canonical request, including
independently supplied replies. Under the replay and control gates and the
specified pure provider replies, recording and replay succeeds exactly
when the admitted circuit succeeds with the same output and ledger. Both
equivalences preserve refusal as absence of success.

The [Rust checker](../../runtime/tests/witness_checker.rs) checks the
six private slots, one public output and five ordered groups of the
30-instruction ScalarWitness program. It compares all 20 transcript fields
with the executed ledger operations for three inputs. An alternate valid
seed succeeds. A seed above 255 fails. With K9 parameters, the checker
proves the case with expected value 14, seed 7 and prior total 19.
Changing any of the 22 statement fields breaks verification. This case
uses a diagnostic zero opening and binding. The independent CLI and Rust
generated the same keys.

| Key | SHA-256 |
| --- | --- |
| Prover | `6562daef72e883e917da3c1b717153e4be9e79b596625311ef476b9db9b3fba8` |
| Verifier | `68158626b25f84549786a1b5f75d993b1a9ae02853e8a1dd4bc3fd08befc8482` |

This checks concrete executions. Universal processor agreement and
authenticated deployment require separate evidence.

### Independently decode both public states

The [state checker](../../scripts/proofs/check-sdk-scalar-state.mjs) uses the JavaScript
ledger package of the target. It decodes and re-encodes the state after the deployment, the
first call and the second call, and compares each with the
[recorded states](../../tests/fixtures/scalar-witness/states.json). Replacing the total 0 with 14
must reproduce every byte of the second state, and replacing it with 18 every byte of the third.
The operation set, installed verifier, balances and maintenance authority stay fixed.

```sh
npm ci --prefix scripts/zkir --ignore-scripts --no-audit --no-fund
node tests/check-sdk-scalar-state.mjs --report "$report" --bundle "$NOCTIUM_REPLAY_FIXTURE/bundle"
```

Use the output directory from the SDK replay for `report`. Omit both options to check only the
tracked fixtures. The checker validates the bundle manifest against the SDK profile. These
checks do not authenticate a live receipt or establish the identity of a current deployment.

The [statement proof](../../proofs/SDKScalarStatement.lean) places the
binding and communication commitment ahead of the 20 ledger fields.
It covers every split between guaranteed and fallible operations
which preserves their order. Both header values are supplied inputs.
The driver checks six splits for each processor case, then rejects
51 changes to private slots, the public output, ledger fields, full
statement and widths. The proof does not derive the commitments.

With K9 parameters, the Rust processor writes its three synthetic transcripts
to fresh scratch. Lean independently reconstructs and compares every byte,
including 22 statement fields and 50 changes. Both accept the in-range seed
change and reject the other 49. Without them the Lean controls run alone.
These examples do not prove general processor agreement.

Run `bash scripts/proofs/replay-sdk-boundaries.sh` to export and kernel-check
46 theorems covering 12 wallet approvals, five statement properties, 13
receipt checks, four competing-attempt properties, nine ABI properties
and three checks on the pre-deployment block. The checker pins
the ordered names, axiom model, report and dependency closure. Receipt proofs
assume authenticated ledger views. A host label alone cannot authenticate a
view when independent ledgers share the same heights.

The [ABI projection](../../proofs/SDKScalarABI.lean) covers seven canonical
decimal strings, ordered callback routes, source input visibility and the
native tapes. The driver reproduces the TypeScript binding, pins five
artifacts and replays three source calls. Its 34 negative cases cover
malformed numbers, changed routes and a well-typed but wrong lookup.
The projection begins after field selection. It excludes extra JavaScript
properties, transport authentication and equivalence of host implementations.

The [receipt window](../../proofs/SDKReceiptStart.lean) assumes a controller
reads a canonical finalized block on the same ledger before the worker
starts. The deployment must follow this block. The live audit reads the
starting hash again after the call. An offline check alone cannot distinguish
every exchange of records between hosts with overlapping block ranges.

### ScalarWitness development edition

The current edition is the [Big Bang 19 record](sdk-scalar-edition-bigbang-19.json). It links the
six emitted files, the source digests, four development proof roles, nine ABI declarations and
five statement declarations to one processor comparison. The
[offline checker](../../scripts/proofs/check-sdk-scalar-edition.py) compares
existing inputs to the reviewed bytes. The enclosing replay generates
fresh kernel exports and the comparison file. An edition names the commit,
compiler and target of the checkout that measured it. A later replay may have another commit. Every
other value must be the same. See
[how to write a new edition](typescript-sdk-replay.md#write-a-new-edition).

Set `NOCTIUM_PAIR_WITNESS_PROOF_SRS` and `NOCTIUM_PAIR_CALLER_PROOF_SRS` to the
absolute path of the K9 parameters. Use a new output directory.

```sh
mkdir -p build/experiments
export NOCTIUM_SDK_BOUNDARY_REPORT="$PWD/build/experiments/sdk-boundaries.json"
bash scripts/proofs/replay-sdk-boundaries.sh > "$NOCTIUM_SDK_BOUNDARY_REPORT"
bash scripts/proofs/replay-sdk-scalar.sh build/experiments/sdk-profile
```

Every full replay ends with the edition check. The check does not discharge the
ABI witness role or establish a deployed identity.

### PairCaller route reconstruction

The [inverse](../../proofs/SDKPairCallerReconstruction.lean) recovers the
32-byte route and typed invocation from both complete tapes. The high limb
holds one byte and the low limb holds 31. Reconstruction does not assume
hash injectivity. Source inspection separately assumes agreement with the
hash oracle on the recovered input. No routing or remote execution follows
from this result. The K9 test checks a nonuniform route before proving the
original assembled pair. Width and Boolean controls recompute the digest
so a stale commitment cannot explain rejection.

With the K9 parameters set, Rust writes both synthetic preparations to private scratch.
Lean independently builds 12 ordered groups per preparation and checks the
36 statement fields for the assembled caller. Two measured digest constants
are explicit sample inputs. The comparison includes the binding and empty
I/O commitment, rejects coherent digest swaps and deletes the temporary
comparison file on exit.

### Elaboration, reconstruction and caller outcomes

The scalar replay checks a separate [supplemental export](../../scripts/proofs/SDKSupplementEvidence.lean).
Eight [ScalarWitness theorems](../../proofs/SDKScalarElaboration.lean)
connect the two straight-line helper bodies, their stage erasure and the
quoted circuit. Refusal means absence of a successful result. Four
PairWitness theorems cover the quoted source environment. Seven
[inspection theorems](../../proofs/SDKConstructorInspectReconstruction.lean)
recover the bounded amount and permitted inspection from decoded cells,
flags and tapes. Seven caller theorems cover route reconstruction. The
next ten concern [caller outcomes](typescript-sdk-replay.md#caller-outcomes-after-interruption).

Seven [control proofs](../../proofs/SDKScalarControlElaboration.lean)
distinguish waiting, failure and completion. The driver checks 128 masks,
including four complete, 112 waiting and twelve failed cases. The source
stages two writes to the same key. Control retains the last value on success
and drops writes on failure. Five [recording proofs](../../proofs/SDKScalarRecording.lean)
use the real recorder with empty initial state, fixed grants and a concrete
provider. The two bytes vary. The recording theorem assumes static compiler
checks, and its replay corollary assumes a returned report.

Six [replay proofs](../../proofs/SDKScalarReplay.lean) construct the report
from the compiler checks for every pair of bytes. The driver evaluates
preflight and admission, checks five event identities and seven typed
inputs, and rejects 62 changed layouts. The kernel proof uses the result
of those static checks as a premise. The model fixes fuel at 4096.

Six [refusal proofs](../../proofs/SDKScalarRefusal.lean) use a pure provider
which gives the same typed response to identical requests. A cache mismatch
stops recording before the first event. The erased replay exhausts the empty
tape and differs from the source. The checked control waits. A wrong lookup
records five events and reproduces the assertion failure on replay.
Neither recorded failure supplies complete circuit inputs. Both retain
the first source stage for diagnosis. Neither authorizes a durable write.
A tampered tape derived from a successful recording needs a separate
success and source-match check even when all inputs are present.

Six [elaboration proofs](../../proofs/SDKScalarElaborationJoin.lean) compare
the recorder with the quoted entrypoint under the same static checks and
pure provider. Six [statement proofs](../../proofs/SDKScalarStatementJoin.lean)
bind the six private tape fields to successful replay. With fixed operands
14 and 19, all 256 byte seeds pass the public transcript check. Only seed 7
matches the recorded private tape for the selected sample. The driver
compares three derived tapes and the 22-field statement against the pinned
Rust fixture. The 110 supplementary proofs and 46 boundary proofs describe
development evidence. The earlier browser bootstrap run used 89 supplementary
proofs.

Five [delayed acceptance theorems](../../proofs/SDKDelayedAcceptance.lean)
separate stale revisions from illegal phase changes. A delayed acceptance
write against a newer uncertain record fails before private commit.
Reopening the attempt with a current revision permits a fresh write.
The model assumes verified finality, authenticated records, atomic store
operations and a retained receipt cache.

Seven [callback proofs](../../proofs/SDKRecoveryCallbacks.lean) cover
fulfilled provider replies. The [TypeScript comparison](../../sdk/typescript/test/recovery-callbacks.sh)
checks 784 two-request schedules, including cancellation after dispatch.
The driver reads after each settlement. Same-turn microtask ordering lies
outside this comparison.
Separate TypeScript tests cover rejected promises. After dispatch the
original rejection propagates even if the caller cancels or starts a
new request. Cancellation before dispatch avoids the provider call.

Nine [read proofs](../../proofs/SDKRecoveryRead.lean) cover revocation
before dispatch, during a provider call and while reading a cell value.
A concrete proof covers recovery restoring the same pin. The
[TypeScript comparison](../../sdk/typescript/test/recovery-read.sh)
matches five transport traces, including a successful read and revocation
during the final cell. Separate [TypeScript regressions](../../sdk/typescript/test/recovery-read-epoch.test.mjs)
cover cancellation, provider exceptions and generated binding publication.
The Lean model abstracts over cell data and JavaScript evaluation order.

Ten [join proofs](../../proofs/SDKPairNativeJoin.lean) relate the decoded
PairCaller and PairCallArguments calls. Under a constant test hash, one
of 512 independently accepted headers matched the caller. The expanded
observation omits the opening. Recovering the full frame requires the
opening as well. These proofs assume authenticated offer data and exclude
dispatch, settlement and cryptographic hiding.

Three [source correspondence proofs](../../proofs/SDKPairLinkedFrame.lean)
connect a checked join to the callee's five input slots and ledger update.
Replacing the header alone always fails the join, even under different hash
functions. The [generated client test](../../sdk/typescript/test/generated/caller.ts)
checks all 512 request encodings, callback arguments and fixed provider
replies against a test transport. The transport supplies the result and
does not perform the native join.

Seven [pending progress proofs](../../proofs/SDKPendingProgress.lean)
model a listener receiving an abort before its callback settles. After
the winning reaction and cleanup, late success or failure has no effect.
The [comparison](../../sdk/typescript/test/pending-progress.sh) checks 14
schedules across Prepared, Accepted and Committed. The proof assumes
delivery and execution of cleanup. The Committed case requires an existing
retained receipt and the model’s journal premises. No timing bound follows.

Read all [boundary](sdk-boundaries.json) and [supplemental](sdk-supplement.json)
propositions offline, or select an exact channel or declaration.

```sh
python3 -B scripts/proofs/sdk-propositions.py --channel sdk.scalar-recording
python3 -B scripts/proofs/sdk-propositions.py --declaration Noctium.SDKScalarRecording.replayed --json
```

The command checks both reports against the replay pins before filtering.
The JSON view adds source paths and the report, model and proof export
digests. Reading retained statements does not rerun the kernel or grant
release credit.

The checker pins the ordered declaration report, dependency closure, axiom
model and 67 Lean schedules. With the SDK boundary report configured, the
replay compiles a fresh copy of the TypeScript driver and compares every row.
This independent check leaves the earlier 46 declarations and the reviewed
development edition unchanged.

### Regenerating the ScalarWitness verifier

`bash scripts/proofs/replay-sdk-scalar.sh NEW_DIRECTORY`
runs the [key check](../../runtime/tests/sdk_scalar_key.rs) against freshly
emitted ZKIR and Impact files. The source, target, metadata, operation bytes and public
parameters have separate pins.

Two fresh emissions reproduced the tagged verifier digest
`68158626b25f84549786a1b5f75d993b1a9ae02853e8a1dd4bc3fd08befc8482`.
Rebuilding the complete state with this key and totals 0 and 14 matched
both retained 1,482-byte states. The test rejects a valid PairWitness key,
swapped totals, trailing state bytes, the 3.2.0 profile and the wrong K.
The [public audit](typescript-sdk-replay.md#independent-receipt-audit-18-december-2026)
separately checks the same state digests against each development ledger.
The key test does not establish parameter provenance, reproduce randomized
proofs or qualify other operations.

### Module export identity

Run `bash tests/modules/check.sh` to compare two compiler outputs and
check the [expanded source](../../tests/modules/OperationCoverage.lean)
against the manifest. The four exports have indices 0 through 3 in order,
`againRead`, `againUpdate`, `differentUpdate` and `firstUpdate`.
The two aliases of the same update share ZKIR bytes. Their ledger plans
differ. The checker keeps each export's source obligations separate and
checks the distinct specialization at index 2.

Before policy imports, the [negative test](../../tests/modules/test-operation-coverage.py)
requires four missing functionality proofs and four missing privacy proofs.
The test rejects 20 changes to the inventory and evidence.

The [bounded module quotation](module-quotation.md) gives the kernel a
closed declaration for this fixture. Lean checks equality against the
[independent model](../../tests/modules/ConcreteLedger.lean) by reflexivity.
The [updates](../../tests/modules/UpdatePolicies.lean) register six roles
directly on the generated contract. The [reader](../../tests/modules/ReaderPolicy.lean)
brings the total to eight. A second contract with the same entrypoints and
a different name receives zero. Eight mutations challenge the covered
declarations. Both cell orders pass and all nine emitted files match.

These source results leave the general specializer and native execution
unproved. They add no roles to the Foundation or SDK profiles.

### Rebuild and compiler mode comparisons

The [clean build](sdk-clean-build.md) reconstructs the compiler from
a pinned Git tree, compares all 27 SDK files and reruns the four
ScalarWitness proofs. A separate [compiler comparison](sdk-rewrite-measurements.md)
checks both production modes and rejects 30 truncated products across
five entrypoints. The transport theorem relies on byte equality. The
separate BoundedScalars control has different bytes and its own proof.
