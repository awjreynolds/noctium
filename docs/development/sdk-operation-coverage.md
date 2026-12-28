# SDK operation coverage

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

The [named-result build instructions](typescript-sdk-replay.md#compare-a-build-without-a-ledger)
use checkout `bfe8ddf5` and the original tool versions for live runs and
preflights. This includes PairWitness, PairCallArguments, inspection and
termination. Offline checks for retained reports run on the current checkout.

The [offline reviewer](../../scripts/proofs/sdk-operation-coverage.py) joins
the [Lean inventory](../../scripts/proofs/SDKOperationRegistry.lean) to the
[ScalarWitness](proof-profiles.md#scalarwitnessclaim-development-profile),
[PairWitness](proof-profiles.md#pairwitnessclaim-development-profile),
[PairCallArguments](../../scripts/proofs/check-sdk-pair-arguments.py),
[ConstructorPreflight.inspect](proof-profiles.md#constructorpreflightinspect-development-profile) and
[dedicated caller and initializer](proof-profiles.md#caller-and-initializer-obligations) proof records.
Every generated entrypoint and explicit constructor has a separate row.
`PairWitness.claim` and `PairCallArguments.claim` share `TypedWitness.pairRelation`.
Each has its own argument and return layout, proof declarations and export hashes.

Before crediting a proof, the reviewer checks the circuit name against the
reviewed entrypoint and derives the binding, Impact plan and ZKIR paths
from the full operation name. Each path must appear in the proof artifact
inventory. The embedded constructor has no entrypoint index, circuit or
standalone artifact paths. Its evidence lists the embedding files instead.

## Reproduce the review

From the repository root, choose a new directory for the initial replay.
Keep `sdk-registry.json` and the ScalarWitness files `proof-profile.json`
and `proof-profile.md` at the top level. The reviewer expects the same two
filenames under `pair-witness/` for PairWitness, `pair-arguments/` for PairCallArguments,
`constructor-inspect/` for inspect, `pair-caller/` for forward and `initializer/`
for the embedded constructor.

```sh
report=build/experiments/sdk-coverage-replay
mkdir -p build/experiments
export NOCTIUM_PAIR_WITNESS_PROOF_SRS="$PARAMETERS/bls_midnight_2p9"
export NOCTIUM_PAIR_CALLER_PROOF_SRS="$PARAMETERS/bls_midnight_2p9"
export NOCTIUM_SDK_BOUNDARY_REPORT="$PWD/build/experiments/sdk-boundaries.json"
bash scripts/proofs/replay-sdk-boundaries.sh > "$NOCTIUM_SDK_BOUNDARY_REPORT"
bash scripts/proofs/replay-sdk-scalar.sh "$report"
```

The replay stops and names the variable when a parameter file or the boundary report is missing.
The first pass below needs only the two parameter files.

The replay stops at once if the source part of the ScalarWitness review is not signed.

### The two parts of the ScalarWitness review

A reviewer signs two files. The [reader](../../sdk/typescript/test/scalar_review.py) pins the
SHA-256 of each. A file with the state `not signed` is not an approval, and nothing replaces it
by a default.

| Part | File | What it signs | Who requires it |
| --- | --- | --- | --- |
| Source | [sdk-scalar-policy-review.json](sdk-scalar-policy-review.json) | The proof report, the operation profile, the models, the policy, the entrypoint and the digests of the nine named source files | Every start of one of the three runs, and every check that counts a run as evidence |
| Run | [sdk-scalar-run-review.json](sdk-scalar-run-review.json) | The source part and the digest of each run record | Every check that counts a run as evidence |

The source part compares the digests that the reviewer read with this checkout and with the proof
report. `reviewedRevision` is information. Where the checkout has that commit, its files are
compared too. Where it does not, the command says so and the digests decide. The nine files import
more files under `Noctium/`. The review covers those only through the model and proof digests of the
proof report. A run also stops being evidence when one of the nine files changes after the signature.

A signed part has a fixed set of fields. `reviewer` names a coding agent and its model, `scope` says
what the agent read and concluded, `limits` what it did not read or run, and `findings` lists what
it found. The reader refuses a missing or an extra field.

Review a new program in this order.

1. Make the report that the reviewer reads:

   ```sh
   bash scripts/proofs/replay-sdk-scalar.sh "$report" --first-pass
   ```

   Before any build, both passes compare the pinned source files of all checkers and name every wrong
   pin (`python3 -B scripts/proofs/check-sdk-source-pins.py` does only this).

   The first pass goes on after a failed check. Before the coverage it lists every failed check and
   ends with an error. Its folder keeps the new reports, exports and records. Read them, commit them
   with their digests, and run the first pass again. A failed step that later steps use, such as a
   Lean build, still ends the pass at once.

   When no check failed, the first pass makes the report, names each missing run and ends with the
   error `source part not signed`. Its output is no evidence.
2. The reviewer signs the source part. Enter its digest in `PINS`.
3. Run the replay again without `--first-pass`. The report must have the signed digest.
4. Make the runs. The reviewer signs the run part. Enter its digest in `PINS`.

The three runs are the SDK run on Node and Chrome (`sdk-scalar-hosts.json`), the
[four native hosts](native-k7-audit.md) (`native-scalar-hosts.json`) and the same hosts with a lost
reply (`native-scalar-lost-reply.json`). The strict policy lists each run without a signature as
`review/run/<name>`.

The following commands use only local files. The first two print the same
review in different formats. The final command lists each missing requirement
and repair on standard error and exits 1 with the current evidence.

```sh
python3 -B scripts/proofs/sdk-operation-coverage.py "$report" --policy sdk-development-v1
python3 -B scripts/proofs/sdk-operation-coverage.py "$report" --policy sdk-development-v1 --format markdown
python3 -B scripts/proofs/sdk-operation-coverage.py "$report" --policy sdk-strict-v1
```

The manual [Linux SDK workflow](../../.github/workflows/sdk-linux-qualification.yml)
defaults to `sdk-development-v1`. Select `sdk-strict-v1` to require all roles
and gates after fresh proof replay. The workflow prints each gap and stops
before starting the four transaction ledgers. The early genesis probe still
runs. The two policies have separate concurrency groups.

Preparation records the selected policy in the private work directory after
the build passes. The ledger step receives the same workflow input. Before
starting a transaction ledger and again before printing public results,
[the live reviewer](../../sdk/typescript/test/replay_qualification.py)
checks the saved policy, reconstructs the coverage report from all six proof
profiles and compares the canonical bytes with `sdk-coverage.json`. It
rebuilds the registry from both compiled fixture directories and checks the
ScalarWitness operation, copied binding, development review and boundary
report. A direct launch with missing evidence or a different policy fails.

The local wrapper and Linux workflow both [test altered inputs](../../sdk/typescript/test/check-live-qualification.py)
on disposable copies before starting the four transaction ledgers.
They reject an extra readback file, a full set from another run,
and an empty set. The restored profile must still produce the original
operation. The Linux workflow also prints the [six measured readback
hashes and counts](../../scripts/proofs/check-named-sdk-readbacks.py).
These checks use prepared compiler outputs and require no new proof builds.

For the same strict check with the [local SDK setup](typescript-sdk-replay.md#run-the-check), run

```sh
NOCTIUM_SDK_POLICY=sdk-strict-v1 bash sdk/typescript/test/qualify.sh
```

To compare the report with compiler outputs on disk, add `--inventory`.
The directory must contain `lean-registry.json`, the WitnessSource output
in `first/` and the ConstructorPreflight output in `ctor/`. For example,
from a checkout with the compiled CLI and Lean dependencies available:

```sh
inventory=$(mktemp -d "$PWD/build/experiments/sdk-inventory.XXXXXX")
.lake/build/bin/noctium compile tests/WitnessSource.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --emit control --bindings typescript --output "$inventory/first"
bash scripts/proofs/check-sdk-inventory.sh "$inventory" "$inventory/first"
python3 -B scripts/proofs/sdk-operation-coverage.py "$report" \
  --inventory "$inventory" --policy sdk-development-v1
```

The reviewer reconstructs the inventory from the declarations, both
manifests and their files. A mismatch stops the review before any report
is printed. The full scalar replay runs this check again after the proof
and runtime checks, before copying the report to its destination. The
check does not grant deployment or release approval.

Both policies reject invalid inputs with exit 2. The reviewer checks the
pinned inventory, all twelve report files, local Lean sources, target profile
and each proof's operation and artifact identities. Only the fresh replay
rebuilds the artifacts and reruns Lean. Version 2 of the SDK coverage JSON
keys `reports` by fully qualified operation name. Each entry includes
the reviewed report digest in `sha256` and the complete report in `evidence`.
The individual proof records and policy names keep their own versions.

The `supportingTraces` array links the constructor and inspection rows to
[the twelve retained propositions](sdk-initializer-inspection.json). Both
rows must agree on the Lean fixture, manifest, Impact plan and TypeScript
binding. The offline reviewer checks the joined Lean source and retained
report against their pins. The full scalar replay also exports the proof
closure and checks its digest and axioms in a fresh kernel. In Markdown,
both operations link to one section with the exact propositions.

This trace starts after argument parsing. The constructor supplies the
two cells consumed by inspection. A mismatched seed or a second attempt
on the spent state fails. The source history proofs cover denied prefixes,
the first allowed call, arbitrary retries and the resulting ledger. A
separate theorem checks the next decoded call from those cells.

The [constructor argument trace](sdk-initializer-elaboration.json) adds
seven propositions to the constructor row. The [source model](../../proofs/SDKInitializerElaboration.lean)
folds the generated scalar initializers using `Expr.eval` at the field
modulus. The first `seedValue` binding must carry the UInt16 tag and a
value in range. This determines one amount and sets spent to false.
Unrelated bindings have no effect. A later duplicate cannot repair a
malformed first value. A missing seed gives the missing-value error.

The host theorem projects the selected value to one canonical argument
under a checked plan. It does not send the raw source environment to the
host or assert equal handling of duplicate JSON fields. The
[checker](../../scripts/proofs/check-sdk-initializer-elaboration.py)
pins the fixture, proof source, three supporting sources and report.
Scalar replay checks the exported dependencies and axiom lists in a
fresh kernel. The general elaboration role stays open.

The constructor row also has a separate [ABI trace](sdk-initializer-abi.json)
with five retained propositions. The reviewer checks the constructor fixture
and exact embedded Impact plan. After JSON parsing, the Lean projection takes
only `seedValue`. It accepts precisely canonical decimal UInt16 strings.
Under the checked plan, initialization succeeds exactly when the projected
value decodes and the result has the seed and clear spent flag in order.
The [native constructor check](proof-profiles.md#caller-and-initializer-obligations)
compares all 65,536 Lean frames byte for byte with generated TypeScript
frames before passing those TypeScript records unchanged to Rust.

### Constructor source reconstruction

The [syntax checker](../../scripts/proofs/SDKConstructorSource.lean) parses
the imports, opens, circuit and contract through end of file. Comments
and whitespace leave the reviewed tokens unchanged. The checker rejects
21 altered fixtures. Parsing and extraction of tokens remain trusted.

The [source model](../../proofs/SDKConstructorSource.lean) accepts only
the reviewed token list and reconstructs both declarations by hand.
[Six roots](sdk-constructor-source.json) cover rejection of other tokens,
declaration equality for suitable source locations, inspection execution,
and initializer evaluation with both success and rejection criteria.
Both operation rows reference this evidence. The proof covers one fixed
fixture and gives no general parser or elaborator guarantee.

### Constructor conformance

The [six theorem roots](sdk-constructor-conformance.json) link the
[projected record and complete parsed map](../../proofs/SDKConstructorConformance.lean)
to the constructor and initial state. For a checked plan and the selected
field modulus, `agreement` determines the exact argument, source ledger,
native cells and typed readback. The generated codec projects away
undeclared properties. Passing extra arguments directly to Rust fails.
The model starts after parsing. The runtime checks separately reject
duplicate keys, including duplicates written using Unicode escapes.

The [readback report](sdk-constructor-readback.json) covers all 65,536
UInt16 values. [Rust](../../runtime/tests/sdk_constructor_abi.rs) initializes
each state from the emitted SDK frame and reads both cells from its
tagged snapshot through the native ABI. It rejects a state digest from
another seed at 0, 19 and 65535. The [Node test](../../scripts/proofs/sdk-constructor-abi.mjs)
checks both codec directions and calls the generated client's `read`
method for every state. It also checks deployment dispatch at seed 19
and invalid input rejection before dispatch. This constructor declares
no witness.

The reviewer assigns the constructor's `abi-witness` development role
only after checking the theorem, the readback report, the SDK and runtime
sources, and the embedded compiler artifacts. The six original proof
profiles still register four roles each. The extra agreement theorem
belongs to SDK coverage. The live ledger and release gates are separate.

### Inspection ABI

The [inspection report](sdk-inspect-abi.json) records ten kernel-checked
declarations for `ConstructorPreflight.inspect`. The [Lean model](../../proofs/SDKInspectABI.lean)
reads the declared fields from parsed JSON. Permission and spent flags
must be booleans. Amounts must be canonical UInt16 decimal strings.
The private input must be an object and has no declared fields. The
generated codecs project away extra application properties.

Under the checked Impact plan, decoded call and field modulus, a permitted
inspection of an unspent state returns its amount and sets the spent flag.
The source evaluator and decoded native relation both refuse a denied
or already spent call. A malformed record fails at the codec boundary.

The scalar replay checks the Lean frames against a separate Python
enumeration. With the SDK boundary report or K9 witness parameters set,
the replay also compiles the generated TypeScript binding and checks its
encoders and decoders. Both streams contain 262,144 combinations in order
by amount, permission and spent flag. Each frame exercises the result
codec even when the modeled call would fail.

The [native replay](../../scripts/proofs/check-sdk-inspect-runtime.sh)
uses the same generated binding to encode every constructor seed.
For each of 65,536 seeds, the [Rust test](../../runtime/tests/constructor_preflight.rs)
constructs the initial state, runs the allowed inspection and compares
the return record and eleven activity groups. The native successor
supplies both spent-state cases. The fourth case denies permission on
the initial state. Each preparation must expose the exact permission,
amount and spent bit in order, with empty private inputs and private
transcript. All three refusals must reach the native circuit check.

The reader assigns each seed and its four calls to one of up to four
workers. Each queue holds at most eight deployments. The test checks
the completed count, both end-of-file conditions and the named Cargo
test result. The replay covers 65,536 successes and 196,608 refusals.

The offline review pins the fixture, manifest, binding, Impact plan, ZKIR,
SDK codec sources, native test and proof export. These execution checks
exercise the local runtime. The theorem assumes parsed JSON and a decoded
native model. The host implementation and authentication of prior state
remain outside the theorem. The scoped `abi-witness` proof covers this fixture.

[Five theorem roots](sdk-inspect-conformance.json) connect the parsed
request to the returned amount, successor cells and read transcript.
The [native readback](sdk-inspect-readback.json) matches all 65,536
successful results and successor cell pairs against the generated client.
Both streams must end after the last seed. The client tests use a local
transport. Native circuit refusals come from the separate runtime replay.
Empty caller witness inputs impose no restriction on internal circuit assignments.

### Constructor deployment

The [deployment report](sdk-initializer-deployment.json) records an
executable comparison for the same constructor fixture. It joins the
65,536 generated SDK frames to tagged deploy actions at seeds 0, 19 and
65535. The single-operation and operation-map builders produce the same
raw bytes at each seed. The checker pins the registry, schema, target and
artifacts and verifies the addresses from the exported raw tags. This
covers local preparation of sampled actions.

The [exhaustive report](sdk-deployment-corpus.json) extends the byte
comparison to all 65,536 UInt16 inputs with fixed test entropy. Both
Rust builders consume the generated frame at each ordinal. The
[Python encoder](../../scripts/proofs/sdk-deployment-oracle.py) independently
reconstructs the amount and spent cells, storage graph, charged state,
operation map and nonce from the layout in the pinned ledger source. Only the
verifier key comes from the zero-seed fixture, after a comparison with its
pinned digest. This comparison does not independently derive that key.

The [checker](../../scripts/proofs/check-sdk-deployment-corpus.py) reads
a little-endian UInt16 seed and UInt32 length before each tagged action.
It compares every byte, rejects duplicate addresses and hashes the ordered
binary addresses separately from the framed corpus. Only the compact
report is retained. The scalar replay repeats the exhaustive comparison.
The report names the commit of its run. A new replay may differ only there.

The offline reviewer checks the retained sample and corpus hashes, SDK
registry, schema, target, frame count and digest, and embedding files.
The inspect row supplies the ZKIR identity. This satisfies
`artifact-bytes` for this fixture. Network identity and the deployment
gate stay open.

The [funded replay](sdk-initializer-finality.json) follows the same three
tagged actions onto one disposable Ledger 10 network. The
[builder](../../scripts/proofs/build-sdk-initializer-finality.sh) regenerates
the Lean inventory, SDK frames and deploy actions and compares them with the
retained deployment report. Its SHA-256 binds the public receipts to the
reviewed operation, target, schema, generated inputs and action addresses.

The [Rust test](../../runtime/tests/sdk_initializer_finality.rs) checks the
initial amount, unspent flag and sole inspect operation with its pinned
verifier. It checks the tagged action inside the sealed transaction and
compares the included transaction bytes with the original. A public
reference reconstructed from the block must produce the same inclusion
and state. The [Python replay](../../scripts/proofs/replay-sdk-initializer-finality.py)
also checks the starting head, canonical block hashes, extrinsic digest
and position, and the exact state lengths and digests at inclusion and
finality. The retained deployment receipts give tagged state lengths of
1,532, 1,532 and 1,536 bytes in seed order.

The deployment-only replay stops at these three receipts. The separate
[inspection run](#funded-inspection-after-deployment) includes a call at
each address. Neither run establishes general constructor identity for
release.

Run the offline report check first. Preflight requires the pinned Lean,
TypeScript and Rust tools and local proof parameter cache. The funded
replay additionally needs the pinned local node and relay images and
free loopback port 39944.

```sh
python3 -B tests/test_sdk_initializer_finality.py
source scripts/noctium-dev-env.sh
python3 -B scripts/proofs/replay-sdk-initializer-finality.py --preflight
python3 -B scripts/proofs/replay-sdk-initializer-finality.py
```

### Funded inspection after deployment

The [inspection report](sdk-inspection-finality.json) covers three fresh
deployments and one funded call per deployment. For each seed, the
[Rust caller](../../runtime/tests/sdk_initializer_finality/call.rs)
compares the deployment receipt with the current ledger snapshot and
checks the installed verifier against the key generated from the pinned
circuit. With permission granted, the native execution must return
the original UInt16 amount.

Before broadcast, the [statement check](../../runtime/tests/sdk_initializer_finality/verify.rs)
uses the ledger's binding field from the sealed intent. It independently
reconstructs the return commitment and 38 Impact fields. The installed
verifier checks the V4 proof with the pinned K9 parameters and the
ledger parameters. Under the pinned parameters, changing any one of the
40 fields must invalidate the proof. The six receipts identify the
included transactions. Each finalized successor matches a separately
computed state with only the spent cell changed to true.

The two [refusal checks](../../runtime/tests/sdk_initializer_finality/refusal.rs)
per seed run locally against finalized state. The first denies permission
before the call. The second requests another permitted inspection after
the spent flag changes. In each case the native checker must reject the
preimage. A control changes only the failing guard's reads on a copy of the
preimage and requires all eleven groups to pass. Neither
refused attempt reaches funding or broadcast.

The generated TypeScript codec supplies the constructor frames. Rust
prepares and submits the inspections. These development samples leave
the broader ABI and release requirements open.

```sh
python3 -B tests/test_sdk_inspection_finality.py
source scripts/noctium-dev-env.sh
python3 -B scripts/proofs/replay-sdk-initializer-finality.py --inspect --preflight
python3 -B scripts/proofs/replay-sdk-initializer-finality.py --inspect
```

### Generated inspection client

The [Node replay](sdk-generated-inspection-finality.json) runs the
[generated client driver](../../sdk/typescript/test/generated/inspect-live.mjs)
against a fresh Ledger 10 node. For seeds 0, 19 and 65535, Rust reconstructs
the initial state from the generated deployment request and compares the
result with the tagged action. The generated public arguments drive both
refusals and the successful inspection. Rust checks the proof, submits
the accepted transactions and reads both cells from each finalized receipt
through the native ABI. A wrong plan digest or state digest must fail.
The client reads the last accepted snapshot after each refusal.

Node checks the returned amount and spent flag before reporting success.
Each transcript digest covers the address, seed, deployment and call
inclusions, state hashes, refusal reasons and decoded result. The auditor
reconstructs the digest from the two receipts and expected sequence.
The SDK receipt identifies the inclusion block. The report also records
the later finalized head. Attempt IDs stay local to the test.

The six file hashes identify the compiled binding, the test driver,
two package manifests and the SDK entry and binding modules. This
development evidence covers a test transport on Node. Production host
support for non-unit submissions and browser execution are outside this run.

```sh
source scripts/noctium-dev-env.sh
python3 -B scripts/proofs/replay-sdk-initializer-finality.py --generated --preflight
python3 -B scripts/proofs/replay-sdk-initializer-finality.py --generated
```

### Installed inspection bundle on Node

There is no Ledger 10 run yet, on Node or in Chrome. The
[driver](../../sdk/typescript/test/replay_browser_inspect.py) runs a browser-targeted module in
Node. It compares the installed package with the [recorded build](typescript-sdk-replay.md#independent-builds-for-the-pair-runs).
TypeScript emits all 65,536 constructor frames. Rust reconstructs the three deploy actions, with
the seeds 0, 19 and 65535, and verifies each successful inspection proof. The SDK checks the
result and both state cells after permission denial, acceptance and a second refusal after
spending.

The audit rejects reuse of transaction, extrinsic or block identities. The three transcript
digests bind each pair of inclusions to its seed, result and both refusal reasons.

The following commands run without a browser. Set `prepared` to the
prepared SDK directory. Only the last command starts a
disposable ledger.

```sh
python3 -B sdk/typescript/test/replay_browser_inspect.py --preflight "$prepared"
python3 -B sdk/typescript/test/replay_browser_inspect.py --live "$prepared"
```

The separate Chrome transport has process and protocol tests with a
stand-in executable. The earlier browser test triggered a macOS Keychain
prompt and stopped. The revised launcher selects a disposable profile and
mock keychain. No funded Chrome inspection result or release credit follows
from these tests.

### Pair and caller conformance

The [witness proof](sdk-pair-witness-conformance.json) and
[argument proofs](sdk-pair-arguments-conformance.json) start from projected
pair fields and a supplied callback reply. Each successful call requires
the reply amount to equal the public expectation and the reply flag to be
true. The private request need not equal the reply. The source helper
discloses a pair and stages the final cache write. PairWitness returns
no SDK value. PairCallArguments returns the expected amount and requires
the caller to authenticate the ordered request amount and flag.

The [witness](sdk-pair-witness-readback.json) and
[argument](sdk-pair-arguments-readback.json) replays each cover 256 public
amounts times 512 requests. Both generated clients produced the same
131,072 input frames as Lean. Rust verifies the actual callback,
completion and native transcript. PairWitness keeps both request fields
private. PairCallArguments puts them in the call header. Each check
compares the aligned successor cell, reads the tagged snapshot through
the [native getter](typescript-sdk-replay.md#reading-cells-from-plans-with-shared-bindings)
and sends the result and state through the corresponding client.

The [caller proofs](sdk-caller-conformance.json) cover a projected wire
value, canonical decoding, refusal and claim inspection. Source agreement
requires HashAgrees. A continuation requires a checked linked tape.
The [runtime sweep](sdk-caller-readback.json) fixes the opening at 101 and
route bytes at 0 through 31. For all 131,072 combinations of request
amount, flag and expected return, Rust checks a single claim, its target,
selector and ledger commitment, the four private fields, no return fields
and the unchanged route. The reference evaluator rejects foreign dispatch.
This check provides no evidence of settlement or provider authentication.

### Pair witness and caller evidence

Another trace links `PairWitness.claim` and `PairCallArguments.claim` to
[eight checked propositions](sdk-pair-arguments-elaboration.json).
The two rows share a source, manifest and quoted circuit. The reviewer
checks each binding, Impact plan and ZKIR path against its own operation.
The [source proof](../../proofs/SDKPairArgumentsElaboration.lean) recovers
the five inputs in declaration order. The [decoded comparison](../../proofs/SDKPairArgumentsFrame.lean)
checks which request fields came from the call header and which reply
fields came from the private stream. Both rows link to the same Markdown
section with the full statements and axiom lists.

The linked caller trace connects `PairCaller.forward` and `PairCallArguments.claim` to
[three checked propositions](sdk-pair-linked.json). The entries share a
compiler manifest and have distinct circuits. The
[link check](../../proofs/SDKPairNativeJoin.lean) compares the caller's
private fields with the opening, request header and return in order.
The [source proof](../../proofs/SDKPairLinkedFrame.lean) recovers the
callee environment from the decoded caller and checks the return and
ledger update. Across accepted frames, the environments agree exactly
when the caller's private fields after the opening agree. This comparison
omits the route and opening. Changing only the header breaks the link
even if both hash functions return a constant.

The [executable control](../../scripts/proofs/SDKPairLinkedFrameControls.lean)
fixes the expected amount at 7 and tries all 512 UInt8 and Boolean
headers. Both local checks pass for every header. Rebuilding the caller
for each header gives 512 successful links. Keeping the caller fixed at
amount 1 and flag false gives one.

The [pair ABI trace](sdk-pair-abi.json) checks the projected JSON fields
of both generated pair codecs. The [Lean decoder](../../proofs/SDKPairABI.lean)
requires the nominal structure identifier, ordered field names, integer
tag and maximum, canonical decimal byte and Boolean flag. Extra object
properties disappear during projection. A decoded frame keeps the provider
reply independent of the private request. The source theorem covers
`PairCallArguments.claim` and requires the reply amount to match the
public amount and the reply flag to be true for success.

The frame check requires the callback argument to equal the private
request. The TypeScript dispatcher checks the name, operation, capability
and argument shape. The callback receives a different well-typed
argument when the test transport supplies one. The dispatcher alone
does not enforce equality. The
[generated client comparison](../../sdk/typescript/test/pair-abi.sh)
runs during boundary replay with `NOCTIUM_SDK_BOUNDARY_REPORT` set.
It compares all 512 pair encodings and 22 malformed wire values against
Lean using fresh bindings and a source build of the SDK.

The [provider trace](sdk-pair-provider.json) checks the route and request
reference in the declared helper and the two assertions before the
private stage. The [schedule proof](../../proofs/SDKPairProvider.lean)
compares decoded frames with the same public input. The provider sees
both request and reply, even on failure. Its observations agree exactly
when both pairs agree. The staged journals agree exactly when both calls
succeed or both fail. Erasing the stage preserves the callback and removes
the invocation write. These statements describe the extracted schedule
with one authorized provider and an initially empty journal.

The [Lean control test](../../scripts/proofs/SDKPairWitnessControl.lean)
records and replays all 512 requests with expected amount 14 and replies
(14, true), (13, true) and (14, false). It compares each recorded callback
and journal with the model, then checks replay after stage erasure.
The [Rust comparison](../../runtime/tests/pair_callback_identity.rs)
uses the same 1,536 cases on each of the two generated control plans.
A valid reply discloses the pair and stages only `cache/last = 14`.
Neither invalid reply stages a value or yields a private completion.
A separate test crosses request IDs between two pending calls with the
same attempt and schema. Each call rejects the other reply without
changing the pending request or journal, then completes with its own
reply. These tests exclude archive installation, transport authentication
and settlement.

The [pending response model](../../proofs/SDKPairPending.lean) starts
after Rust deserializes a typed reply. It assumes one pending pair request,
matching host state, sufficient resources and the required permissions.
A rejected reply leaves the call waiting. A matching `provider_failed`
error ends the call immediately. A well-formed pair moves the call to
`ready`, where the next advance checks the amount and flag. Later replies
cannot change the result or add a write. The model covers any sequence
of rejected replies before a valid response and any later duplicates.

The [Lean driver](../../scripts/proofs/SDKPairPending.lean) generates
84 sequences for each Rust plan. Each of four final replies follows either
an empty prefix, one of 18 malformed or crossed replies, or all 18 in
forward or reverse order. The runtime checks the pending request, private
arguments and trace after each refusal, then checks duplicate responses
before and after advance. The Rust pair decoder rejects extra object
members, including nested ones. The TypeScript codec projects declared
properties and ignores extras. Neither the model nor the comparison
establishes durable storage behavior.

The [staged-refusal trace](sdk-scalar-staged-refusal.json) adds a supporting
ScalarWitness proposition in [SDKScalarStagedRefusal.lean](../../proofs/SDKScalarStagedRefusal.lean).
After two cache reads, a failed lookup stays in the recorded tape. Replay
preserves the failure, drops the diagnostic stage and supplies no circuit
inputs. Evaluation stops before transaction preparation, so finality handoff
leaves the store unchanged. The model assumes the stated cache success and
lookup failure. It does not prove callback behavior; the Node and Chrome
tests cover those host callbacks. The
[checker](../../scripts/proofs/check-sdk-scalar-staged-refusal.py) verifies
the retained report, sources and exported theorem closure.

The [pending lookup trace](sdk-scalar-pending-lookup.json) checks five
theorem roots for a projected ScalarWitness interruption. The first lookup
follows two acknowledged cache replies. Under the replay gates, production
replay exhausts that prefix at the lookup and supplies no journal, staged
state, completed witness inputs or circuit frame. A premature success label
fails the required binding check. The driver distinguishes the prefix from
a terminal provider refusal, which records a third event, and from a
successful five-reply replay. The model covers witness replay. Host
cancellation and cleanup require separate evidence.

The [compiler agreement trace](sdk-scalar-compiler-agreement.json) checks
the circuit produced by replay admission for the typed scalar fixture.
[Lean](../../proofs/SDKScalarCompilerAgreement.lean) shows why the comparison
preserves each circuit field except the generated name. The frontend
quotation and admission run the same lowerer. The comparison uses the
quoted ledger effects. Its execution theorem assumes agreement, and the
replay theorem also assumes the replay and control checks. The
[driver](../../scripts/proofs/SDKScalarCompilerAgreement.lean) runs the
agreement check and rejects changes to input order, visibility, the result,
constraints and private origins. The [export checker](../../scripts/proofs/check-sdk-scalar-compiler-agreement.py)
checks seven theorem roots in a fresh kernel. The circuit comparison and
closed compiler check each characterize their result in both directions.
The execution roots also give both directions for successful results and
ledger updates under their stated premises.

## Source translation and registration

All six operations have fixture-specific elaboration evidence. The constructor
and inspection share two [translation proofs](sdk-constructor-agreement.json).
The scalar registration trace checks a compiler replay receipt by default.
The earlier `--scalar-registration` flag leaves the output unchanged.

The [pair wrapper proofs](sdk-pair-source.json) reconstruct the two contracts
from reviewed syntax. The [registration theorem and its two corollaries](sdk-pair-registration.json)
relate the provider schedule, compiled circuit, argument order, writes and
refusals to both claims. The [execution receipt](sdk-pair-registration-replay.json)
binds the compiler check to the six artifacts per operation. The driver
compares each control plan, witness binding and ZKIR file with production
output. No durable storage commit or header authentication follows.

The [caller evidence](sdk-caller-source.json) covers the route read, unchanged
ledger and claim operands, including the selector derived from the callee
entry name. Inspection assumes a valid 32-byte route and the selected field
modulus. The reference evaluator rejects foreign dispatch.

Fresh kernels checked 14 roots across these four reports. The constructor,
pair and caller syntax drivers rejected 21, 32 and 18 changes respectively.
These checks trust the restricted decoders. They leave general compiler
correctness, caller intent, deployed identity and settlement open.

## Scalar conformance

The [four theorem roots](sdk-scalar-conformance.json) connect a supplied
sequence of five replies to seven named inputs, the source call and the
checked native relation. For an arbitrary prior UInt8 total, successful
execution writes the expected amount to the cell and the final cache
entry. The SDK returns no value. The [refusal theorem](../../proofs/SDKScalarConformance.lean)
excludes successful transitions for each conforming rejected request.
Malformed projections admit no conforming request.

The [offline replay](sdk-scalar-readback.json) covers all 65,536 pairs
of expected amount and private seed. The generated client and Lean
emit identical public and private records and five reply values per pair.
Rust checks the callback order, arguments and staged cache, then compares
the private transcript after preparation with the seed followed by all
five replies. The circuit check and native cell reader run on each row.
The client decodes the empty result and reads the successor total.
Separate controls replace each reply individually. The three cache
errors leave the same request pending. Either wrong lookup fails the
call. No refusal produces a private completion.

The role covers the pinned fixture and supplied replies. The JavaScript
transport runs locally. The proof assumes the checked control, plan,
relation and field modulus. Provider authentication, prior state
authentication and settlement need separate evidence.

## ScalarWitness source and successive calls

The [source reconstruction](../../proofs/SDKScalarSourceReconstruction.lean)
builds the seven inputs, their origins, the UInt8 cell and the single
`total := result` write independently of the quoted entry's effects.
The [syntax check](../../scripts/proofs/SDKScalarSourceReconstruction.lean)
parses the direct witness export and contract declaration from
`tests/WitnessSource.lean`.
A [fresh kernel replay](sdk-scalar-source-reconstruction.json) checks five
theorems covering the declaration, execution, acceptance, refusal and the
distinction between a rejected execution and a missing entrypoint. The
result concerns this source fragment. General parsing and lowering
preservation still require separate evidence.

The [body decoder](../../scripts/proofs/SDKScalarBody.lean) reads the
provider signatures, helper, claim and export from the same source file.
The [reconstructed program](../../proofs/SDKScalarBody.lean) includes
both calls to `fetch`, their arguments, the private key and stage order.
A [separate kernel check](sdk-scalar-body.json) establishes equality
with the typed program, the extracted schedule and both success and
refusal equivalences for the selected field and UInt8 ledger. Lean's
parser and this restricted decoder remain trusted. These four supporting
theorems add no release credit.

The [host input model](../../proofs/SDKScalarHostInputs.lean) selects
the public and private fields, checks BigInt bounds and callback presence,
and validates the seed and five replies before decoding the ordered frame.
The [eight checked propositions](sdk-scalar-host-inputs.json) include
the relation to the decoded native successor. A separate
[generated-client test](../../sdk/typescript/test/scalar-host-inputs.mjs)
exercises all 256 byte values and rejects 19 malformed inputs or dispatches.
The model assumes stable own properties, callback outputs, sites and keys.
Getters, proxies, transport authentication and equivalence with JavaScript
and Rust execution stay outside this proof.

The offline report now links all 17 source, body and host input
propositions to ScalarWitness alone. Each trace requires the selected
entrypoint, fixture source, six artifact identities and its own model,
proof and report digests. Changing any of those inputs invalidates the
join. The four registered proof roles stay unchanged.

The [continuation theorem](../../proofs/SDKScalarContinuation.lean) starts
at any private revision with room for two updates. The first authorized
claim writes 14. The next starts from public total 14 and writes 18.
Each successful exchange increments the revision once. A third attempt
using the second call's base receives a conflict and leaves both writes
and both successful receipts intact. Each invocation stages 1 before
reading `cache/last`. The new witness reads its own stage.

The theorem assumes checked artifacts, valid replies, fresh distinct
attempts, host authorization, binding to the same namespace and atomic
compare-and-exchange with retained receipts. The host must link each
receipt to its execution and check the same deployment address across both
calls. The [driver](../../scripts/proofs/SDKScalarContinuation.lean)
checks bases 0, 1 and the largest base with room for both commits, plus
exhaustion with room for only one. These checks cover a logical store.
The [worker replay](typescript-sdk-replay.md#restarting-a-worker-with-a-saved-contract)
checks actual persistence and finality separately. Both results supplement
the operation reports without changing the release policy.

The [second-call recovery model](../../proofs/SDKScalarSecondRecovery.lean)
starts from a durable Submitted entry. Interruption at Accepted leaves
the first private write intact. A fresh observation and two retained
acknowledgements precede the exchange for 18. Reloading the committed
entry uses the cached receipt without another exchange. The
[driver](../../scripts/proofs/SDKScalarSecondRecovery.lean) checks the
three theorem statements and four schedules. The host supplies authenticated
bindings and fresh receipt evidence. The model assumes serialized access,
retained receipts and final runtime acknowledgement. The model alone
establishes no interruption behavior in a running worker.

## ScalarWitness registration and translation checks

Run the [full replay](../../scripts/proofs/replay-sdk-scalar.sh) in a new
directory to check the compiler and kernel together. The
[registration checker](../../scripts/proofs/check-sdk-scalar-registration.py)
runs both source decoders and the [compiled claim](../../scripts/proofs/SDKScalarRegistration.lean).
It checks the six emitted files against the selected edition, compares the
bound plan with the emitted control, then rechecks the inputs after the
kernel audit. The public circuit and call names alone miss a change from
the private seed to the public argument or a change to the first reply
for the last private write. The bound plan check rejects both changes.

The [kernel record](sdk-scalar-registration.json) establishes an equivalence
between the [registration check](../../proofs/SDKScalarRegistrationModel.lean)
and its preservation conditions. The separate executable establishes the
check succeeds. The kernel does not evaluate the partial compiler. A
standalone audit with a caller-supplied model digest establishes neither
model identity with the reviewed fixture nor compiler success.

For this entrypoint the [proof](../../proofs/SDKScalarRegistration.lean)
covers the ordered inputs, both provider calls, pending and failed
invocations, the staged writes and the public total under the selected
field and byte bounds. Source parsing and the restricted decoders remain
trusted. Provider execution and durable storage need their own checks.

The [replay receipt](sdk-scalar-registration-replay.json) binds the successful
compiler check to both syntax reports, six artifacts, and the kernel record.
Offline coverage checks the retained receipt and any supplied replay copy.

Both registration receipts name the commit, compiler digest and target of their
run. The kernel record of the scalar registration names its commit. The replay reads them from Git and the checkout, and refuses uncommitted
changes outside `docs`. Only the commit of a new replay may differ from the
retained receipt. After a change of the program or the compiler, the replay stops
at the old file and keeps the new one in its work folder: `report.json` for the
kernel record, `replay.json` for a receipt. Read it, copy it over the retained
file, set `REPORT` or `REPLAY_RECEIPT_SHA256` in the checker, commit, and run the
replay again.

To inspect the theorem and receipt alongside the six operations,
use the report directory from the full replay.

```sh
python3 -B scripts/proofs/sdk-operation-coverage.py "$report" --policy sdk-development-v1 --format markdown
python3 -B tests/check-sdk-registration-coverage.py "$report"
```

This offline view checks source and artifact identities. It does not
execute the compiler. Both policies keep the same roles and gates.

The [translation validator](../../proofs/SDKScalarGeneral.lean) covers a
family of two-declaration programs under a fixed seven-byte interface,
five ordered replies and a single public write. Its [five kernel
theorems](sdk-scalar-general.json) relate the normalized expression and
source execution to the compiled invocation for admitted programs. The
[driver](../../scripts/proofs/SDKScalarGeneral.lean) varies two predicates
and the return expression across 24 programs. It checks 24 successes,
120 refused invocations and 120 mismatched compiler results. A successful
invocation must match the whole ledger. A compiler failure cannot count
as a refused invocation. Private writes, native execution and general
frontend preservation fall outside this result.

## Recorded callbacks and SDK fields

The [tape proof](../../proofs/SDKScalarTape.lean) projects events from
Lean's production witness recorder into the SDK frame. It copies the
site, provider, operation, capability, private key, seed argument and reply.
The record order determines callback order. The projection omits event
ordinals, declaration paths and declared result types.

A pure provider gives the same answer to three identical cache requests
and the same answer to both lookups. Under those assumptions the proof
connects the recorded frame to the [host fields](../../proofs/SDKScalarHostInputs.lean)
and selects the control from the actual bound claim. A rejected first
cache reply leaves no recorded events. The control waits with one local
write. The [handoff proof](../../proofs/SDKScalarAssertionRecording.lean)
rules out a frozen batch or a changed store on this path. A wrong lookup
leaves five recorded events. Decoding succeeds and the assertion fails.

The [driver](../../scripts/proofs/SDKScalarTape.lean) checks 12 invocations.
For each complete tape, nine changes to routing, replies or ordering must
prevent decoding. Changing the last reply to another byte must change the
decoded request. The [six kernel statements](sdk-scalar-tape.json) concern
the Lean projections. They exclude arbitrary tape authentication, host
execution, stateful providers and durable storage.

The [successful replay theorem](../../proofs/SDKScalarSuccessfulReplay.lean)
connects independent host replies to a pure provider. Under the checked
replay and control gates, a decoded host request freezes the expected
batch exactly when a pure provider records the same frame and replays
the expected execution. The provider is a witness to the result. The
theorem makes no assumption about the host repeating an answer.
The [driver](../../scripts/proofs/SDKScalarSuccessfulReplay.lean) checks
three input pairs, each with a successful frame, a change to either
lookup and a change to the last cache read. The replay script exports
this theorem for a separate kernel check. Host execution and durable
storage stay outside the statement.

## Independent callback replies

The [bound control proof](../../proofs/SDKScalarIndependentReplies.lean)
allows both lookups to answer independently for the same seed. For any
conforming host frame, completion with the expected frozen batch requires
three reads of one and two replies equal to the expected byte. If the
reads match but either lookup differs, control fails with no invocation
writes and preserves every supplied store. Two wrong replies count as a
first mismatch. This classification concerns supplied values, without
requiring a single pure provider to produce them.

The [driver](../../scripts/proofs/SDKScalarIndependentReplies.lean)
exercises all 32 combinations of correct and incorrect replies for input
14 and seed 7. The first wrong read determines the pending site in 28
cases. Three cases reach a failed assertion and one freezes the expected
batch. The [three kernel statements](sdk-scalar-independent-replies.json)
cover the general conditions. The [installed checks](typescript-sdk-replay.md#independent-callback-replies)
exercise the host implementations separately.

## Scalar processor comparison

The [Lean driver](../../scripts/proofs/SDKScalarProcessorMatrix.lean)
executes the registered control, frozen batch and source entrypoint.
Both expected and seed range over 0, 1, 14 and 255. Each case starts
with total equal to seed. Five independent bits select a correct reply
or its successor modulo 256 in callback order. This includes wrapping
a lookup from 255 to zero. The 512 rows have SHA-256
`d26499c1c3597c4fc2af77dc6eaf347a94977083edf213abf5b4f831a980c9f5`.

| Host outcome | Callback count | Cases |
| --- | ---: | ---: |
| First staged read pending | 1 | 256 |
| First cache read pending | 2 | 128 |
| Second cache read pending | 4 | 64 |
| Lookup assertion failed | 5 | 48 |
| Completed with one frozen write | 5 | 16 |

The [native comparison](../../runtime/tests/sdk_scalar_matrix.rs)
checks the typed session trace and private arguments. A refused cache
reply leaves the same pending request and staged value. A failed
assertion permits no private completion. Successful sessions return the
expected helper inputs and final cache write. Separately, preparation
and the ZKIR preimage check accept only the 16 completed rows. The
source entrypoint receives the entire reply set and rejects pending
cases too. Only the host model distinguishes waiting from failure.

The [SDK replay](#reproduce-the-review) includes upstream proving. The [prover check](../../runtime/tests/common/scalar_matrix_prover.rs)
reuses one key pair. It submits the complete reply vector against a
valid preview even when preparation rejects those inputs. All 496
invalid assignments stopped at the upstream direct assertion during
preprocessing. For each of the 16 successes the test checked activity,
rebuilt the public statement from the binding input, commitment and
program fields, and verified the proof.

The profile retains `sdk-scalar-matrix.tsv` for the installed WASM
comparison. This bounded sample supplies no general proof of processor
equivalence, network acceptance or durability. The host and processor
checks run separately. A prepared ledger preview does not commit state.

## Pair processor comparison

The [pair driver](../../scripts/proofs/SDKPairProcessorMatrix.lean)
executes both source entrypoints with the same 128 rows. Expected and
request amount each range over 0, 1, 14 and 255. Both request flags
combine with both reply flags. Reply amount equals expected or its
successor modulo 256. Prior total equals request amount. The TSV digest
is `e7c0438c70716107430f2fc44a622d3db777d9df479a950d30039bf105fe7d18`.

For each contract, 32 rows disclose the expected amount and a true flag,
stage one write and replace total. The other 96 fail the source constraint.
The [Rust test](../../runtime/tests/sdk_pair_matrix.rs) checks the typed
session and the prepared transcript independently. Preparation alone
can produce a preview for an invalid reply. The preimage check and
[upstream prover](../../runtime/tests/common/pair_matrix_prover.rs)
must refuse those replies. The test also changes only the private
reply in an otherwise valid preview.

The successful proofs use separate pinned key pairs. PairWitness
keeps the request private in the transcript and has an empty call
header and return. PairCallArguments commits to amount then flag and
returns the expected amount. The test reconstructs each commitment
and public statement before verifying the proof. The [installed WASM
test](../../sdk/typescript/test/pair-processor-matrix.mjs) checks the
generated callback and control outcome in Node. Its adapter stops
before proving. These comparisons leave general processor equivalence,
caller authentication and finality outside their scope.

Use the [pair deployment bundles](sdk-pair-deployment-replay.md#generate-the-bundles-offline)
and a directory from `prepare-replay-build.sh` with the installed SDK.
The wrapper checks the archive against the installed files and both
generated clients against the retained registration receipt before
and after replay. It builds fresh Lean policy imports in a temporary
directory. The wrapper does not notice an old library module, so run
`lake build Noctium.Frontend Noctium.Verification` first. Run from the
repository root.

```sh
bash sdk/typescript/test/check-pair-processors.sh "$work" "$w/pair-deploy-bundles"
```

## Caller and inspection processor comparison

Run the [comparison](../../sdk/typescript/test/check-caller-inspect-processors.sh)
on a prepared SDK with `NOCTIUM_REPLAY_PARAMETERS` set to the directory
containing `bls_midnight_2p9`. The wrapper recompiles the Lean policies,
checks both ordered schedules and verifies the installed archive and
operation registry before and after the native and TypeScript checks.

```sh
bash sdk/typescript/test/check-caller-inspect-processors.sh "$work"
```

The [caller evaluator](../../scripts/proofs/SDKCallerProcessorMatrix.lean)
checks two routes, three openings, two amounts, both flags and three
expected values. Lean checks the ordered hash inputs using a test digest
and refuses foreign dispatch. The [native test](../../runtime/tests/sdk_caller_matrix.rs)
checks a single claim at sequence zero, its route, selector and commitment,
unchanged state and all 36 statement fields. All 72 K8 proofs verified on ZKIR 3.2.1.
This comparison covers claim construction. It leaves hash equivalence,
callee execution and finality open.

The [constructor and inspect evaluator](../../scripts/proofs/SDKInspectProcessorMatrix.lean)
uses seeds 0, 1, 255, 256, 32768 and 65535, both spent states and both
permission values. Lean reported six successes, twelve permission
failures and six spent guards. The [native check](../../runtime/tests/sdk_inspect_matrix.rs)
uses the first accepted call to obtain spent state. It checks the initial
cells, return, successor cells and 40 statement fields. Six K7 proofs of ZKIR 3.2.1
verified. The upstream prover rejected all 18 invalid assignments during
preprocessing with a failed direct assertion. The native checker rejected
the same 18 calls with one generic error. The test infers the reason from the reads and assertion order.

The [TypeScript test](../../sdk/typescript/test/caller-inspect-processor.mjs)
checks one read and one proof request per row, six synthetic result decodes
and zero dispatches on malformed inputs. Its transport supplies fixture
responses. The native verifier performs the proof checks.

## Retained deployment identity

The [constructor verifier](../../scripts/proofs/check-sdk-finalized-identity.py)
joins the registry, schema, binding, plan, inspection circuit and installed
verifier digest to the deployment actions for seeds 0, 19 and 65535. The
deployment, inspection and generated inspection reports come from separate
disposable chains. Each report has its own digest. A deployment in one run
does not supply a call receipt for another run.

The [scalar verifier](../../scripts/proofs/check-sdk-scalar-deployed-identity.py)
checks the six artifacts against the [cold rebuild](sdk-module-rebuild-2026-12-18.json)
and compares the regenerated state identities with the audited receipts of the signed SDK run
and the signed run of the [four native hosts](native-k7-audit.md). Without both signatures the
deployed identity stays open. The operation profile distinguishes the compiler metadata digest
from the bundle manifest digest.

The [pair replay](sdk-pair-deployment-replay.md) rebuilt the three
authenticated bundles and deployed the two claims before the caller.
The [retained report](sdk-pair-finality.json) binds the caller route
to the finalized PairCallArguments address. The deployment run submitted no calls. On a separate ledger the
[funded PairWitness replay](sdk-pair-deployment-replay.md#funded-pairwitness-call)
verified a call and recovery after a dropped submission acknowledgement.
The [composed call](sdk-pair-deployment-replay.md#funded-caller-and-callee)
links PairCaller and PairCallArguments to one inclusion and two snapshots.
Both operations cite one run and one [record](sdk-pair-callee-recovery.json).
PairCaller carries its deployments, its public call and the result of the
separate reader. PairCallArguments also carries the recovery, one private
commit and zero terminal exchanges, and the run with a killed writer.
A record of another target is refused.
The proof count and release gates stay unchanged.

Offline checks trust the original nodes for finality and the retained runs
for key generation. They do not establish current canonical blocks, public
network identity or the deployment release gate.

## Agent reviews of the development policies

Six agents separately reviewed the source, specification, admitted inputs,
observer and proof scope. A further agent read the changes through the
[reviewed revision](sdk-policy-reviews.json) and found no mismatch within
those scopes. No human or outside review is recorded. The coverage
checker verifies the review file, exact profile, functional and privacy
declarations and supporting files. The existing profile verifier checks
the source and proof provenance. A changed review or supporting file
stops both policies before ledger replay.

The reviews found no mismatch within the specified scopes. For example,
two PairCallArguments requests with different flags can expose different
headers even when successful source outputs agree. PairCaller covers
claim inspection. The source evaluator rejects foreign dispatch. The
constructor codec projects the seed from an object before validation,
whereas the native argument decoder expects exactly one field.

These agent reviews cover development fixtures. The published profile
bytes and their four missing release gates per operation stay unchanged.
The reviews do not authorize a release. Run the focused checks with
`python3 -B -m unittest discover -s tests -p test_sdk_policy_reviews.py`
and the full CLI checks with
`python3 -B tests/check-sdk-operation-coverage.py "$report"`.

## Gate records

Each proof profile lists its open gates as fixed text. A
[gate record](sdk-gate-records.json) can close one of those gates for one
operation without changing the pinned profile.
[sdk-gate-records.py](../../scripts/proofs/sdk-gate-records.py) pins the file
by SHA-256 and rejects the whole coverage run when any record is invalid.
An empty list leaves every gate open.

| Field | Content |
| --- | --- |
| `operation`, `gate` | One open gate of one operation. A second record for the same pair is an error. |
| `requirement` | The exact repair text from the current profile |
| `basis` | The kind of evidence. Each gate accepts only the kinds below. |
| `scope` | `{"network": "localnet"}`, plus `hosts` for a host record. Policy and processor records use `domain`. |
| `claim`, `excludes` | What the evidence shows and what it leaves out. Both appear in the report. |
| `identity` | Source, registry, target, proof profile and verifier key digests plus the ledger genesis. Host records add `hostSourceSha256`. All must equal the current values. |
| `evidence` | Repository paths with SHA-256 digests |

| Gate | Basis | Rule |
| --- | --- | --- |
| `policy-review` | `outside-review` | An accepted statement by an independent outside reviewer. The owner cannot sign it. The [agent reviews](#agent-reviews-of-the-development-policies) disclaim release sign-off, so the checker rejects them. |
| `processor` | `kernel-proof`, `owner-trust-decision` | Lean proofs for the stated domain with no axioms beyond the reviewed three, or an accepted decision by the owner. Bounded comparison runs have no basis here. |
| `host` | `host-runs` | A report from Node and one from Chrome. Each names the operation, host, genesis, verifier key and host source that ran. |
| `deployment` | `finalized-receipts` | At least one settled receipt report that this coverage run already validated for the same operation |

The checker reads a statement but cannot confirm who signed it or replay the
Lean source it names. The reviewer who changes the record file and its pin
must do both.

A closed gate leaves the strict findings. The report lists it under scoped
gate records and strict mode prints it to stderr with its scope and
exclusions. `releaseApproved` stays false. A localnet record makes no claim
about a public network or a release. `verify-proof-profile.py` ignores gate
records, so its `--require-gate` option still reports the gate as missing.

Run `python3 -B -m unittest discover -s tests -p test_sdk_gate_records.py`
for the rejection cases.

## Read the findings

The two SDK policies use the eight role names from the
[Foundation profile](../../profiles/foundation-source-v1.json). The Foundation
operation list and its 18 strict findings stay separate.

| Operations | Recorded evidence | Missing roles |
| --- | --- | ---: |
| TypedWitness.ScalarWitness.claim | Fixture identity, source functionality, successful source privacy, decoded soundness and completeness, scalar ABI agreement, fixture elaboration, retained local deployment | 0 |
| TypedWitness.PairWitness.claim | Fixture identity, source functionality, successful source privacy, decoded soundness and completeness, scoped ABI agreement, fixture elaboration, retained local deployment | 0 |
| TypedWitness.PairCallArguments.claim | Fixture identity, source functionality, successful source privacy, decoded soundness with caller-supplied argument alignment and decoded completeness, scoped ABI agreement, fixture elaboration, retained local deployment | 0 |
| TypedWitness.PairCaller.forward | Claim inspection, successful digest release and both decoded directions under hash agreement, plus fixture identity, scoped ABI agreement, fixture elaboration, retained local deployment | 0 |
| ConstructorPreflight.inspect | Fixture identity, source functionality, all-outcome source privacy, decoded soundness and completeness, inspection ABI agreement, fixture elaboration, retained local deployment | 0 |
| ConstructorPreflight.constructor | Fixture identity, initialization, full seed release on success, both directions for parsed arguments and ABI readback, fixture elaboration, retained local deployment | 0 |

The registry checks the constructor initializer theorem. The constructor
row lists each Impact plan containing the initializer and each generated
binding containing the constructor input codec. For example,
`ConstructorPreflight.inspect.ts` encodes the `seedValue` argument.
The [initializer proof](../../proofs/SDKInitializerOperation.lean) starts with
a parsed argument map. The supporting ABI trace covers the fixture's
projected constructor codec. Broader ABI conformance, general elaboration,
general deployment byte correspondence and public network finality stay open. The constructor has no separate call circuit.

The [caller policy](../../proofs/SDKPairCallerPolicy.lean) exposes the route,
operation selector and commitment digest. Successful calls with a common
route and context agree exactly when the disclosed digests agree. Both
decoded directions require `HashAgrees` for the selected input. The
reference evaluator rejects dispatch. The report credits inspection only.

The [PairWitness source proofs](../../proofs/SDKPairWitnessVerification.lean)
show a typed call succeeds exactly when the reply amount equals `expected`
and the reply flag is true. Success returns `(expected, true)` and writes
`expected` to `total`. The [policy](../../proofs/SDKPairWitnessPolicy.lean)
allows the private request and reply to differ.

The [PairWitness decoded proofs](../../proofs/SDKPairWitnessOperation.lean)
use the [checked relation and Impact plan](../../proofs/SDKPairWitnessBridge.lean).
With the selected field modulus, typed private pairs and one prior UInt8 cell,
acceptance in the decoded model implies source success. Both the plan input
and the proposed write must equal `expected`. Each successful source call
admits a matching execution in the model. The reviewer checks separate model
and proof export hashes for each operation’s source and decoded roles.

The [PairCallArguments source proof](../../proofs/SDKPairArgumentsVerification.lean)
selects the request amount then flag as call arguments. Two private input
slots carry the provider reply. Success discloses `(expected, true)` and
returns `expected` as a UInt8.
The [decoded soundness proof](../../proofs/SDKPairArgumentsBridge.lean)
requires `HeaderMatches`. The caller must supply header values in the order
selected by the source. Completeness constructs a matching header from the
source request. The proof leaves commitment computation and caller linkage
open. The privacy observer excludes call arguments and commitments.

The three witness privacy proofs compare successful calls with the same public
input, starting ledger and context. They exclude failures and provider
traffic. Inspect covers errors too. Its public permission and both prior
ledger cells must agree. Applying the twelve decoded proofs to Midnight assumes a trusted
Lean JSON reader and processor agreement with the decoded model. Each report
lists four open gates for policy review, processor agreement, host behavior
and deployment.

The six operations have 36 development proofs and six fixture identities.
All six fixtures have local deployment identities. Four open gates on each
operation give 24 strict diagnostics.
Neither policy grants release approval.

Run `python3 -B tests/check-sdk-operation-coverage.py "$report"` to compare
both policies and formats. The tests exchange files, roles, model hashes and
proof hashes across operations. They reject reordered proof roles, changed
entrypoint indices, booleans or floats in integer fields and a missing or
misassigned `HeaderMatches` or `HashAgrees` premise.
