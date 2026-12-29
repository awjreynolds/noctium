# Typed source witnesses

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Swift, Kotlin and C/C++ hosts are paused until after 1.0.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

[Typed-witness qualification](typed-witness-qualification.md) says which hosts and proofs are checked and what still needs evidence on Ledger 10.

Noctium compiles finite Lean helper programs into a native circuit and an ordered private execution plan. Rust executes the plan. A C++ application drives the same interpreter through the C ABI. Neither path requires Node.

Witness providers supply untrusted values through explicit operation and capability declarations. A returned value grants no circuit truth, disclosure permission or ledger authority. Circuit constraints still check the resulting private inputs.

For straight-line scalar contracts, start with [the private state counter](../../examples/PrivateStateCounter.lean).
`noctium_private_state` declares wallet-owned typed cells. `noctium_witness` declares
an untrusted callback. A `noctium_witness_circuit ... where` body reads private
cells, states acceptance conditions with `assert`, and stages updates through the
same Rust execution plan described below. `assert` creates circuit constraints,
not Lean theorems. A private read or calculation needs no `disclose`. A public
result derived from either needs explicit release.

This source form supports Native, Bool, bounded UInt and Bytes32 values, with Unit
callback arguments and results. Typed callbacks and private cells also support `JubjubScalar`
and `JubjubPoint`. The `.observations.json` records authored proof conditions
separately from generated validity checks for source review. Composite curve
schemas and structured source branches remain separate work.

Use `assert condition, "message"` to attach a static message to a readable
assertion. The message appears in the failed result from the local portable
`Session` witness runner, which helps distinguish assertion sites. These messages stay in the portable control plan;
they do not enter ZKIR or change the circuit relation. Native checking still
rejects a false assertion through the circuit constraints.

A provider can return a private `Secp256k1Point`
to a readable circuit. `keccak256(point)` executes inside the Rust witness
session. The native checker binds the same digest to the entrypoint return.
A reply tagged with a different curve leaves the request pending for a
corrected reply. [Typed point example](../../tests/TypedPointKeccak.lean) · [Native check](../../runtime/tests/witness_control.rs)

One circuit can read private cells of different supported scalar types. To opt
in, register `private_state.read.v1` with `argumentSchema` set to `{"key":"Key"}`
and `resultSchema` set to `"SourceCellType"`. Use the authenticated witness
plan to register each read's name, capability and exact key. Each request
reports its declared type, such as `Bool` or `UIntRange<256>`, and the runtime
validates the response against it. A host that supplies a concrete result
schema still restricts reads to that type. Declare a record cell with
`cell receipt : Payload receiptWire`. The reading circuit lists the same codec
in `using`. It receives a typed record from the host, projects checked fields,
and requires explicit disclosure at public sinks. The mixed-cell fixture reads
the record beside a counter, a flag and a Jubjub key pair. It stages a replacement
receipt and reads it back within the same invocation. The native checker rejects
an altered receipt or inconsistent scalar and point.
[Mixed-cell example](../../tests/PrivateStateMixed.lean)

The Compact reference and the mixed-cell native check match the tentative
record read within one invocation. The isolated Ledger 10 fixture adds the host
boundary: a persisted `amount = 19` seed, a completed source invocation that
is cancelled before submission, a changed native transcript rejected before
submission, and one funded accepted call. The host keeps all six proposed
private writes out of durable state until the exact call finalizes, then
commits them with one compare-and-swap. Replaying the same CAS record returns
the same receipt and revision. The initial record is a synthetic provider
response; the pre-call durable seed covers the scalar `amount` cell. The Compact
check covers the tentative read, while the native fixture covers finality and
host persistence.
[Funded host fixture](../../runtime/tests/private_record_stage_localnet.rs) ·
[Exact receipt](private-record-stage-localnet-receipt.json)

The [journal lifecycle model](../../proofs/JournalLifecycle.lean) starts
with the host's validated context. It proves by induction over successful
transitions that every staged and frozen write key stays within the original
context's grants. The same property holds for each issued compare-and-swap
request's journal. The `finishIssuedCas` wrapper requires the request from
the same state and the corresponding host reply. The underlying transition
function treats terminal events as host inputs. In the accepted example the model clears
the frozen writes and digest. Separate traces exercise cancellation,
rejection, crossed replies and failure before binding.

For execution failure before binding, `failure_drops_writes` covers any
authorized sequence of staged writes, including repeated keys. Failure
requests a journal drop. With the same validated context, `failed_two_run`
proves all reachable failed states agree and respond identically to any
common sequence of later events. Only repeated execution failure succeeds
and produces no effect. This result excludes observations before failure,
timing, host logs and physical memory erasure.

For [GuardedWitness.claim](guarded-witnesses.md#from-provider-calls-to-a-private-journal),
the handoff proof follows the selected callbacks through failure or
freeze. The general `issued_after_freeze` theorem covers every later
event sequence. If the host issues a compare-and-swap request, the
request carries the original ordered writes and digest.

The [Rust journal tests](../../runtime/src/client/host_journal.rs) show that
a failed execution refuses another write, transaction notices and access to
the journal, and that its public status does not depend on the staged value.
They check the host protocol separately from the
[mint failure observer](mint-proof.md).

For a submitted or uncertain transaction, a matching partial acceptance
changes only the phase. The frozen writes and digest stay available for
recovery. Starting from a validated context, `reachable_partial_recovery`
proves each partial outcome retains authorized writes, a transaction ID
and a digest. Execution, persistence and submission succeeded in the model.
Full acceptance and a terminal private revision are absent. In
`partial_retry_retains_write`, two partial notices after uncertainty preserve
the original `claims/used` write and a later full acceptance fails.

`partiallyAccepted_run_is_final` proves every successful sequence
of later events preserves the full state and issues no compare-and-swap
request for any request ID. Invalid events yield no step. The
[checkpoint replay](native-contract.md#finalize-and-recover-a-checkpoint-prefix)
exercises this behavior in Rust on a development ledger.

The model trusts the host's reports of persistence, submission and ledger
acceptance. Descriptor validation, digest computation and durable storage
sit outside this proof. The Rust checks below exercise the implementation
separately.

[Delayed retry](../../proofs/JournalReplay.lean) starts from one fresh write.
A retained receipt survives any sequence of later compare-and-swap requests.
A retry with the same attempt, transaction and digest returns the first
committed revision without changing the current store. The host must
authenticate the journal digest and retain receipts. A conflicting store
result alone does not establish a valid host reply. Acknowledgment requires
the pending identity and a valid revision distinct from its base.

The [Rust journal tests](../../runtime/src/client/host_journal.rs) lose the first
acknowledgment at r1, commit another value at r2, then cross the second
reply into the first request. The pending journal survives the mismatch.
The correct retry receives r1 and leaves r2 and its value intact.
The tests use a simulated store. Run these checks locally.

```sh
lake build Noctium.Witness.HostCasCorrelation
lake env lean proofs/JournalLifecycle.lean
lake env lean proofs/JournalReplay.lean
lake env lean --run tests/HostCasCorrelation.lean
cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --lib client::tests::host_journal
```

Declarations describe access requests. The host still grants storage permissions.
Generated keys use `noctium/<qualified-schema>/<field>`. Grant a schema with
the slash-terminated prefix `noctium/<qualified-schema>/`, or selected exact keys.
The commit capability must cover every staged key.

The counter reads the public ledger count and checks the requested increment.
Entrypoint bindings describe those public transcript inputs separately as
`ledgerInputs`. Supply only the original circuit arguments to source execution.
Native execution obtains ledger read values from its admitted contract state,
not from witness callbacks or caller-supplied source arguments. Multi-operation
proof and accepted-state qualification remains tracked in
[current-state integration](https://github.com/awjreynolds/noctium/issues/67).

[`tests/WitnessSource.lean`](../../tests/WitnessSource.lean) contains the source examples. They cover scalar calls, nominal composite arguments and results, repeated helpers, Unit and empty nominal results, private reads, staged writes and rejected disclosure. The scalar example stages `cache/last = 1`, reads the staged value, calls a helper twice, checks the replies against a public value and stages the final result.

A typed callback declared as `echoUnit(emptyArg : Unit, seed : Native)` receives
`default(Unit)` in the first logical position as `{"kind":"unit"}`. Unit uses
zero circuit fields. The paired fixture checks the Unit and Native arguments
against Compact and rejects a Bool in the Unit position.
[Lean source](../../tests/ReadableUnitBindings.lean) · [Native replay](../../runtime/tests/readable_unit_bindings.rs)

[`tests/WitnessDisclosure.lean`](../../tests/WitnessDisclosure.lean) checks direct and helper-mediated leaks. Disclosing constants inside a branch does not disclose its private witness guard. The host plan requires explicit disclosure of the guard itself.

Use `default(Payload receiptWire)` in a readable witness circuit whose
`using` clause lists `receiptWire`. Noctium builds the typed zero leaves
from the checked codec layout and reconstructs the logical return value.
The fixture covers a record, a vector of records, an absent Maybe with
a record payload, and an Either with both fields defaulted.
[Composite defaults fixture](../../tests/CompositeDefaults.lean)

Use `some(record)` to retain the checked payload and set `is_some`. Use
`none(Payload receiptWire)` for an absent value with the payload's typed
defaults. A public return containing a private payload requires explicit
disclosure. [Composite Maybe fixture](../../tests/CompositeMaybe.lean)

`Helpers.Wire.maybe` builds a named Maybe codec from the payload codec.
Use the resulting codec for a `Payload` argument. The host and circuit
check the tag and every field against the declared types. A supplied
false tag retains the supplied payload, matching the Compact call ABI.
The fixture returns the exact record and writes its tag to a Bool cell.
[Lean fixture](../../tests/CompositeMaybeInput.lean) · [Compact fixture](../../tests/compact/composite-maybe-input.mjs)

`either(isLeft, leftValue, rightValue)` evaluates the three arguments once
in order. A true tag retains the left payload and supplies the right
payload's typed default. A false tag retains the right payload and
supplies the left payload's typed default. The return layout orders
`is_left`, `left`, and `right`. Public returns still require disclosure
for private inputs that flow into them.
[Composite Either fixture](../../tests/CompositeEither.lean)

`Helpers.Wire.either` builds a named Either codec from the two arm codecs.
Caller-supplied values retain the tag and both checked arms, matching the
Compact call ABI. The fixture returns the same ordered record and writes
its tag to a Bool cell. [Lean fixture](../../tests/CompositeEitherInput.lean) · [Compact fixture](../../tests/compact/composite-either-input.mjs)

The CI artifact check runs the native Maybe and Either input tests against
fresh ledger and witness output, including the nested Either case below.
The optional Compact comparison uses compiler 0.38.0 at source commit
`d542da7d7b9ea109ecf73f44eca43e7bdeedcc56` and
`@midnightntwrk/compact-runtime-v2` 0.23.0. Set the two variables
to absolute paths for those installed tools. The Maybe command uses a
temporary output directory. The Either runner creates and removes its own.

```sh
set -eu
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
: "${COMPACTC:?set the absolute path to Compact 0.38.0}"
: "${COMPACT_RUNTIME:?set the absolute path to compact-runtime 0.23.0}"
"$COMPACTC" --version | grep -E '^0\.38\.0 \(d542da7d7'
test "$(node -p 'require(process.argv[1]).version' "$COMPACT_RUNTIME/package.json")" = '0.23.0'
"$COMPACTC" --feature-ledger-10 --skip-zk tests/compact/CompositeMaybeInput.compact "$scratch/maybe"
mkdir -p "$scratch/maybe/node_modules/@midnightntwrk"
ln -s "$COMPACT_RUNTIME" "$scratch/maybe/node_modules/@midnightntwrk/compact-runtime-v2"
NOCTIUM_COMPACT_RUNTIME_DIR="$COMPACT_RUNTIME" \
  node tests/compact/composite-maybe-input.mjs "$scratch/maybe"
node tests/compact/composite-either-input.mjs "$COMPACTC" "$COMPACT_RUNTIME"
```

## Either arguments with a nested Maybe

`echoNested` accepts `Either<Bool, Maybe<UInt8>>`, writes the outer
`is_left` tag to `seen`, and echoes the typed argument. The host flattens
the argument as `is_left`, `left`, `right.is_some`, `right.value`.
The typed return retains the same nested structure and values.

| `is_left` | `left` | `right.is_some` | `right.value` |
| --- | --- | --- | ---: |
| true | false | true | 255 |
| false | true | false | 17 |
| false | true | true | 0 |

The caller-supplied right arm retains 255 when the left arm is selected.
When the right arm is selected and its Maybe tag is false, the supplied
17 remains in the echo. Validation applies to every supplied field. A
string in place of the nested Bool tag and a UInt8 payload of 256 both
reject at the host boundary before native preparation.

The same [shared cases](../../tests/compact/composite-either-nested-maybe-cases.json)
run against Compact 0.38.0 (`d542da7d7`) / Runtime 0.23.0 and the native
Ledger 9.1.0.1 / ZKIR 3.2.1 checker. The Compact runner compares generated
contract behavior with `--skip-zk`. The native run checks the emitted
relation, ordered arguments, typed echo, and ledger Bool update.

```sh
set -eu
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/either-nested-maybe.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
node tests/compact/composite-either-input.mjs \
  "$COMPACTC" "$COMPACT_RUNTIME"
lake env lean --run NoctiumMain.lean compile tests/CompositeEitherInput.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output "$scratch/native"
NOCTIUM_COMPOSITE_EITHER_INPUT_DIR="$scratch/native" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --test composite_either_input -- --ignored
```

## Nested Either returns through C++

`NestedEitherReturn.choose` returns either an optional UInt8 or Bytes4. A
host-only typed control emitter keeps the return structure for the linked
C++ control API. The focused C++ test begins a session, advances it, copies
and frees the result token, and frees the session for each of three inputs.
The full ABI v1 result matches the pinned Compact cases: left None carries
`false` and `0` with four zero bytes, left Some carries `true` and `255`
with four zero bytes, and the right arm carries bytes `[1,2,3,4]` with
an inactive left None. A three-byte memo and UInt8 `256` each reject at
`noctium_control_begin` with a zero session token.

[Emitter](../../tests/NestedEitherCppControl.lean) ·
[C++ test](../../runtime/tests/nested_either_control_cpp.cpp)

## Nested Maybe returns

The paired `Maybe<Maybe<UInt8>>` case uses `some` and `none` at both
levels. The outer `none` carries a canonical absent inner Maybe. A
present outer with an absent inner keeps the outer tag. A present
inner value of zero stays distinct from either absent case.

| Outer input | Inner input | UInt8 input | Outer tag | Inner tag | Payload |
| --- | --- | ---: | --- | --- | ---: |
| false | true | 255 | false | false | 0 |
| true | false | 255 | true | false | 0 |
| true | true | 0 | true | true | 0 |
| true | true | 255 | true | true | 255 |

The native return binds these three fields in order and reconstructs a
typed `result`. Replacing the prepared payload of 255 with 254 changes
the call commitment and fails the emitted ZKIR relation check. The test
uses Ledger 9.1.0.1 / ZKIR 3.2.1 and compares generated Compact 0.38.0
(`d542da7d7`) contract behavior under Runtime 0.23.0. Compact compiles
`inspect` as a pure entrypoint and emits no proving relation for this case.
[Lean fixture](../../tests/NestedMaybeUInt.lean) ·
[Compact reference](../../tests/compact/nested-maybe-uint.mjs) ·
[Native check](../../runtime/tests/composite_maybe.rs)

```sh
set -eu
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/nested-maybe-uint.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
node tests/compact/nested-maybe-uint.mjs \
  "$COMPACTC" "$COMPACT_RUNTIME" > "$scratch/compact.json"
lake env lean --run NoctiumMain.lean compile tests/NestedMaybeUInt.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output "$scratch/native"
NOCTIUM_NESTED_MAYBE_UINT_DIR="$scratch/native" \
NOCTIUM_NESTED_MAYBE_UINT_COMPACT="$scratch/compact.json" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --test composite_maybe \
  nested_maybe_uint_preserves_tags_defaults_and_result_binding -- --ignored --exact
```

### Nested Maybe with a Bytes4 payload

The Bytes4 fixture keeps the same nested structure. For input bytes
`[1, 145, 37, 255]`, outer None returns two false tags and four zero bytes.
Some(None) returns true then false and four zero bytes. Some(Some(Bytes4))
returns two true tags and the exact input bytes.

The native checker reads two tags and four byte fields. It rejects a
substituted inner tag on Some(None) and a change from 255 to 254 in the
present payload. The comparison uses Lean 4.35.0, Compact 0.38.0
(`d542da7d7`), Runtime 0.23.0 and the Rust 1.100.0 checker with
Ledger 9.1.0.1 and ZKIR 3.2.1.
[Lean fixture](../../tests/NestedMaybeBytes4.lean) ·
[Compact runner](../../tests/compact/nested-maybe-bytes4.mjs) ·
[Native check](../../runtime/tests/composite_maybe.rs)

```sh
set -eu
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/nested-maybe-bytes4.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
lake build noctium Noctium:shared
"$COMPACTC" --feature-ledger-10 --skip-zk tests/compact/NestedMaybeBytes4.compact "$scratch/compact"
mkdir -p "$scratch/node_modules/@midnightntwrk"
ln -s "$COMPACT_RUNTIME" "$scratch/node_modules/@midnightntwrk/compact-runtime-v2"
cp tests/compact/nested-maybe-bytes4.mjs "$scratch/"
node "$scratch/nested-maybe-bytes4.mjs" "$("$COMPACTC" --version)" > "$scratch/compact.json"
.lake/build/bin/noctium compile tests/NestedMaybeBytes4.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output "$scratch/native"
NOCTIUM_NESTED_MAYBE_BYTES4_DIR="$scratch/native" \
NOCTIUM_NESTED_MAYBE_BYTES4_COMPACT="$scratch/compact.json" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --test composite_maybe \
  nested_maybe_bytes4_matches_compact_and_binds_the_result -- --ignored --exact
```

## P-256 Maybe identity tags

`Some(generator)`, `Some(identity)`, and `None` share one
`Maybe<Secp256r1Point>` layout. The last two carry the same canonical
identity point, `x = 0`, `y = 0`, `identity = true`. Their tags differ:
Some(identity) is true and None is false. The pinned Compact 0.38.0 / Runtime
0.23.0 oracle and the Ledger 9.1.0.1 / ZKIR 3.2.1 native relation agree on
the generator encoding and all three returns. The native host rejects a
Secp256k1 point or invalid P-256 encoding at admission. The checker rejects
an altered tag or generator payload lane.

```sh
set -eu
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/p256-maybe.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
node tests/compact/maybe-bytes-curves.mjs "$COMPACTC" "$COMPACT_RUNTIME"
node tests/compact/p256-maybe-identity.mjs "$COMPACTC" "$COMPACT_RUNTIME" > "$scratch/oracle.json"
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
lake env lean --run NoctiumMain.lean compile tests/P256MaybeIdentity.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output "$scratch/native"
NOCTIUM_P256_MAYBE_DIR="$scratch/native" NOCTIUM_P256_MAYBE_ORACLE="$scratch/oracle.json" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
    --test p256_maybe_identity \
    some_identity_and_none_keep_distinct_bound_tags -- --ignored --exact
```

## Pass a record to a witness

Declare a witness parameter with the codec that defines its layout.
The circuit lists the same codec in its `using` clause.

```lean
noctium_witness inspect(payload : Payload limitsWire, amount : UInt8) : Bool
```

A call to `witness inspect(payload, amount)` sends one typed record
followed by the amount. The host protocol preserves the record identity
and checked fields. The circuit still constrains the reply where the
contract requires a condition. The matched fixture covers a UInt8,
a Bool and four bytes, including rejection of a wrong-typed callback reply.
[Lean fixture](../../tests/CompositeWitnessArguments.lean) · [Compact fixture](../../tests/compact/composite-witness-arguments.mjs) · [Native check](../../runtime/tests/composite_witness_arguments.rs)

## Compile source

Declare `Helpers.WitnessSignature` values on `Helpers.Program.witnesses`. Each signature names its versioned operation, capability, typed parameters and result. Call a signature with `Term.witnessCall site name arguments`. Site names remain unique within each helper declaration.

Register a circuit with:

```lean
noctium_witness_circuit scalarRelation from scalarProgram entry "scalar"
```

This direct program form stores the checked circuit as a Lean value. Proofs reduce the circuit without rerunning the witness compiler. The registered circuit also works inside the existing `noctium_contract` declaration. The source program stays available to the compiler for fresh type and disclosure checks.

```sh
lake exe noctium compile tests/WitnessSource.lean --output /tmp/noctium-witnesses
```

The selected ledger entrypoint emits:

| File | Purpose |
| --- | --- |
| `TypedWitness.ScalarWitness.claim.zkir` | Actual native CALL relation, including Impact operations and `Output []`. |
| `TypedWitness.ScalarWitness.claim.impact.json` | Ordered ledger plan and source circuit schema. |
| `TypedWitness.ScalarWitness.claim.witness.json` | Public signatures, schemas, source identity and exact private-input bindings. |
| `TypedWitness.ScalarWitness.claim.witness.control.json` | Typed private execution plan bound to the CALL relation. |

Standalone circuit bindings use a separate target identity. Their public-return convention does not replace the ledger CALL relation. Host-only plans use `mode: "host"` and have no native binding. Native guarded control remains gated by its own backend work.

The companion binding file has one trailing LF. Its embedded copy in the control plan preserves those exact bytes. Hash the retained raw file, rather than a parsed or reformatted JSON object.

## Public artifacts and private values

Public bindings record original input names and schemas, declaration paths, call sites, invocation ordinals and fresh circuit leaf names. Two executions of the same helper receive separate bindings. Unit and empty nominal results still receive invocation records.

The binding contains the actual emitted relation tree. Runtime checks require a complete correspondence between original inputs, witness result leaves and declared circuit inputs. Aggregate leaves use native field encodings. A flattened Boolean leaf becomes decimal `"0"` or `"1"`; a scalar `Bool` input keeps its Boolean JSON encoding.

[`tests/CurveWitness.lean`](../../tests/CurveWitness.lean) exercises typed curve
callback arguments and results. A scalar uses a canonical decimal object. A point
uses a subgroup-checked affine-coordinate object. Each remains one logical input
in the private host protocol. The native relation expands a point into two field
inputs and retains exact coordinate roundtrip constraints. Scalars retain their
reduce/encode equality bridge. Runtime binding checks require these bridges and
reject a typed curve input relabeled as Native.

The focused ZKIR 3.2.1 check drives both callbacks, rejects a malformed point
reply, retries the pending request, and passes the completed private input map to
the native checker. This extends callback transport and equality constraints.
Additional helper cryptography, composite curve schemas and curve-valued contract
returns remain separate implementation work. Historical
witness proof claims do not extend automatically to this slice. No new keys,
proofs or deployments were generated.

[`tests/CurveHelpers.lean`](../../tests/CurveHelpers.lean) computes ElGamal
ciphertexts inside a witness-backed contract. Typed helper expressions support
scalar conversion, generator multiplication, point multiplication, addition,
negation, coordinate extraction and checked coordinate reconstruction. The Rust
control interpreter calls the same pinned curve implementation used by the
existing circuit evaluator. The runtime executes in process without Node. Every operation propagates its arguments' private origins.

The example obtains a secret key, randomness and bounded 128-bit plaintext from
private providers. Circuit constraints check key ownership, nonzero reduced keys
and randomness, and decryption. Four explicit releases publish the ciphertext
coordinates. Multiple trailing scalar outputs use an existing checked record
result. Single scalar outputs retain their format. These are source circuit
outputs, not typed native CALL returns, which remain separate work.

One ZKIR 3.2.1 source-to-host-to-native example checks the resulting ciphertext
and rejects a wrong secret key. Test randomness is deterministic. Production
randomness remains a wallet obligation. The old scalar diagnostic trace evaluator
rejects curve expressions explicitly. The native control runtime executes them.
This slice generates no keys, proofs or deployments and extends no historical
witness preservation theorem.

[`tests/HashWitness.lean`](../../tests/HashWitness.lean) keeps account and
encryption secrets in Bytes32 private cells. A private seed callback supplies the
invocation randomness, and the source stages the seed in the wallet journal.
Bytes32 is one logical host value with exactly 32 octets. Native binding expands
it into 32 range-checked field inputs. The checked aggregate bytes codec remains
a separate type representation.

Readable witness helpers support Bytes32 literals, persistent hashing of one
Bytes32 value or a bounded vector, Native field hashing, affine point hashing and
explicit degradation to the low 31 bytes as a Native field. Hashing and degradation
retain private origins. Bytes32 equality checks all 256 bits. Public circuit and
native CALL byte returns, general byte lengths and additional byte operations
remain separate work.

The example checks the account ID, derives the encryption key and separate balance
and memo randomness, verifies ElGamal decryption and recovers an ECDH memo. Seven
explicitly disclosed Native outputs publish ciphertext and memo fields. The
public account comparison intentionally makes the match observable through
acceptance. The staged seed stays on the private channel and remains tentative
until the existing journal lifecycle commits it.

One ZKIR 3.2.1 source/host/native example checks independent hash preimages,
ciphertext and memo values, reads two private byte cells, stages one update and
rejects a changed account high byte. Deterministic test seeds establish no
production freshness property. The scalar diagnostic trace still rejects byte
and curve expressions explicitly. No new keys, proofs or deployments were run.

Selected-entrypoint bundles retain optional `witnessBinding` and `witnessControl` roles together. The verifier rejects a missing member, unreferenced role, different entrypoint, changed relation, changed schema or incomplete input map. Existing bundles without witness roles keep their canonical format. An externally trusted manifest digest authenticates retained bytes. A self-hash alone supplies no source authority.

Invocation inputs, evaluated provider arguments, provider results and staged private writes travel through private channels. They do not enter the public artifact files. Host status and scheduling remain visible to the invocation controller. They are excluded from a contract-public privacy claim.

## Private state

A typed private read declares `operation := "private_state.read.v1"`, an explicit source `privateKey` and no dynamic arguments. Runtime checks the declared key, namespace, capability and key prefix. The request metadata excludes the private key value. The private argument channel carries the key and current invocation overlay.

Runtime already owns staged writes. A reply for an owned staged key must match its exact schema and newest canonical value. A wrong reply leaves the pending request and staged journal available for a valid retry. Reads of committed host storage still depend on the host storage service.

Source `stage` accepts scalar and composite values checked against the declared
cell type. For example, `stage Wallet.receipt := record(Payload receiptWire,
{amount := uint(3), okay := false})` stages a whole typed receipt. The next read
in the invocation must return the exact canonical value. Writes stay tentative
in the private journal until the authorized commit. The circuit evaluates the
staged expression. The host owns staging and compare-and-exchange.

A source-bound execution accepts journal writes only from its compiled stage statements. The public manual-stage API remains available for legacy host-policy execution. It does not add writes to a source-qualified invocation.

## Owned native handoff

Prepare the native target before running source callbacks. The target context authenticates the bundle and proving parameters, retains the initial native contract state and creates the deployment nonce once. Its address and entrypoint stay fixed throughout private execution.

Rust applications use the opaque owners in [`witness_execution`](../../runtime/src/witness_execution.rs). Prepare a real `proof::WitnessTarget`, then pass it to `WitnessExecution::from_target` with the ledger parameters that the chain reports now. The host has the frozen address before choosing its private-state namespace. `WitnessExecution::begin` combines those steps when a namespace is already available.

Drive `advance`, `private_request` and `resume_typed` until source execution completes. `prepare_proof` preserves the invocation on a rejected preparation, then transfers ownership to `WitnessProof`. After verified proving, `WitnessProvedCall` starts the separate deployment client and the source-bound CALL client through the existing driver. These types expose no mutable Runtime or replacement private-input map. The pinned proving-parameter digest also follows the invocation through proof preparation and verification.

[`runtime/tests/witness_execution_public.rs`](../../runtime/tests/witness_execution_public.rs) compiles against public crate APIs alone. Its integration test requires authenticated retained artifacts and public proving parameters, supplied through the environment. It covers source callbacks, corrected retries, invocation mismatch, changed SRS, local proving and the consuming client handoff.

## Generate a Rust witness module

```sh
lake exe noctium compile examples/PrivateStateCounter.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --bindings rust --output build/private-counter
```

Include `bindings/rust/NoctiumExamples.PrivateStateCounter.advance.rs` as a module in a crate using `noctium-runtime` and `serde_json`. Keep the module with its artifact directory so Rust resolves the embedded control file. The generated `Inputs { arg_expected: 1 }` holds original source arguments. `Inputs::from_target` starts a frozen deployment target. `Inputs::begin_contract_operation` uses an admitted current-state token. Both take the ledger parameters that the chain reports now, which set the gas of the call. Both check the exact control bytes in the authenticated bundle before calling the SDK. The packager verifies the binding embedded in those bytes.

Provider helpers such as `reply_NoctiumExamples_dnextValue` take the current request, attempt ID and Rust result value. They check the declared provider, operation, capability and result schema. The SDK still validates the pending request, attempt, argument and result values. The host supplies its own capabilities and storage services.

The module uses Rust booleans, fixed byte arrays, Unit and unsigned integers through 128 bits. Wider integers and fields use decimal strings. Jubjub values use decimal strings or a coordinate pair. Nominal aggregates and foreign values use schema-checked JSON. The host still owns private values and decides how to store them.

## Private counter recovery on Ledger 10

The [retained run](private-counter-finality.json) used the generated Rust
binding for [PrivateStateCounter](../../examples/PrivateStateCounter.lean).
The [bundle builder](../../scripts/proofs/build-private-counter-bundle.sh)
checked the source, profile, K9 parameters and verifier. The native compiler
measured 81 rows. The bundle contains eleven entries, including the
witness binding and control plan.

| Event | Finalized height | Ledger count | Wallet revision |
| --- | ---: | ---: | --- |
| Deploy | 4 | 0 | r1 |
| First advance | 7 | 1 | r2 |
| Second advance | 10 | 2 | r3 |

The [Rust test](../../runtime/tests/typed_witness_localnet/counter.rs)
starts with an absent saved cell and supplies zero for the first read.
The second invocation reads the committed value from the same namespace.
The circuit checks the increment and the public expectation. Both calls
reveal the counter values. The example makes no confidentiality claim.

After each broadcast the host drops the client before delivering the
submission acknowledgement. A new client reopens the directory journal,
recovers the same transaction and observes finality without another
broadcast. Before authorizing a private exchange, the host checks the
accepted state and verifies the call against the installed verifier key.
It reconstructs 29 Impact fields and checks the 31-field statement,
including binding and communication commitment. The verifier rejects
each changed field separately. The host checks the exact write, issues
one exchange and reopens storage to verify the value and revision.

The [replay](../../scripts/proofs/replay-private-counter-finality.py)
checks the canonical chain from the starting head, the exact extrinsic
position and the state bytes at inclusion and finality. This is a Rust
client restart on a disposable development node. The TypeScript callback
test runs separately. Neither test simulates a machine crash.

Run from the repository root with the pinned ZKIR tool, proof parameters,
offline Cargo cache and local development images available. The first
command checks the retained evidence without starting Docker. The preflight
builds a fresh bundle and test binary. The last command uses loopback port
39944 for an isolated node and removes its temporary journal on exit.

```sh
python3 -B tests/test_private_counter_finality.py
source scripts/noctium-dev-env.sh
python3 -B scripts/proofs/replay-private-counter-finality.py --preflight
python3 -B scripts/proofs/replay-private-counter-finality.py
```

### Installed counter client in Node and Chrome

The [SDK replay](../../scripts/proofs/replay-sdk-counter-finality.py)
checks the installed package and compiles one [TypeScript application](../../sdk/typescript/test/proof/counter.ts)
against the Lean-generated binding. It compares the circuit, plan, witness
files and metadata with the authenticated bundle. The additional TypeScript
inventory row must match the generated file and ABI version.
A Node host can today complete a client attempt only on the local development net,
with a library built with the `localnet` feature.

Both hosts deploy at zero, advance to one and use the recovered count for
the next call. Each host drops two submission acknowledgements. The
[Node driver](../../sdk/node/tests/private-counter-replay.mjs) reopens the
directory journal in the same process. The [browser driver](../../sdk/web/tests/private-counter-replay.mjs)
starts a fresh worker for each recovery and opens the same IndexedDB store.
Deployment uses the wallet namespace in Node and a separate namespace in
Chrome. The two wallet revisions therefore end at r3 and r2 respectively.
The drivers check one private exchange per call after acceptance and no
further exchange on a second recovery. The values are public.

The Node and Chrome runs used separate Ledger 10 development nodes. The local report
includes the archive, client, configuration, driver and manifest digests. The Python check reads
canonical blocks from each disposable ledger, locates the extrinsic by
hash and index, and checks all 1,488 state bytes by length and digest at
inclusion and finality. Rust supplies transaction IDs and event labels.
The independent check does not decode transactions or reverify the proof.
This exercise covers orderly client and worker recovery on macOS.

Use the [local SDK replay prerequisites](typescript-sdk-replay.md#run-the-check).
The first command tests the report checks offline. Preflight builds the
bundle, validates the installed SDK and tests the generated client without
starting a ledger. Omit `--archive` to build a new package.

```sh
python3 -B tests/test_sdk_counter_finality.py
source scripts/noctium-dev-env.sh
python3 -B scripts/proofs/replay-sdk-counter-finality.py --preflight
python3 -B scripts/proofs/replay-sdk-counter-finality.py --archive "$archive"
```

### Recovering a map on two hosts

Node and Chrome produced identical state bytes on separate Ledger 10 development nodes.
Rebuilding the states from each count and its exact set of spent keys reproduced all six encodings.

Run the same command with `--map` and a current SDK archive, or omit
`--archive` to build one. The [map fixture](../../contracts/MapCounter.lean)
inserts each new count as a Native key with value true. This circuit and the
earlier counter use the K9 parameters.

Each host deploys its own contract and loses the submission replies. Both
must read key 1 as true. Key 2 must be absent after the first call and true
after the second. Key 0 must stay absent. The second recovery checks the same
keys again without another private exchange.

The SDK uses the Rust client's finalized state through the Node addon and
WebAssembly. The driver independently compares the canonical ledger bytes
at inclusion and finality against three pinned state digests and lengths
of 1,527, 1,638 and 1,850 bytes. The [offline tests](../../tests/test_sdk_counter_finality.py)
reject crossed snapshots and a cell-only report. This check
covers a local development fixture and grants no release credit.

## Native C/C++ handoff

The additive C entrypoints live in [`noctium_native.h`](../../runtime/include/noctium_native.h) and [`noctium_control.h`](../../runtime/include/noctium_control.h):

1. `noctium_native_witness_target_begin` creates the bounded target context from authenticated artifacts, state-only configuration and explicit entropy.
2. `noctium_native_check_chain_parameters` checks the encoding of the chain's current ledger parameters. Call it before the first provider call, because step 5 takes them only after all providers have answered.
3. `noctium_control_begin_from_native_target` loads the retained plan and freezes the context identity, address and entrypoint before any provider call or stage.
4. Advance the Control session and answer typed requests. Replies carry protocol version, process-unique decimal request ID, attempt ID, operation, capability and schema. Invalid replies retain suspension. Explicit provider failure aborts the invocation.
5. `noctium_native_begin_from_witness` obtains the complete canonical input map from the completed Control session. It takes the chain's current ledger parameters as a required argument. It accepts no caller-supplied replacement input map or arbitrary journal. Artifact, context, target and input checks precede consumption.
6. Verify and attach the proof through the existing native proof API. The completed proof session retains the actual source Runtime.
7. Deploy through the existing kind-0 client path using a separate deployment namespace. Deployment leaves source CALL writes untouched. `noctium_client_start_from_witness` consumes the source Runtime for the proved CALL and follows the existing funding, approval, submission, finality and private CAS lifecycle.

A rejected handoff preserves a completed invocation for corrected retry. After successful consumption, cancellation belongs to the native proof or client owner. It discards that owned invocation. It does not restore the old Control session or interrupt arbitrary native CPU work.

Chain acceptance and private CAS are separate outcomes. A finalized call does not disappear when private storage reports a revision conflict. Recovery retains typed schemas and the exact source journal through the existing trusted-store protocol.

The single-operation context covers deployment and its first call. The
multi-entrypoint C ABI selects a retained operation and uses an opaque state
token from a finalized, privately committed client. The linked C++ host
executed two typed callbacks against one Ledger 9 deployment, recovering the
first call after restart before the second callback read its committed value.
[Multi-entrypoint ABI and receipt](native-client-abi.md#run-typed-witnesses-against-the-current-state)

The Rust contract-set POC also supports corrected pre-proof retries at an
authenticated current-state checkpoint. `WitnessExecution::begin_contract_operation`
borrows a target and `&mut Option<CurrentStateContext>` and only takes the token
after source-session construction succeeds. `cancel_contract_operation` clears
the tentative session and returns that token. Successful preparation consumes
ownership. The [private-counter-finality record](private-counter-finality.json)
contains two finalized calls at heights 7 and 10. Each call records one
broadcast and recovery at `clientDroppedBeforeSubmitAck`. This supports the
private counter flow described in that record. It does not qualify every
multi-operation contract or host.

## Assurance scope

The source model in [`Noctium/Witness/Semantics.lean`](../../Noctium/Witness/Semantics.lean), with [its parts](../../Noctium/Witness/README.md), separates private source stages from the erased constraint computation. Its execution gate records a witness tape and replays frozen results rather than rerunning providers after erasing writes. Formal claims must identify their checked theorem, admitted source fragment and host assumptions.

`recordInvocation_replayInvocation_matches` connects the actual recording and replay entrypoints. For source runs admitted by the host-boundary trace, and successful compiler/input/tape validation, replay returns the same result or terminal error, ordered tape and cursor. Replay preserves its initial private store and leaves its journal empty. `validateCompleteInputMap_preserves_bindings` separately ties accepted canonical values to the exact original and fresh input names in circuit schema order. These facts do not prove general Helpers-to-circuit preservation.

The failure theorem uses a one-shot model of accepted execution. Its source-only diagnostic trace must stay empty. This excludes a rejected stage-value cast, a denied private write grant, a staged-read reply that contradicts the owned write, and a malformed typed callback. An accepted terminal provider failure stays in the recorded tape and replays with the same error and cursor. The native protocol separately retains a pending request after a malformed or mismatched reply, so a corrected reply retries that request. The theorem does not model those rejected callback attempts as accepted tape events. Diagnostic traces do not enter callback requests, public observations, artifacts or the native ABI.

Native checker, prover, C++ and ledger tests complement those source facts. They do not establish general Helpers lowering correctness, a verified Rust implementation or circuit-proved private storage. Full compiler assurance, native guarded execution and web/mobile packaging remain separate delivery goals.

[`runtime/tests/witness_checker.rs`](../../runtime/tests/witness_checker.rs) changes private witness leaves after host preparation, then invokes the upstream checker on the emitted CALL relation. The tests cover dishonest scalar replies, nominal result fields and noncanonical Boolean and bounded integer encodings. This separates native constraint rejection from provider validation and host assertions.

## Guarded native binding update

[Binding schema2](guarded-witnesses.md) adds closed call guards, conditional provider execution and canonical skipped native slots. Straight-line schema1 bindings retain their existing format.

The Lean recorder now admits scoped branches whose arms fall through. Each selected arm shares the tape and private journal with the continuation. Local bindings stay inside the arm. The eligibility check visits both arms, including nested branches. An early return inside an arm, a loop or a ledger statement still fails admission.

Both replay APIs compile through the hosted witness path. The ordinary helper compiler keeps its guarded-witness restriction. Replay evaluates each guard using the original inputs and earlier result leaves. Active calls consume consecutive tape entries. Inactive calls supply typed defaults without consuming entries. A failed run validates the recorded prefix and yields no circuit inputs. The recording and replay theorem above still assumes successful validation and the admitted host boundary. [The guarded replay](guarded-witnesses.md#provider-order-and-staged-values) checks one concrete mapping from dynamic calls to native inputs.

## SDK store retries

The [SDKJournal model](../../proofs/SDKJournal.lean) covers the receipt cache
used by the [directory store](../../runtime/src/localnet_store.rs) and
[IndexedDB journal](../../sdk/web/tests/browser-localnet.ts). Both retain
conflicts as well as commits. The earlier JournalReplay model covers
retained commits. The SDK model also compares the base revision on retry.

For a fresh attempt, `fresh_write_iff` requires durable acceptance of the
same record, a matching namespace revision and room to advance a 64-bit
counter. A premature request or exhausted matching revision leaves the store
unchanged. A stale base returns a conflict and records the current revision.
The model treats digest verification and durable acceptance as host inputs.

`applied_once` and `stale_conflict` cover arbitrary intervening requests.
A retry with the original identity returns the original revision and outcome
without changing any later state. `crossed_rejected` requires the same attempt
key and a different identity. Changing the transaction ID, journal digest or
base revision then produces no reply and no write.

The observer in `two_run` sees refusal or a commit flag and revision.
Two runs agree when their cache lookup results, acceptance flags, namespace
revisions and base-match decisions agree. The write lists and digests need
not agree. The theorem excludes identifiers, storage contents, errors beyond
refusal, timing, logs and network traffic. The model assumes digest binding,
atomic storage and retained receipts. It does not establish a refinement
from Rust or IndexedDB to Lean.

The [ScalarWitness finality proof](../../proofs/SDKScalarFinality.lean)
links the completed control program to the store request. A waiting or
failed invocation authorizes no write. A successful invocation freezes
one entry, `cache/last`, with the expected UInt8 in decimal. A changed
key, value or extra entry fails the equality check. Given native model
acceptance, a correlated request, authenticated finality and a fresh
matching revision with room to advance, the store applies this write
once. A lost acknowledgement followed by other requests still yields
the original cached receipt on retry. A competing writer produces a
retained conflict. The host must authenticate the request and bind the
typed journal to its digest. These Lean checks run alongside the four
profile roles and grant no additional release approval.

The [decoded receipt model](../../proofs/SDKReceiptIdentity.lean)
distinguishes the inclusion block from the observed finalized head.
Within one commit, both must match the observation. On a later recovery,
the head may advance. The pinned inclusion height, block hash and state
digest must still match. The model assumes authenticated ancestry,
decoded fields, successful progress callbacks and an uncancelled call.
The host tests check restart behavior independently.

The [persistence model](../../proofs/SDKPersistence.lean) distinguishes
an absent revision from revision zero. A lost first acknowledgement leaves
the caller without a token. Replaying identical bytes with no token retains
revision 1. The Submitted phase requires the current token. Two fresh
writers starting from revision 1 compete for revision 2. Only one succeeds.
The Rust test delays the first acknowledgement through the other writer’s
broadcast. The browser test races two IndexedDB connections and checks the
single successful write. Changed bytes require the current positive revision, and a
new write at the maximum revision fails. The model assumes a serialized
store, byte-binding digests and separate phase and receipt checks.
These revisions track journal records, independently of private state.

The [driver model](../../proofs/SDKPersistenceDriver.lean) follows the
initial journal request after signing. It stops at refusal, cancellation
or the first request to broadcast. The [Rust comparison](../../runtime/src/native_client/persistence_tests.rs)
checks 54 schedules against Lean. A lost first acknowledgement permits
one automatic retry for submission. Cancellation needs an explicit retry.
The Submitted record changes bytes, so an acknowledgement repeating
revision 1 must stop the driver before broadcast. No trace contains a
transaction, witness or wallet key.

The [terminal persistence proof](../../proofs/SDKTerminalPersistence.lean)
starts with a validated private commit and a fixed chain receipt. A stale
reply leaves the pending retry untouched. The matching retry writes or
retains the terminal entry. Publishing the receipt through the model and
detaching require the runtime acknowledgement. The model assumes serialized
storage and digests bound to record bytes. It excludes reload and chain
authentication.

The [terminal journal audit](../../scripts/proofs/check-sdk-terminal-persistence.sh)
checks separate digests for the model and the proofs. An empty Lean kernel
replays `terminal_retry`, `late_reply_preserves` and `retry_runtime_retains`.
The journal command prints the recovered propositions and transitive axioms
before comparing native behavior. The audit covers the Lean transitions.
The directory journal and browser tests exercise concrete schedules.

The [terminal schedules](../../scripts/proofs/SDKTerminalPersistenceDriver.lean)
start after private state commits at r1. Rust compares five retry schedules
with Lean using a directory journal. Failure before the terminal write leaves
attempt revision 3. Retry writes revision 4. Losing the acknowledgement
after the write leaves revision 4, which retry retains. Rust also rejects
a wrong digest and a stale revision on the current acknowledgement. Both
leave revision 4 in storage and block detachment until retry succeeds.
The first four paths preserve the original chain receipt and private revision.
The comparison checks receipt visibility separately from access to the
current state. Rust exposes the observed receipt through `status()` even
after failure. The call to `current_state_context()` fails until the retry
succeeds. The three paths with a first write also reject a late reply
during retry. No path issues another service request after success.

The fifth schedule accepts a valid journal acknowledgement at revision 4.
A test runtime restored from the same attempt has a different pending
compare-and-swap request ID. Rust rejects the mismatch. The observed receipt
stays visible and access to current state stays blocked. Restoring the
original runtime and retrying retains journal revision 4 and private
revision r1, then releases the state. The test injects the runtime mismatch
directly. The Lean proof models the runtime acknowledgement as a Boolean.

The [native test](../../runtime/src/client.rs) uses a test chain and real
directory storage. The [Chrome test](../../sdk/web/tests/journal-replay.mjs)
uses synthetic records and real IndexedDB. Both commit at r1, record a
conflict against r0, then commit another value at r2. After reopening the
store, each test crosses three identity fields separately for both attempts.
The six rejections preserve the r2 value. The correct retries return the
original r1 commit and conflict. These storage checks complement the
[localnet replay](typescript-sdk-replay.md).

Run from the repository root with CHROME set to the browser executable.
The command needs Lean, Rust and the private SDK package described in the
[SDK guide](../../sdk/typescript/README.md#install-the-private-proof-sdk).

```sh
npm ci --prefix sdk/typescript --ignore-scripts
sdk/typescript/test/journal.sh build/packages/noctium-sdk-0.1.0.tgz
```

`sdk/typescript/test/journal.sh --without-browser` runs the Lean and Rust part. It needs
neither Chrome nor the package.

## ScalarWitness.claim circuit and ledger checks

Run `bash tests/typescript-bindings.sh` after building `noctium` and installing
the TypeScript SDK development dependencies. The [Lean check](../../scripts/proofs/SDKScalarNative.lean)
reads the same ZKIR and Impact files as the pinned SDK inventory. It checks
30 instructions and five ordered ledger operations. The rejection cases remove
a lookup assertion, widen the seed, cross the two lookup slots, change a guard,
malform an operand, replace the write or reorder public operations.

[SDKScalarRelation.sound](../../proofs/SDKScalarRelation.lean) starts from an
arbitrary satisfying assignment. For a public expected value x the private
fields must be [seed, 1, 1, x, 1, x]. Both seed and x fit UInt8. The converse
constructs an assignment for every such pair. The ledger CALL has no circuit
return fields. The public transcript carries the write.

[SDKScalarImpact.accepted_iff](../../proofs/SDKScalarImpact.lean) assumes the
checked relation and matching plan and a single prior cell. The public input
and the proposed result of the plan are any two field values. The plan
evaluator refuses a UInt8 operand above 255, so a successful evaluation bounds
both. `wide_operand_refused` states the refusal: no witness makes the model
accept an operand of 256 or more. Agreement on the five transcript groups
forces both operands to equal x. The decoded plan replaces the cell with x and
records the read. All five operations are active.

[Soundness](../../proofs/SDKScalarBridge.lean) takes the same two operands as
field values. The prior total stays a UInt8 there because the source ledger
declares the cell as UInt8 and the source run needs a typed prior state. The
write replaces the cell without reading it, so `accepted_iff` holds for any
prior value and no check of the native model bounds it.

The [reconstruction proof](../../proofs/SDKScalarReconstruction.lean)
starts from any accepted list of private fields. The public input and the list
determine a unique typed request. The source run produces the same value and
successor. Run the [SDK proof replay](proof-profiles.md#scalarwitnessclaim-development-profile)
to check three accepted inputs and eleven refusals, including a non-byte
operand and missing or extra private fields.

This check covers the Lean models of the decoded files. The JSON reader,
upstream synthesis, Rust execution, provider behavior, keys and finality
fall outside the theorem.

### A private write with a lost reply

The [recovery proof](../../proofs/SDKCommitRecovery.lean) separates the
attempt journal from the private namespace. The journal still holds
Accepted when the atomic private write succeeds and its acknowledgement
goes missing. The store retains the original receipt. After an authenticated
reload and another observation, the next exchange returns the cached
receipt. The journal advances once to Committed. A later committed reload
requires no further exchange. An intervening writer keeps its own updates.

Matching the cache key alone does not establish the original batch. The
model requires the exact decoded journal body and the authorized writes.
It also assumes a serialized store, durable receipt retention, room for
the next journal revision and an authenticated chain observation. Accepted
does not store a complete inclusion snapshot. Comparing the original
inclusion across clients requires evidence outside this theorem.

The [driver](../../scripts/proofs/SDKCommitRecovery.lean) checks the two
namespace baselines. IndexedDB starts at r0. The filesystem store starts at
r1 after deployment. A missing response leaves the runtime uncertain until
the original receipt and the terminal journal write are acknowledged.
