# Native client C ABI

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

The native C ABI lets a C or C++ host drive Noctium's Rust proof and transaction client. The ABI uses explicit request and reply calls. Rust owns asynchronous work and its typed request mailboxes, then delegates to the same `BoundTransaction` and `SubmissionAttempt` state machine used by the Rust SDK. No foreign callback, borrowed buffer, or foreign stack frame survives a call.

Phase A proves and verifies a retained statement, then keeps the typed `ProvedIntent` inside a proof session. Phase B takes that exact deployment or call intent through funding, signing approval, submission, finalized receipt validation, and durable private journal recovery. Phase A's numeric `requestId` stays unchanged. Phase B's `u64` request identities and `u128` budgets use canonical decimal JSON strings. The ABI rejects stale, crossed, duplicate, malformed, and wrong-token replies before state changes.

The generic client ABI chooses no endpoint, wallet, entropy source, filesystem, or signing policy. Every request names the chain, funding, signing or journal capability that it needs. Phase B accepts checked typed replies from the local net adapter only. It does not accept caller-asserted receipt JSON. Recovery loads the current full record and storage revision through the journal capability, then reobserves finalized chain state before any private compare-and-swap. An unknown broadcast remains uncertain and keeps the exact sealed transaction for reconciliation. Cancellation after submission rejects. Detach waits for durable acknowledgement. Retrying a failed cancellation or deadline persistence only retries persistence.

These step results need a specific host response:

| Error | Meaning | Response |
| --- | --- | --- |
| `noctium_client_StaleState` | The contract state changed after the call was proved, or the chain does not hold the contract. The wallet was not asked. | Load the state again and prove a new call. `noctium_client_start` and `noctium_client_start_from_witness` always prove against the initial state of their session, so they cannot succeed after any change. Use `noctium_client_contract_call_start` or `noctium_client_contract_witness_start` with a current state token. |
| `noctium_client_OutsideTimeToDismiss` | The work before fee collection exceeds the ledger time limit for this transaction size. | Split the call into smaller calls. |
| `noctium_client_ChainParametersChanged` | The chain's ledger parameters differ from the ones that the call was proved with. A difference in the fee prices alone is accepted. The wallet was not asked. | Read the parameters from the chain again and prove a new call. |
| `noctium_client_NoRecord` | The journal was read and holds no such attempt. | Do not wait for this attempt. |
| `noctium_client_IncludedElsewhere` | Another finalized transaction carried this intent, so this attempt can never land again. The call may have failed there. No private write was committed. | Read the contract state before deciding what to do. Do not repeat the call blindly. |
| `noctium_client_StateSuperseded` | This transaction is finalized and applied in full, but the contract state at the end of its block is not the predicted one. Another transaction changed the contract after the snapshot that the call was prepared on, in any block up to the end of this one. No private write was committed. | Read the contract state. Do not repeat the call. Keep the journal record, because it holds the staged private values. Reconcile them in the application. |
| `noctium_client_FailedInPart` | This transaction is finalized, but its fallible part failed. The fee and everything before the checkpoint already took effect, including token movements. No private write was committed. | Do not repeat the call blindly, because its first part would take effect twice. Read `guaranteedPartApplied`, the contract state and the balances. Then prove a call for only what is still missing. |
| `noctium_client_ReportedExpired` | A browser relay reports that this attempt expired. The transaction may still land. Nothing was recorded. | Observe again, preferably through a second node. Do not send a replacement call on this report alone, because both can take effect. |

A step that ends with `noctium_client_FailedInPart` has the field `guaranteedPartApplied`. `true` means that the signed transaction has a guaranteed part besides its fee, and that this part took effect. It is a call before its checkpoint, or a token movement. `false` means that only the fee was taken.

A step that ends with `status: "step_done"` and `phase: "PartiallyAccepted"` has the same risk, although it is no error. The fee and everything before the checkpoint took effect, and the rest did not. Do not repeat the call blindly, because its first part would take effect twice. This step has no `guaranteedPartApplied` field. Read the contract state and the balances, and prove a call for only what is still missing.

A step that ends with `status: "step_done"` and `phase: "Rejected"` ends the attempt for good, and the journal records it. There are two sources. The client's own chain adapter read every finalized block until the transaction was too late to land. Or the adapter returned `Submission::Rejected` for the first broadcast. The second is safe only for an adapter with definitive evidence. An answer such as "already known" or "stale" is no such evidence, because a journal that was restored from a backup can describe a transaction that was already sent. The loopback adapter and the browser client never end an attempt that way.

`IncludedElsewhere`, `StateSuperseded` and `FailedInPart` come from `observe`. The phase stays `Submitted` or `Uncertain`, because the journal records no receipt for them. The client refuses a later `submit` with `noctium_client_State`, also after `reload`. A client that recovers the attempt later learns the outcome from its own `observe`.

Save the transaction ID outside the journal before submission. `noctium_client_recover_checked` is the only recovery without a contract target, and it needs that ID. A record with any other transaction ends the first step with `noctium_client_Identity`. A record for another network policy ends it with `noctium_client_Network`, and one half of a composed pair with `noctium_client_Persistence`. No other host request is made, and no command except `reload` is accepted.

One process can hold at most eight open objects of these kinds together: sessions, clients, targets, composition owners, contract targets, contract states and witnesses. It can hold at most two localnet adapters. Opening one more returns `NOCTIUM_NATIVE_LIMIT` (5), which also reports size limits. Detach every client when you are done with it, including a client that only recovered an attempt. A client whose journal record is unconfirmed refuses to detach and keeps its place. Reload the record and detach it again.

Funding and signing requests include `entrypoint`, `networkId` and `maxDust` for the approval display. `entrypoint` is null for a deployment and for maintenance. Each command has its own budget of 1,024 host requests. `noctium_client_command`, `noctium_client_advance` and `noctium_client_resume` reserve their work and result slots first, so `NOCTIUM_NATIVE_LIMIT` changes no client state. `noctium_control_private_completion` sets its output token to zero on every failure.

A step can end with `status: "step_done"` and still not be a success. Read `phase`, and rely on it only when `durableAcknowledged` is true:

| Phase | Meaning | Response |
| --- | --- | --- |
| `Prepared`, `Cancelled` | This journal never sent the attempt. | Submit or cancel a prepared attempt. A cancelled one is over. |
| `Submitted`, `Uncertain` | The chain may hold the attempt, now or later. | Observe again. Do not send a replacement. |
| `AwaitingCas` | The attempt is accepted. The private writes are still staged. | Send `commit`. A recovered attempt needs a new `observe` first. |
| `Committed` | The attempt is accepted and its private writes are applied. | None. |
| `Conflicted` | The attempt is accepted and took effect, but the private store held another revision, so none of its private writes was applied. | Never repeat the call. Keep the journal record, because it holds the staged private values. Read the contract state and reconcile the private state. |
| `PartiallyAccepted` | The part before the checkpoint took effect and the rest did not. | Do not repeat the call blindly. Read the contract state and the balances. |
| `Rejected` | The attempt can never land. | Prove a new call if it is still needed. |
| `Failed` | The client could not read its own attempt. | Treat the attempt as uncertain. Reload it. |

`commit` returns `Conflicted` without an error. A host that checks only for `step_error` reads it as a success.

The optional `localnet` feature supplies one explicit development adapter. It restricts calls to the qualified loopback endpoint and isolated development genesis. It uses existing Rust node, funding, sealing, and directory-journal code. This adapter does not select a production wallet or endpoint. No Node or Compact process runs in the C++ application's proof or transaction path. Node was used only by a separate development observer to inspect finalized receipts and full state.

## Build and use

Build the shared library with Rust 1.100.0. It has one profile, `midnight-ledger-10-zkir-4.0.0-rc.2`.

```sh
cargo +1.100.0 build --manifest-path runtime/Cargo.toml --locked --lib --features localnet
```

Include [`noctium_native.h`](../../runtime/include/noctium_native.h), link `libnoctium_runtime`, and call the `noctium_client_*` functions for phase B. The header documents descriptor fields, request correlation, token ownership, limits, and localnet helper configuration. [`native_client_cpp_smoke.cpp`](../../runtime/tests/native_client_cpp_smoke.cpp) is the linked qualification host. Its `run` mode writes a private recovery reference for a second process; keep that file private. Its `recover` mode needs the public descriptor, localnet configuration, and that private reference. The complete two-process run also needs the retained public bundle, private proof configuration, trusted SRS, and funded isolated localnet. The evidence file records the qualified inputs by digest without publishing private configuration or journal contents.

Compile the checked-in host against the library built for the same profile:

```sh
clang++ -std=c++17 -Wall -Wextra -Werror runtime/tests/native_client_cpp_smoke.cpp \
  -L"$LIBDIR" -lnoctium_runtime -Wl,-rpath,"$LIBDIR" \
  -o /tmp/noctium-native-client-cpp

/tmp/noctium-native-client-cpp run PROOF_DESCRIPTOR PRIVATE_CONFIG TRUSTED_SRS \
  CLIENT_DESCRIPTOR LOCALNET_CONFIG RUN_RECORD PRIVATE_RECOVERY_REFERENCE
/tmp/noctium-native-client-cpp recover CLIENT_DESCRIPTOR LOCALNET_RECOVERY_CONFIG \
  PRIVATE_RECOVERY_REFERENCE RECOVERY_RECORD
```

The run and recovery records contain sealed transaction bytes and full state. Keep them with the private recovery reference. The published evidence contains receipt identifiers and digests only.

The localnet fixture stages a host-owned Boolean `claims/accepted` value to exercise the private journal protocol. It does not establish general execution or proof of source-declared private effects through this ABI. The source claim and Rust client cover separate paths.

## Qualification

The published implementation is commit `7346401d8521ed32e36727ed42c6659d55dd2923`, tree `5b6be85f2adff7286b83c018f71afa8bcea9e377`. Frozen qualification source hashes bind the eight changed runtime files. The independently qualified snapshot matches all 81 tracked runtime files and their Git modes in the published commit.

Both 3.2.0 and 3.2.1 passed the worker's ordinary Rust suite and six retained-material proof/ABI tests. The linked C++ client deployed the retained contract, made the claim, lost a submission acknowledgement, restarted in a separate process without witness, seed, funding, or signing inputs, and recovered by resubmitting identical sealed bytes. An independent C++ rebuild repeated both profile runs. A stale private writer was rejected before broadcast. The accepted claim committed private state once. A separate development observer matched all eight finalized receipts and full contract-state byte strings against the loopback node. The published source also passed [CI](https://github.com/awjreynolds/noctium/actions/runs/43998040599).

A run on an isolated Ledger 10 network needs evidence. Such a run does not prove consensus finality, universal compiler correctness, source-effect execution, business-spec correctness, or public-network behavior. The node, proof parameters and keys, entropy, external service policy, signing approval, and durable journal store remain host trust assumptions. Cancellation does not hard-stop in-flight CPU or transport work. The ABI makes no blanket native-memory erasure claim. TypeScript/WASM, Kotlin, and Swift bindings remain future goals.

## Call multiple entrypoints on one deployment

Use `noctium_native_contract_target_begin` with authenticated operation bundles
from one contract and its initial state. The target keeps one verifier map and
deployment address. Call `noctium_native_contract_target_check_keys` once with
the SRS of the largest circuit. It makes every operation's keys again from its
circuit and compares them. Then start the deployment with
`noctium_client_contract_deployment_start` and drive it through the native
client. `noctium_native_contract_state_take` issues each next state token once,
after finalized receipt validation, durable acknowledgement and private commit.

Select an operation in `noctium_client_contract_call_start` with its pinned
SRS, canonical scalar inputs, the chain's current ledger parameters and fresh
entropy. Empty, malformed or oversized parameters return status 8,
`NOCTIUM_NATIVE_INVALID_CHAIN_PARAMETERS`. The ABI proves locally and
starts a bound client. A successful start consumes the current token. A
rejected call leaves the token available for a corrected input.
Use this path for entrypoints without a witness-control sidecar.

For development recovery, use the same explicitly authorized journal with
`noctium_native_contract_target_restore` and
`noctium_native_contract_call_recover_checked`. Supply the deployment attempt ID and a
restore descriptor with `target`, `client`, `transactionId` and `contractAddress`.
Use the deployment transaction ID and address saved outside the journal.
For call recovery, supply the call attempt ID, its independently saved transaction
ID and the matching host context. Reobserve the finalized receipt and
complete the private commit before requesting the next state token.

Use the linked C++ test with the four authenticated
[ModuleLedger bundles](modules.md). `noctium-bundle` prints the `k` of each
circuit when it assembles or verifies a bundle. Pass that number as `K`, with
the public parameters `bls_midnight_2p<K>` and their SHA-256. The runtime
refuses a call whose `k` differs from its circuit. The target and
localnet descriptors share one private journal directory. Keep the handoff
file in that directory with private permissions.

```sh
"$CPP_HOST" modules-run "$CLIENT" "$LOCALNET" "$TARGET" "$INITIAL_STATE" \
  "$SRS" "$SRS_SHA256" "$K" "$HANDOFF"
"$CPP_HOST" modules-recover "$CLIENT" "$LOCALNET" "$TARGET" "$INITIAL_STATE" \
  "$SRS" "$SRS_SHA256" "$K" "$HANDOFF"
```

One command compiles this contract and the typed one below, assembles their
bundles, writes the descriptors and runs all four modes on a disposable local
node. It needs Docker and a folder with the public proof parameters.

```sh
source scripts/noctium-dev-env.sh
lake build noctium
python3 -B scripts/proofs/replay-cpp-modules.py --parameters "$PARAMETERS"
```

A new process recovers the original signed transaction after a lost
acknowledgement and commits private state once. A mismatched recovery context
and a stale read reject. Finalized calls need evidence on Ledger 10.

## Run typed witnesses against the current state

For an operation with witness sidecars, call
`noctium_native_contract_witness_begin` with its authenticated contract target,
current-state token, selected operation, source inputs, typed host context,
the chain's current ledger parameters and SRS. The runtime selects the control plan from the retained bundle and
binds ledger reads to the state token before requesting callbacks.

Advance the witness handle to get request metadata. Read callback arguments
through the private token API and resume with a typed response for the same
attempt. To abandon an unprepared invocation, cancel it to recover the
current state. On completion, `noctium_client_contract_witness_start` prepares
and proves the call locally, then transfers its source runtime into the
native client. Drive the client through finality and durable private commit
before taking the next state token.

For the linked C++ test, compile [TypedMultiEntryWitness](../../tests/TypedMultiEntryWitness.lean)
with `--emit ledger --emit witness` and assemble both authenticated operation
bundles. Initialize the public count at 6. The test uses 6 as the application
default for its private cell and reads the journal after the first commit.
Use the same localnet and client settings as the scalar test, and take `K`
from these bundles. Keep the exported recovery context and handoff file private.

```sh
"$CPP_HOST" typed-modules-run "$CLIENT" "$LOCALNET" "$TARGET" "$INITIAL_STATE" \
  "$SRS" "$SRS_SHA256" "$K" "$HANDOFF"
"$CPP_HOST" typed-modules-recover "$CLIENT" "$LOCALNET" "$TARGET" "$INITIAL_STATE" \
  "$SRS" "$SRS_SHA256" "$K" "$HANDOFF"
```

The test rejects a crossed callback reply and retries the same valid response
after releasing a full result queue. Finalized calls need evidence on Ledger 10.

## Propose maintenance for an outside signer

`noctium_native_contract_maintenance_propose` takes a contract target, its
current-state token and a request. The caller keeps the token. A request that
inserts a verifier key needs `noctium_native_contract_target_check_keys` on the
target first.

```json
{"abiVersion": 1, "ttl": 1797984540, "action": {"kind": "replaceVerifier", "operation": "updateValue"}}
```

The other action is `{"kind": "lock"}`. `ttl` is a Unix time in seconds.
The ABI rejects unknown fields and other versions before it looks up a handle.
The JSON result has the contract address, counter, TTL, authority key, state
and verifier digests, and `signingBytesHex`. The owner checks these facts and
signs the bytes in another process.

The signature covers only the address, updates and counter. The state digests,
verifier changes and TTL are for information. A call can change contract data
without moving the counter, and an earlier signature still applies. The TTL is
not an expiry. A holder can reuse the signature with a new TTL until the counter
moves. Cancelling or denying funding after signing does not revoke it.

Pass the same request and the canonical tagged Schnorr signature to
`noctium_client_contract_maintenance_start`. Rust derives the update again
from the held state and checks the signature against the current single-key
authority. Success consumes the state token. A refused signature returns
status 4, sets the output to zero and leaves the token usable.
Drive the client through funding, approval, submission and private commit
like any other call. See the [Node adapter](../../sdk/node/README.md#propose-maintenance-for-an-outside-owner)
and the [local ledger runs](big-bang-13-handoff.md).

## Read a Cell

Call `noctium_ledger_cell_get` with the emitted plan, tagged snapshot, and
their trusted SHA-256 digests. Pass the root Cell name and `keys: []`.
The getter checks the declared type and FAB alignment before returning
`kind: "cell"` and the canonical scalar or checked record `value` in a
native result handle. Numeric values use decimal strings. A wrong state
kind or invalid encoding returns an error.
[C header](../../runtime/include/noctium_native.h) ·
[ABI tests](../../runtime/tests/collection_reads.rs)

## Read Counter snapshots

`noctium_ledger_counter_get` reads a root or nested Counter from the tagged
contract-state snapshot. Supply the trusted plan and snapshot SHA-256 digests.
Use an empty `keys` array for a root Counter or pass the typed public Map keys
in traversal order. The getter returns the UInt64 as a decimal string through
the native result handle, preserving values above JavaScript’s safe integer
range. It uses the supplied snapshot for the entire read. [C header](../../runtime/include/noctium_native.h) · [Native tests](../../runtime/tests/counter_snapshot_ffi.rs)

## Look up one Map entry

Call `noctium_ledger_map_lookup` with the emitted plan, exact tagged
contract-state snapshot and their trusted SHA-256 digests. Use the state
name and `keys: []` for a root Map. For a nested Map, list the typed keys
of its enclosing Maps in traversal order. Pass the final key separately
as `key`. The getter uses the Map declaration to select the scalar or flat
record key layout.

The result handle contains `kind: "mapLookup"`, a Boolean `found` field
and `value` in the same encoding as a collection page. A missing final key
returns `found: false` with a null value. Missing enclosing Maps, invalid
keys and malformed selected values return an error. The getter reads the
selected key directly from the supplied immutable snapshot.
[C header](../../runtime/include/noctium_native.h) ·
[ABI tests](../../runtime/tests/collection_reads.rs)

## Check Set membership

Call `noctium_ledger_set_member` with the same request fields as
`noctium_ledger_map_lookup`. Pass the member as `key`, separate from
any enclosing Map keys. The Set declaration supplies the member type.
Scalar keys use native input JSON. Record keys use an
object containing the declared fields.

The result handle contains `kind: "setMember"` and a Boolean `member`.
A valid key absent from the Set returns `false`. Missing parents, invalid
keys and a malformed selected Set value return an error. The getter tests
membership in the supplied pinned snapshot.
[C header](../../runtime/include/noctium_native.h) ·
[ABI tests](../../runtime/tests/collection_reads.rs)

## Read a List head

Call `noctium_ledger_list_head` with the emitted plan, exact tagged snapshot
and their trusted SHA-256 digests. Pass the List name and `keys: []` for a
root List, or supply the typed keys for its enclosing Maps. The getter shares
List node and element checks with paging, including counts and the empty
sentinel.

The native result handle contains `kind: "listHead"`, `found` and `value`.
Use `found` to distinguish an empty List from one whose first element is
zero. An empty List has a null value. A nonempty List uses the same typed
scalar or record encoding as a collection page entry. Malformed snapshots
and missing parent paths return an error.
[C header](../../runtime/include/noctium_native.h) ·
[ABI tests](../../runtime/tests/collection_reads.rs)

## Read collection sizes

Call `noctium_ledger_collection_size` with the same pinned plan, snapshot,
state name, and enclosing Map keys as `noctium_ledger_list_head`. The
result has `kind: "collectionSize"`, the resolved `collection` type
(`map`, `set`, or `list`), and `size` as a UInt64 decimal string.

Map and Set sizes come from the native container. List sizes use the same
node, element, and empty-sentinel checks as the List head and paging
readers. A valid empty collection has size `"0"`. Missing parents or an
unsupported collection return an error.
[C header](../../runtime/include/noctium_native.h) ·
[ABI tests](../../runtime/tests/collection_reads.rs)

### Observe root Map emptiness

For the root `flags: Map<Field, Bool>` fixture, send `keys: []` to
`noctium_ledger_collection_size` and compare the returned `size`
with the canonical UInt64 string `"0"`. The host observation matches
Compact's `flags.isEmpty()` circuit across these states:

| State | Native size | Compact emptiness |
| --- | --- | --- |
| Initial | `"0"` | true |
| Insert key 2 with true | `"1"` | false |
| Overwrite key 2 with false | `"1"` | false |
| Remove key 2 | `"0"` | true |

The native replay builds checked in-process snapshots with persistent
Map updates and verifies the stored false value after overwrite.
The size reader returns `NOCTIUM_NATIVE_INVALID_ARGUMENT` for an
eight-byte truncated snapshot even when its digest matches those bytes.
This replay uses Compact 0.38.0 (`d542da7d7`), Runtime
0.23.0 and Noctium Ledger 9.1.0.1 / ZKIR 3.2.1.
[Compact fixture](../../tests/compact/MapIsEmptyParity.compact) ·
[Compact runner](../../tests/compact/map-is-empty-parity.mjs) ·
[Native replay](../../runtime/tests/collection_reads.rs)

```sh
set -eu
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/map-is-empty.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
node tests/compact/map-is-empty-parity.mjs \
  "$COMPACTC" "$COMPACT_RUNTIME" > "$scratch/compact.json"
NOCTIUM_MAP_ISEMPTY_COMPACT="$scratch/compact.json" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --test collection_reads \
  host_map_is_empty_matches_compact_after_updates -- --ignored --exact
```

## Replay the scalar collection fixture

The fixture manifest lists one public Impact plan and three tagged Ledger
`ContractState` snapshots with SHA-256 hashes of the exact files. Each
case specifies a state name, offset, limit and expected
`noctium_ledger_collection_page` response. Use `keys: []` for these root
collections and take both pins from the reviewed manifest.
[Fixture manifest](../../tests/fixtures/native-collection-pages/manifest.json)

`empty.state` covers empty List, Map and Set pages. `populated.state` has
two pages each for `values` (List of Field), `flags` (Map from Field to
Bool) and `members` (Set of Bytes32). `removed.state` records the Set
after removing the member filled with byte 4. List pages preserve
head-to-tail order. The Compact oracle sorts Map keys numerically and Set
members lexicographically before slicing the pages.

Swift and Android tests share the manifest and plan. Use the empty and
populated snapshots for List and Map cases. Set cases also use the removed
snapshot. [Swift List](https://github.com/awjreynolds/noctium/issues/1375) ·
[Swift Map](https://github.com/awjreynolds/noctium/issues/1376) ·
[Swift Set](https://github.com/awjreynolds/noctium/issues/1377) ·
[Android List](https://github.com/awjreynolds/noctium/issues/1378) ·
[Android Map](https://github.com/awjreynolds/noctium/issues/1379) ·
[Android Set](https://github.com/awjreynolds/noctium/issues/1380)

The fixture uses the earlier Ledger 9.1.0.1 and ZKIR 3.2.1 profile.
The oracle uses Compact 0.38.0 at `d542da7d7` and Compact Runtime 0.23.0.
Target profile ·
[Pinned ledger source](../../runtime/Cargo.toml) ·
[Compact release](https://github.com/LFDT-Minokawa/compact/releases/tag/compactc-v0.38.0) ·
[Compact Runtime package](https://www.npmjs.com/package/@midnightntwrk/compact-runtime-v2/v/0.23.0)

Replay the retained bytes on the C ABI with Rust 1.100.0:

```sh
cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
  --test collection_reads \
  retained_collection_snapshot_pages_match_c_abi -- --exact
```

Export to a scratch directory and compare with the retained fixture. Set
`COMPACTC` and `COMPACT_RUNTIME` to absolute paths to the pinned
compiler and Runtime package directory.

```sh
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
NOCTIUM_COLLECTION_FIXTURE_EXPORT="$scratch/fixture" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
    --test collection_reads \
    retained_collection_snapshot_pages_match_c_abi -- --exact
diff -r tests/fixtures/native-collection-pages "$scratch/fixture"
"$COMPACTC" --version | grep -E '^0\.38\.0 \(d542da7d7'
"$COMPACTC" --feature-ledger-10 --skip-zk tests/compact/NativeCollectionPages.compact "$scratch/compact"
NOCTIUM_COMPACT_RUNTIME_DIR="$COMPACT_RUNTIME" \
  node tests/compact/native-collection-pages.mjs "$scratch/compact"
```

The test builds synthetic public state with the native Ledger types and
serializes each tagged snapshot. The C ABI replay checks all ten pages
and rejects a tampered plan or snapshot hash. The Compact oracle derives
the canonical page values independently by running the collection circuits.

## Reproduce the Android Map and Set changes

The [Android collection source](../../sdk/android/tests/CollectionPages.lean)
declares a field-to-Boolean Map. The opt-in Rust check verifies the generated
plan digest and layout, inserts keys 2 and 1 with value true, then overwrites
key 2 with false. The C ABI must return keys 1 and 2 in numeric order in
both snapshots. Rust compares each serialized state byte for byte with the
small public fixtures packaged by the Android test.

The same test builds a native Set with 32-byte members filled with 9 and 1,
inserts the member filled with 4 twice, then removes it. Duplicate insertion
must leave the full tagged state byte-identical. Rust checks membership via
the C ABI and compares the empty, populated and removed snapshots with the
shared native fixtures. These synthetic states exercise the SDK without a
ledger transaction.

```bash
(
  set -euo pipefail
  source scripts/noctium-dev-env.sh
  mkdir -p build/experiments
  scratch="$(mktemp -d "$PWD/build/experiments/android-collections.XXXXXX")"
  trap 'rm -rf -- "$scratch"' EXIT
  lake exe noctium compile sdk/android/tests/CollectionPages.lean \
    --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
    --emit ledger --output "$scratch/plan"
  unset NOCTIUM_ANDROID_COLLECTION_EXPORT
  NOCTIUM_ANDROID_COLLECTION_PLAN="$scratch/plan/AndroidCollectionPages.inspect.impact.json" \
    cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
      --test collection_reads \
      android_collection_snapshot_transitions -- --exact --ignored
)
```

For fixture regeneration, replace the `unset` line with
`export NOCTIUM_ANDROID_COLLECTION_EXPORT="$scratch/export"` and compare
the new directory with the two `flags-*-overwrite.state` files before
leaving the subshell. The export path must be new.

## Read Map pages with Bytes33 keys

The paired replay uses the existing `Map<Bytes33, Native>` source state.
The native test seeds it through the emitted `putWide` entrypoint and
reads one tagged snapshot through `noctium_ledger_collection_page`.
The replay sorts the entries from Compact's generated Map iterator by
all 33 key bytes, then compares them with the two native pages in offset
order.

All keys share the first 32 bytes `01` through `20` in hex. The replay
inserts suffix `80` with value 80, `01` with 10, and `ff` with 255, then
overwrites `01` with 11. With limit 2, the first page returns `01` and
`80` with `nextOffset: 2`. The second returns `ff` with `nextOffset: null`.
Offset 3 returns an empty page with `nextOffset: null`. Each result
retains the exact key width and the overwritten value. A wrong snapshot
hash or malformed lookup key rejects.

The replay uses Compact 0.38.0 (`d542da7d7`) and Runtime 0.23.0, and
Noctium Ledger 9.1.0.1 / ZKIR 3.2.1. It checks the existing native ABI
on fresh source-generated artifacts and in-process state.
[Lean fixture](../../tests/FixedByteCollectionKeys.lean) ·
[Compact reference](../../tests/compact/fixed-byte-collection-keys.mjs) ·
[Native check](../../runtime/tests/collection_reads.rs)

```sh
set -eu
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/bytes33-map-pages.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
node tests/compact/fixed-byte-collection-keys.mjs \
  "$COMPACTC" "$COMPACT_RUNTIME" > "$scratch/compact.json"
lake env lean --run NoctiumMain.lean compile tests/FixedByteCollectionKeys.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output "$scratch/native"
NOCTIUM_FIXED_BYTE_KEYS_DIR="$scratch/native" \
NOCTIUM_BYTES33_PAGE_COMPACT="$scratch/compact.json" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --test collection_reads \
  bytes33_map_pages_match_compact_after_overwrite -- --ignored --exact
```

## Read Map pages with fixed-byte record keys

The paired replay uses the root `memos` Map from
`RootFixedByteRecordMap`. The key fields are `tag: Bytes<1>` and
`id: Bytes<33>`, and the value is `UInt<16>`. Both keys have tag
`[7]` and the first 32 ID bytes are `03` in hex. The record ending in
`03` has value 101 and the record ending in `04` has value 303.

Compact inserts the later record first. The comparison sorts the
generated Map iterator by tag and all 33 ID bytes. The native ABI
returns the two exact records in that order at page size one after
either insertion order. The first page reports offset `1`, the
second reports `null`, and offset `2` returns an empty page. A
separately tagged snapshot with a 32-byte FAB field in place of
the 33-byte ID rejects with `NOCTIUM_NATIVE_INVALID_ARGUMENT`
even when supplied with its correct test digest.

The replay uses Compact 0.38.0 (`d542da7d7`), Runtime 0.23.0 and
Noctium Ledger 9.1.0.1 / ZKIR 3.2.1.
[Lean fixture](../../tests/RootFixedByteRecordMap.lean) ·
[Compact reference](../../tests/compact/root-fixed-byte-record-map.mjs) ·
[Native replay](../../runtime/tests/collection_reads.rs)

```sh
set -eu
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/record-map-pages.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
node tests/compact/root-fixed-byte-record-map.mjs \
  "$COMPACTC" "$COMPACT_RUNTIME" > "$scratch/compact.json"
lake env lean --run NoctiumMain.lean compile tests/RootFixedByteRecordMap.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output "$scratch/native"
NOCTIUM_FIXED_RECORD_MAP_PAGE_DIR="$scratch/native" \
NOCTIUM_FIXED_RECORD_MAP_PAGE_COMPACT="$scratch/compact.json" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --test collection_reads \
  record_key_map_pages_with_fixed_bytes_match_compact -- --ignored --exact
```

## Read record Set pages

A root Set with ordinary flat record keys uses the same page request and
returns one object of named fields per member. Fields sort in declared
schema order. Native and UInt values sort numerically, Bool sorts false
before true, and Bytes32 sorts lexicographically. The reader checks every
member's canonical alignment and null marker before applying the page bounds.
The pinned Compact fixture compares member values after sorting by the same
fields. [ABI tests](../../runtime/tests/collection_reads.rs) · [Compact fixture](../../tests/compact/native-collection-pages.mjs)

## Read Merkle snapshots

`noctium_ledger_collection_page` reads ordinary and historic Merkle trees
from exact tagged `ContractState` bytes. Supply the plan and snapshot hashes
from trusted artifacts for the same contract. The reader checks the complete
byte strings, the target profile and the selected path. For a nested tree,
supply the typed public map keys in traversal order.

Page queries use `offset` and `limit`. Every Merkle page includes a decimal
`root` and `firstFree`. Historic pages return their stored roots in `entries`
and a `nextOffset` for subsequent pages. Keep the same snapshot and plan for
every page. An ordinary tree has no history entries.

Use `merklePath` in place of both pagination fields. Omit the index for a
stored-leaf search, or supply a canonical decimal UInt64 index for a
candidate path. Indexed queries return sibling fields and directions in
leaf-to-root order, plus the snapshot and candidate roots. A candidate path
reconstructs the snapshot root when those roots match. Use a search to
require a stored match. An unsuccessful search has null candidate root and
steps. Sparse branches and indices beyond capacity reject.

Field, structured, typed curve, prehashed and raw FAB leaves all use the
pinned ledger leaf hash. The FAB
form accepts checked nonopaque atoms and bounds the expanded representation
to 1 MiB. See the request and result fields in the
[C header](../../runtime/include/noctium_native.h).

The read path uses only the plan header and state declarations. The test
constructs tagged ledger snapshots with the pinned Rust ledger API, then
compares Rust and C++ reads to Compact. Emitting Merkle operations from Lean
and submitting a transaction are separate compiler and runtime work.

```sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/merkle-reads.XXXXXX")
trap 'rm -r -- "$scratch"' EXIT
bash tests/collection-cpp.sh "$scratch/client"
NOCTIUM_COLLECTION_CPP="$scratch/client/host" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
    --test merkle_reads -- --include-ignored
```

## C buffer lifetime

A native call borrows its input bytes and output slots until the call returns.
The host keeps inputs readable and unchanged and gives the runtime exclusive
write access to outputs for the whole call, including on a worker thread.
The buffers must support access from another thread. The worker joins before
return. No pointer survives the call.

List each borrowed pointer in `ffi_guard!`. Only byte inputs and required or
optional 64-bit output pointers cross through `FfiPointer`. All other captures
must satisfy Rust's `Send` bound directly.
