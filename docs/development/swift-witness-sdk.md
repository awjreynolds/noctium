# Swift witness SDK

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.
Steps that run a ZKIR 3.2 tool or checker do not accept current output.

Swift applications run Noctium witnesses and generate and verify native proofs through the same Rust runtime as C and C++. The package links that runtime as a static XCFramework. It needs no Node process or Compact installation.

The SDK cannot submit a transaction to a public network. The default package runs witnesses and proofs and has no transaction client. A package built with `--localnet` can complete a transaction only on the local development network. An application cannot connect its own wallet, node or journal. Another program cannot submit the proof either, because the SDK returns a commitment in place of the randomness that sealing needs.

## Build and import

On Apple Silicon with Xcode, Swift 6 and the pinned Rust toolchain, install the Rust target for each platform you want. Then generate a Swift package with the same explicit target list.

```sh
rustup target add --toolchain 1.100.0 aarch64-apple-ios aarch64-apple-ios-sim
bash sdk/swift/package.sh build/noctium-swift \
  aarch64-apple-darwin aarch64-apple-ios aarch64-apple-ios-sim
```

Add the generated directory as a local Swift package in Xcode and link its `Noctium` product. Build only the slices you need. The package uses the repository's locked Rust dependencies. iOS compilation currently requires the compatible `libc` and `mio` patches recorded in `runtime/Cargo.lock`. The pinned ledger pulls in `sysinfo` 0.39, which imports an Apple network constant that `libc` 0.2.190 and later expose only on macOS. [Upstream sysinfo changelog](https://github.com/GuillaumeGomez/sysinfo/blob/main/CHANGELOG.md#0400) · [libc Apple declarations](https://github.com/rust-lang/libc/blob/0.2.190/src/unix/bsd/apple/mod.rs#L3706-L3743)

`sdk/swift/test-package.sh` builds the package and runs the tests that need no compiler output, proof fixture or ledger. It uses macOS, or the booted iOS simulator whose ID you pass.

The snapshot tests read plans and states that one command writes, for Swift and Android together. Run it after a change of the compiler, the target or the state layout. A second run must report that no file changed.

```sh
source scripts/noctium-dev-env.sh
python3 -B scripts/regenerate-snapshot-fixtures.py
```

Packaging refuses a source or library that holds a test switch or a hook that drops a submit reply. The lost-reply tests stay in `sdk/swift/SubmitLoss`. The recovery replays copy them into a package they build for that run.

## Run a witness session

Compile a source `noctium_control` declaration with `--emit control`. Construct the Control ABI begin envelope with the emitted plan, your invocation inputs and your host capability registrations. `WitnessSession` takes the envelope as UTF-8 JSON `Data` and owns the native session until deinitialization.

```swift
import Foundation
import Noctium

let session = try WitnessSession(begin: beginEnvelope)
let step = try session.advance()
```

On `need_host`, call `privateRequest()`, run the registered provider, then pass the correlated reply to `resume(_:typed:)`. Use `typed: true` for the v2 reply format. Call `advance()` again until completion or rejection. `cancel()` invalidates the pending request. Keep step data, provider arguments, replies and staged values inside the trusted application. The Rust ABI frees each temporary result token before Swift returns its own copy. Your application owns any copies or logs it creates.

### Check that a refused reply keeps the private bytes

`WitnessVisibilitySessionTests` sends a typed reply that the session must refuse. It then
checks that the pending private request still holds the same bytes. The test reads two plans
that the compiler writes, so `test-package.sh` skips it. Build the compiler, then run it on
macOS with these commands.

```sh
source scripts/noctium-dev-env.sh
lake build noctium
visibility=$PWD/build/experiments/witness-visibility
mkdir -p build/experiments
.lake/build/bin/noctium compile tests/WitnessVisibility.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output "$visibility"
lake env lean -o "$visibility/WitnessVisibility.olean" tests/WitnessVisibility.lean
LEAN_PATH="$visibility:$(lake env printenv LEAN_PATH)" lean --run \
  tests/WitnessVisibilityHostControl.lean > "$visibility/WitnessVisibility.selectedByte.host.control.json"
bash sdk/swift/package.sh "$visibility/package" aarch64-apple-darwin
NOCTIUM_WITNESS_VISIBILITY_DIR=$visibility swift test --package-path "$visibility/package" \
  --filter WitnessVisibilitySessionTests/testPrivateBytesSurviveRejectedTypedReply
```

The last line must report one executed test and no skipped test. Remove
`build/experiments/witness-visibility` afterwards.

### Replay a nested Either argument

The packaged `NestedEitherWitnessTests` replays `CompositeEitherInput.echoNested`
with the [retained Compact corpus](../../tests/compact/composite-either-nested-maybe-cases.json).
It reads the freshly emitted `witness.control.json` and Impact plan from the
same directory as the [Rust control](../../runtime/tests/composite_either_input.rs).
A fresh host-control plan from the same Lean program has identical inputs,
types, functions, and entry identity. Swift compares that plan and then runs
the exact native control bytes through an authenticated `NativeWitness.session`.
The replay stops after the witness session completes.
The accepted echo keeps the ordered `is_left`, `left`, `right.is_some`, and
`right.value` roles with Bool, Bool, Bool, and UInt8 values. This includes the
inactive right payload `255`, absent Maybe payload `17`, and present zero.
Session admission rejects a string nested Bool and UInt8 `256`, including
`256` in an inactive right arm.

```sh
set -eu
mkdir -p build/experiments/1764-swift-nested-either
scratch="$PWD/build/experiments/1764-swift-nested-either"
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
node tests/compact/composite-either-input.mjs \
  "$COMPACTC" "$COMPACT_RUNTIME"
lake env lean --run NoctiumMain.lean compile tests/CompositeEitherInput.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output "$scratch/native"
lake env lean -o "$scratch/CompositeEitherInput.olean" tests/CompositeEitherInput.lean
lake env env LEAN_PATH="$scratch:$PWD/.lake/build/lib/lean" lean --run \
  sdk/web/tests/NestedEitherControl.lean \
  > "$scratch/native/CompositeEitherInput.echoNested.host.control.json"
NOCTIUM_COMPOSITE_EITHER_INPUT_DIR="$scratch/native" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --test composite_either_input -- --ignored
```

Generate the `echoNested` keys with the pinned ZKIR 4.0.0-rc.2 tool and public K9
parameters. [Key generation](native-toolchain.md)

```sh
MIDNIGHT_PP="$PROOF_PARAMETER_CACHE" "$ZKIR" compile \
  "$scratch/native/CompositeEitherInput.echoNested.zkir" \
  "$scratch/echoNested.prover" "$scratch/echoNested.verifier"
cp "$PROOF_PARAMETER_CACHE/bls_midnight_2p9" "$scratch/native/srs"
```

Assemble and verify an [entrypoint bundle](portable-artifacts.md#build-and-use)
for `echoNested`. Include the fresh Impact plan, ZKIR, both witness artifacts,
and the selected profile. The bundler makes both keys.
In `$scratch/native/target.json`, set `abiVersion` to 1, `profile` to
`midnight-ledger-10-zkir-4.0.0-rc.2`, `k` to 9, and `ttl` to 2000000000. Set
`bundleDirectory` to the absolute bundle path, `trustedManifestSha256` to
its verified manifest digest, and `proofParametersSha256` to the digest of
`$scratch/native/srs`.

```sh
bash sdk/swift/package.sh "$scratch/package" aarch64-apple-darwin
NOCTIUM_COMPOSITE_EITHER_INPUT_DIR="$scratch/native" \
NOCTIUM_SWIFT_CHAIN_PARAMETERS="$PWD/runtime/tests/fixtures/ledger-parameters/development.params" \
  swift test --package-path "$scratch/package" --filter NestedEitherWitnessTests
```

Use a fresh `scratch` directory for each replay. The test skips when
`NOCTIUM_COMPOSITE_EITHER_INPUT_DIR` is unset. A supplied directory must
contain the fixture files.

The records below are from ZKIR 3.2.1. The authenticated run used macOS 26.7.3 (25G342) ARM64, Xcode 27.2 (27B52),
Swift 6.4.2, Lean 4.35.0, Rust 1.100.0, Compact 0.36.1 / Runtime 0.21.0,
and Ledger 9.1.0.1 / ZKIR 3.2.1.

The original host-only Swift run at `d7bcd6c52b6d267a954a3cf748405dd6b69efb51`
recorded the SHA-256 values below. The authenticated run reproduced all 14
values. Use `shasum -a 256` to check these identities after a new run.

| File | SHA-256 |
| --- | --- |
| `profiles/midnight-ledger-9-zkir-3.2.1-target.json` | `02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093` |
| `tests/compact/composite-either-nested-maybe-cases.json` | `580e52646f2534e2255739893c9789e9cbd1c7b40a33b0fd55912df244df8e12` |
| `tests/CompositeEitherInput.lean` | `2be9d3a5dcadd1f480d1b8d0a4134715fa73488e03354adc49b4b1eb5b4cbd93` |
| `sdk/web/tests/NestedEitherControl.lean` | `163e818fae5d7e4bf5754b208d74c53b48f7a93073674594d39e97b762b94730` |
| `$scratch/native/CompositeEitherInput.echoNested.impact.json` | `dacce6942d1503507fa095845ee3b5a878468ee726a053f8c8cbbdc22ad4ac76` |
| `$scratch/native/CompositeEitherInput.echoNested.witness.json` | `c499ef35bab24ec30a08b0adf743615d1494a5816d3a94b09b8838076c7e55f7` |
| `$scratch/native/CompositeEitherInput.echoNested.witness.control.json` | `171729e6bac88a30be74ce0c3cd284930875ceabfbac7aa0535d588bbd440652` |
| `$scratch/native/CompositeEitherInput.echoNested.host.control.json` | `4a8b36f1a717c399d1aeb4a1b8bc8a64ba611fc1890ca3a15dfea5ecce63bc0b` |
| `sdk/swift/Package.swift` | `cee0b719b6af9a0c86afe007ef3db54cf02c5b8e2cd31af55f721bd493c3693b` |
| `runtime/Cargo.lock` | `dacd00d473fb3aa37eb3a69ebe0cd725e3c123f337a7cdfe584b973f14861244` |
| `$scratch/package/Package.swift` | `cee0b719b6af9a0c86afe007ef3db54cf02c5b8e2cd31af55f721bd493c3693b` |
| `$scratch/package/Tests/NoctiumTests/Fixtures/composite-either-nested-maybe-cases.json` | `580e52646f2534e2255739893c9789e9cbd1c7b40a33b0fd55912df244df8e12` |
| `$scratch/package/CNoctium.xcframework/Info.plist` | `d8730c981fd07c2cc0b9543ab495f901c4043f1066e636f170301eb36f563407` |
| `$scratch/package/CNoctium.xcframework/macos-arm64/libnoctium_runtime.a` | `997b6598f6aa61105a621f1e2b062abb49fd9d5fd0b4ea9fdd55627a65270996` |

The authenticated run also recorded these SHA-256 values.

| Artifact | SHA-256 |
| --- | --- |
| Packaged SDK file manifest | `fc83c6e3a8cb7d133c2c28ccab3568c65115fcfe86ae8d367521fb15a2389038` |
| Packaged `NestedEitherWitnessTests.swift` | `62ba0e55add1e53cab5fc3538c0c245118410a36a0d3c586b2e9845ac85a52b8` |
| `$scratch/native/CompositeEitherInput.echoNested.zkir` | `e914af1bd6f7270ea5f402bf20fd11ea429b461d9e5be85f2777ee3352705f7f` |
| Authenticated bundle manifest | `20af24be0e4b065b888300a02d2ccdb7cff0a8545f8f211adf5f6ae46c6334f3` |
| Public K8 proof parameters, ZKIR 3.2.1 | `909b707551eaaea79828e883cde6fc46ab15986c3b1d791bed462c9e2805c933` |

The package file manifest lists SHA-256 and package-relative path in
`shasum` output format. Sort by path and exclude SwiftPM build output.

## Prove a native witness locally

Select an authenticated entrypoint bundle and the matching public proof parameters. Pass the native target descriptor, initial state as `{"state":{...}}`, raw parameters and exact retained `witness.control.json` bytes. The begin envelope supplies inputs and host capabilities. The exact plan goes in the separate `plan` argument. Use the same provider loop on the bound session. [Native descriptor formats](../../runtime/include/noctium_native.h) · [Build an entrypoint bundle](portable-artifacts.md#build-and-use)

```swift
let invocation = try NativeWitness(
    targetDescriptor: descriptor, initialState: state,
    chainParameters: chainParameters, parameters: srs,
    plan: controlPlan, begin: beginEnvelope
)
// Drive invocation.session through its host requests until completion.
let proof = try invocation.prepareProof(descriptor: proofDescriptor)
let publicIntent = try proof.proveLocally()
```

`chainParameters` holds the current ledger parameters of the chain that will run the call, in tagged Ledger 10 encoding. Read them again for each attempt. A Midnight indexer returns them as hex, with or without a `0x` prefix, for the GraphQL query `{ block { ledgerParameters } }`, and `DevelopmentLocalnet` returns them as hex in the `chainParameters` field of `context()`. Empty, malformed or oversized bytes give status 8. The witness checks them when it opens, before any provider is asked. If the chain's parameters change while the providers answer, the client refuses the call with `chainParametersChanged`. Open a new witness with the new bytes.

Proof preparation consumes the exact completed witness and its target on success. The SDK obtains fresh entropy from Apple Security. It generates and verifies the proof in Rust and returns the proved public intent projection. Private transcript bytes stay in the runtime during proving. Run synchronous proving on a worker and use each session serially. Proving neither funds nor submits the call.

## Fund and submit on the development localnet

Build an opt-in Swift package for your selected Apple targets with `--localnet`. This links the Rust adapter that verifies the pinned public development genesis and accepts only loopback endpoints. The default package leaves out everything in this section. [Isolated development stack](../../scripts/localnet10/README.md) · [Localnet adapter configuration](../../runtime/include/noctium_native.h)

```sh
bash sdk/swift/package.sh --localnet build/noctium-swift-localnet \
  aarch64-apple-darwin aarch64-apple-ios-sim
```

Open `DevelopmentLocalnet` with the localnet configuration and a funded public development seed. Use the completed `NativeProof` to start the retained deployment or the matching witness call. A call takes ownership of the source invocation's staged private writes.

- Send `.prepare` and resolve each returned `need_host` request. Use the exact returned bytes for `resolve`. Funding and signing need a decision from the wallet owner. Call `approvalRequest(_:expecting:)` with the action you started. It returns a copy of the contract, event, entrypoint, network, fee limit and request ID, or throws when Rust asks for any other action. Show that value, then pass it to `resolve(_:using:approving:)`. An unapproved funding request throws. An unapproved signing request records a refusal. No other request accepts an approval.
- Save the result of `recoveryContext()` privately before submission. Then send `.submit`. The Rust client journals the sealed transaction before broadcast. If a service cannot return a trustworthy result, use `reportServiceFailure` to leave the correct reconciliation state.
- Drive `.observe` until the client verifies a finalized receipt. Use `.commit` to apply staged private writes and record the acknowledgement. Call `close()` once the runtime accepts detach. A refused `close()` throws and keeps the handle. `close(using:)` fails any pending request, reloads the journal record and tries again. It never funds, signs or broadcasts. If you release a transaction object that Rust still refuses to detach, `DevelopmentTransaction.takeUnreleased()` returns it.

If `send` or `advance` throws `nativeStatus(5)`, nothing changed. Call it again when another native call has ended. If `resolve` reports the same limit, retry with the same pending bytes and approval when a slot opens. The native client keeps any completed reply, so retrying resumes the request without repeating a broadcast, journal write or private state change.

To resume, reopen the same journal, call `DevelopmentTransaction.recover` with the client descriptor, the previously saved context and the transaction ID you saved outside the journal. Then drive the initial load request with `advance()` and `resolve`. If the record holds any other transaction, that first step returns `step_error` with `noctium_client_Identity`, and Rust refuses every later command except `reload`. Recovery needs no wallet seed or proving material. Keep the recovery context and journal private. Use a worker and retain the transaction object until unsettled requests and durable acknowledgements are resolved.

Pass a returned step to `DevelopmentTransaction.Refusal(step:)` to find an outcome that needs its own response. It returns nil for any other step.

- `staleState`: the contract state changed after the call was proved. The wallet was not asked. A witness or proof handle always starts from the initial state of its own deployment, so no call from this handle can succeed after any change. A call on a later state needs `noctium_client_contract_call_start` or `noctium_client_contract_witness_start` from the [C ABI](native-client-abi.md). This package does not wrap them yet.
- `chainParametersChanged`: the chain's ledger parameters differ from the ones that the call was proved with. A difference in the fee prices alone is accepted. The wallet was not asked. Read the parameters from the chain again and prove a new call.
- `noRecord`: the journal holds no such attempt. Do not wait for it. This says nothing about the chain. If the journal was lost, the call may have landed, so read the contract state first.
- `includedElsewhere`: another finalized transaction carried this attempt, so it can never land again. The call may have failed there, and no private write was committed. Read the contract state before deciding what to do.
- `stateSuperseded`: the call is finalized and took effect. Another transaction also changed the contract after the call was prepared. No private write was committed. Never repeat the call. Keep the journal record, because it holds the staged private values. Read the contract state and reconcile them.
- `failedInPart`: the call is finalized, but it failed in part. The fee was taken. `guaranteedPartApplied` is true when the part before the checkpoint, or token movements, also took effect. No private write was committed. Read the contract state and the balances. Never repeat the call blindly.
- `rejected`: final. The attempt can never land, because its time to live passed and Rust's own complete scan of finalized blocks did not find it. Prove a new call if it is still needed. Rust reports this one as a finished step with phase `Rejected`, without an error.
- `conflicted`: the call was accepted and took effect, but the private store held another revision than the call was prepared on, so none of its private writes was applied. Never repeat the call. Keep the journal record, because it holds the staged private values. Read the contract state and reconcile the private state. Rust reports this one after a commit, or on recovery, as a finished step with phase `Conflicted`, without an error. Treat it as an accepted call, not as a failed one.
- `reportedExpired`: not final. A relay reported the expiry, and Rust could not check it. The transaction may still land, so a replacement can take effect twice. `DevelopmentLocalnet` reads the chain itself and never reports this one.

After `includedElsewhere`, `stateSuperseded` or `failedInPart`, Rust refuses to submit the attempt again, also after a reload. The journal does not record `includedElsewhere` or `stateSuperseded`. It records `failedInPart` only when the contract state at the checkpoint is the one Rust predicted, and Rust then reports a finished step with phase `PartiallyAccepted`. A recovered transaction must observe the chain to learn the others.

A recovered attempt that was prepared or cancelled but never submitted has no refusal, so `Refusal(step:)` returns nil. Read `phase` in the first finished step. `Prepared` or `Cancelled` means that this journal never sent the attempt, because Rust writes `Submitted` to the journal before it broadcasts. Observing such an attempt cannot give an outcome.

## Prove an entrypoint with explicit inputs

Use `NativeProof(descriptor:configuration:chainParameters:parameters:)` for a contract whose application already holds the input values. Pass the full native proof descriptor, including `bundleDirectory`, and a private JSON configuration with the plan's `inputs` and initial `state`. The native runtime authenticates the bundle and parameters before parsing that configuration.

The runtime refuses a `bundleDirectory` that contains a symbolic link anywhere in the path. Pass the real path from `realpath`. Foundation's `resolvingSymlinksInPath()` can turn a real `/private/...` path back into a linked one, so do not use it here. No physical iPhone has run this check.

```swift
let proof = try NativeProof(
    descriptor: proofDescriptor, configuration: privateConfiguration,
    chainParameters: chainParameters, parameters: srs
)
let publicIntent = try proof.proveLocally()
```

For a development call, use `startDevelopmentCall(descriptor:setup:)` to supply the private journal setup explicitly. The original private one-time claim uses this path. [Native C ABI formats](../../runtime/include/noctium_native.h) · [Private claim source](../../examples/PrivateClaim.lean)

## Read a ledger collection page

Pass the native ABI's UTF-8 request, original Impact plan and tagged
snapshot to the Swift binding.

```swift
import Noctium

let page = try LedgerSnapshot.collectionPage(
    request: requestData, plan: impactPlan, snapshot: taggedSnapshot
)
```

Use trusted metadata for `planSha256` and `stateSha256`. For a root List,
use an empty `keys` array and start at `offset: 0`. Follow `nextOffset`
until the result returns `null`. The binding copies the JSON to owned
`Data`, releases the native result token, and reports native errors as
`WitnessSession.Failure.nativeStatus`. [Collection request and response](../../runtime/include/noctium_native.h)

The macOS package test uses the retained public List fixture from
Compact 0.36.1 and Runtime 0.21.0 on the earlier Ledger 9.1.0.1 /
ZKIR 3.2.1 profile. The empty List returns no entries. The populated
List returns `["11", "22"]` at offset zero and `["33"]` at the returned
offset two, then terminates. A mismatched or malformed state digest
returns native status `1` (`NOCTIUM_NATIVE_INVALID_ARGUMENT`). The replay
passed with a macOS ARM64 XCFramework built using Rust 1.100.0 and tested
with Xcode 27.2 and Swift 6.4.2.
[Fixture manifest and digests](../../tests/fixtures/native-collection-pages/manifest.json) ·
[Compact and native fixture reproduction](native-client-abi.md#replay-the-scalar-collection-fixture)

```sh
set -eu
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/swift-list-pages.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
bash sdk/swift/package.sh "$scratch/package" aarch64-apple-darwin
swift test --package-path "$scratch/package" --filter LedgerSnapshotTests
```

### Read a selected Counter

`LedgerSnapshot.counter` calls the native snapshot getter with a request
containing the Counter name and typed enclosing Map keys. It validates ABI v1
and returns the complete UInt64 value as a decimal string. The wrapper copies
the native JSON and frees its result token. For `epochs[Bytes32(04)][Bytes32(07)]`,
the packaged macOS test reads `1`, `0` and `0` from the checked bump, reduce and
reset snapshots. It rejects a changed trusted state digest and the valid-width
missing second parent `Bytes32(09)` with native status 1.

```swift
let value = try LedgerSnapshot.counter(
    request: counterRequest, plan: impactPlan, snapshot: taggedSnapshot
).value
```

The focused test consumes the source-emitted snapshots and the pinned Compact
0.38.0 oracle. Run `swift test --package-path <packaged-sdk> --filter
CounterSnapshotTests` after `sdk/swift/package.sh` builds the macOS ARM64
package. [Commands and artifact hashes](swift-counter-snapshot-receipt.json)

### Read a Field/Bool Map

Use `fieldBoolMapPage` for a request that targets a
`Map<Field, Bool>` in the supplied plan. Entries expose Field keys as
canonical decimal strings and values as Swift `Bool`. The adapter
checks the page format and returns the native continuation offset.

```swift
let flags = try LedgerSnapshot.fieldBoolMapPage(
    request: flagsRequest, plan: impactPlan, snapshot: taggedSnapshot
)
```

The same `LedgerSnapshotTests` command replays two `flags` pages from the
pinned collection fixture. It follows offset `2` and joins `1 → true`,
`2 → false`, and `10 → true` in numeric key order. The Compact fixture
writes `true` at key `2` before overwriting it with `false`. The Swift
reader preserves the stored Boolean and rejects a mismatched snapshot
digest with native status `1`.
[Compact overwrite case](../../tests/compact/native-collection-pages.mjs) ·
[Pinned fixture rows](../../tests/fixtures/native-collection-pages/manifest.json)

### Read a Bytes32 Set

Use `collectionPage` with a request for the Set. Each entry has
`kind: "bytes"` and a `values` array containing the exact 32 octets. The
native reader sorts the complete byte arrays lexicographically. Follow
the reported `nextOffset` to join pages.

The macOS package test uses the same `LedgerSnapshotTests` command and
the pinned `members` rows. The empty snapshot has no members. The
Compact oracle inserts members filled with bytes 9, 1, and 4, then
inserts the member filled with 1 again. The packaged Swift replay reads
the corresponding native snapshot. Members 1 and 4 fill page one, and
offset `2` returns member 9 and ends the Set. After removal of member 4,
the replay returns exactly members 1 and 9. The test truncates the
populated snapshot to eight bytes and hashes those bytes for the test
request. The native snapshot parser rejects the malformed input with
status `1`. [Compact insertion and removal trace](../../tests/compact/native-collection-pages.mjs) ·
[Pinned fixture rows](../../tests/fixtures/native-collection-pages/manifest.json)

### Read a fixed-byte record-key Map

The packaged macOS ARM64 test reads a root `Map` keyed by a record with
`tag: Bytes1` and `id: Bytes33`. Its two keys share their first 32 ID bytes
and differ in the last byte. The native fixture inserts them in both orders,
checks that the tagged states converge, and matches the sorted Compact 0.38.0
iterator. Swift follows a one-entry continuation and reads exact values `101`
and `303`, then checks the empty end page. A stored 32-byte ID with a valid
snapshot digest and a mismatched digest both fail with native status `1`.

The test pins the Impact plan, tagged states, Compact output, and request
fields in [FixedRecordMapPageTests.swift](../../sdk/swift/Tests/NoctiumTests/FixedRecordMapPageTests.swift).
The consumed public bytes live in [Fixtures/FixedRecordMap](../../sdk/swift/Tests/NoctiumTests/Fixtures/FixedRecordMap).
Regenerate them from `RootFixedByteRecordMap.insertPair` with the ignored
`record_key_map_pages_with_fixed_bytes_match_compact` native test and
`NOCTIUM_SWIFT_FIXED_RECORD_MAP_FIXTURE=1`. Without that variable the test
compares its plan and states with the committed files.
Run `swift test --package-path <packaged-sdk> --filter FixedRecordMapPageTests`
after `sdk/swift/package.sh` builds the macOS ARM64 package.

### Read a selected fixed-byte record Map

The paired `NestedFixedByteRecordMap` fixture initializes two Bytes32 owners.
It leaves two Bytes1/Bytes33 record keys under the first owner and one under
the second. The Compact 0.38.0 oracle records the exact Bool/UInt16 receipt
values for each owner. The packaged Swift test requests one record per page,
follows offset `1`, checks both full keys and receipt values against Compact,
then confirms the empty end page and sibling isolation. An initialized empty
owner returns an empty page. An unknown owner, an authentically serialized
32-byte ID under the Bytes33 declaration, and a changed trusted state digest
each reject before returning a page.

The native fixture test replays the same three checked calls and compares its
tagged state files with the committed Swift resources. Regenerate the Compact
oracle with `tests/compact/swift-nested-fixed-byte-record-map.mjs`, then run
`swift_nested_fixed_byte_record_map_fixture` with
`NOCTIUM_SWIFT_NESTED_RECORD_FIXTURE_DIR=1` to refresh the plan and state
files. Package `aarch64-apple-darwin` with `sdk/swift/package.sh` and run
`swift test --package-path <packaged-sdk> --filter NestedFixedByteRecordMapPageTests`.

### Read a source-emitted Field-to-Receipt Map

The `GenericRecordMap` source emits a root Field-to-Receipt Map. The pinned
Compact 0.38.0 corpus inserts keys `11` and `12` with Receipt values
`101/true` and `303/true`. The dedicated native generator checks both
source-emitted inserts and writes a tagged snapshot. The packaged Swift test
reads one entry per page through `LedgerSnapshot.collectionPage`, follows
offset `1`, and confirms an empty page at offset `2`. It rejects a selected
record missing `active` despite a recomputed state digest, then rejects a
wrong trusted digest before returning a page.

Run `tests/compact/generic-record-map.mjs` for the full pinned corpus and
`tests/compact/swift-generic-record-map.mjs` for the retained page oracle.
Compile `tests/modules/GenericRecordMap.lean` with `--emit ledger`. Run the ignored
`swift_generic_record_map_fixture_matches_compact_and_rejects_bad_pages`
native test with `NOCTIUM_GENERIC_RECORD_MAP_DIR` pointing at the fresh output.
Set `NOCTIUM_SWIFT_GENERIC_RECORD_MAP_FIXTURE_DIR=1` to refresh the committed
tagged state files. Package `aarch64-apple-darwin` with `sdk/swift/package.sh`,
then run `swift test --package-path <packaged-sdk> --filter GenericRecordMapPageTests`.
The pinned plan, state, and Compact bytes live in
[Fixtures/GenericRecordMap](../../sdk/swift/Tests/NoctiumTests/Fixtures/GenericRecordMap).
The selected target profile SHA-256 is
`02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093`.
The packaged `CNoctium.xcframework/macos-arm64/libnoctium_runtime.a` SHA-256
from this check is
`997b6598f6aa61105a621f1e2b062abb49fd9d5fd0b4ea9fdd55627a65270996`.
The Swift test pins the plan, populated state, malformed state, and Compact
oracle SHA-256 values alongside the page expectations.

### Read the overwritten Bytes33 Map through packaged Swift

The source-emitted `FixedByteGenericCollectionKeys.putWide` plan creates a
root `Map<Bytes<33>, Native>`. The pinned Compact 0.38.0 iterator returns
three keys with the same 32-byte prefix, ending in `01`, `80`, and `ff`.
Their decimal values are `11`, `80`, and `255`. The `01` value follows an
overwrite from `10`. The dedicated native fixture writer checks the
source-generated inserts and C ABI pages against that oracle, then retains
the tagged state. The packaged Swift test checks the same entries at limit
two, follows offset two, checks the empty offset-three page, and rejects a
wrong trusted state digest.

The retained files are in
[Fixtures/Bytes33Map](../../sdk/swift/Tests/NoctiumTests/Fixtures/Bytes33Map).
The plan, populated snapshot, and Compact oracle SHA-256 values are
`a0f0247ad9bf67aae1dccff8b4ab0d88cc63cf826c5fdfb941ee465c2893ebb7`,
`51da23c8f0b3b56539cc4287c96f32ec795c23861b29deb525e0bf42c3336d3b`,
and `e3d7741069f3658a3f63d1dbb1ba062f7efe0b13bb13320635b7227913e66afe`.
The `putWide` ZKIR SHA-256 is
`566873a9891f0069f91f565c462cbbba9735f7c79a053fda4b5101d2bfbfded7`.
The earlier Ledger 9.1.0.1 / ZKIR 3.2.1 target profile SHA-256 is
`02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093`.
The packaged `aarch64-apple-darwin` static library SHA-256 is
`997b6598f6aa61105a621f1e2b062abb49fd9d5fd0b4ea9fdd55627a65270996`.

```sh
set -eu
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/bytes33-map-swift.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
node tests/compact/fixed-byte-collection-keys.mjs "$COMPACTC" \
  "$COMPACT_RUNTIME" > sdk/swift/Tests/NoctiumTests/Fixtures/Bytes33Map/compact.json
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
lake env lean --run NoctiumMain.lean compile tests/FixedByteCollectionKeys.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output "$scratch/native"
NOCTIUM_FIXED_BYTE_KEYS_DIR="$scratch/native" \
NOCTIUM_SWIFT_BYTES33_MAP_FIXTURE_DIR=1 \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --test swift_bytes33_map_fixture \
  swift_bytes33_map_fixture_matches_compact_and_rejects_bad_digest -- --ignored --exact
bash sdk/swift/package.sh "$scratch/package" aarch64-apple-darwin
swift test --package-path "$scratch/package" --filter Bytes33MapPageTests
```

## Qualification

The SDK accepts circuits up to K25, the largest size that Midnight proves. These reports record
Swift proofs: [macOS](host-conformance/swift-macos.json), [iOS
simulator](host-conformance/swift-ios-simulator.json) and, on Ledger 9, a [K9 claim on
macOS](private-claim-hosts-all-2026-12-18.json). Each names its host, target and circuit size.
Larger circuits are allowed, but not yet proved on a phone or recorded here. No proof has run on a
physical iPhone.
[Memory and time by circuit size](portable-artifacts.md#circuit-size-and-memory)

The `SelectedRecordAssertionTests` macOS ARM64 package case uses a host-only
control plan emitted from the same readable source as the native comparison.
The pinned Compact 0.38.0 / Runtime 0.23.0 comparator selects only `markLeft`
for `(true, true, false)` and only `markRight` for `(false, false, true)`.
The public Swift `WitnessSession(begin:)` and typed `resume` return `7` and `9`
for those inputs. The two denied selected branches fail on the first `advance()`
with the exact authored messages `left record denied` and `right record denied`,
with no request or result. The test reads its pinned control fixture as a package
resource and never prepares a proof.

[Source](../../tests/SelectedRecordAssertion.lean) ·
[Packaged test](../../sdk/swift/Tests/NoctiumTests/SelectedRecordAssertionTests.swift)

```sh
.lake/build/bin/noctium compile tests/WitnessSource.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit control --output build/swift-witness-plans
NOCTIUM_SWIFT_PLAN="$PWD/build/swift-witness-plans/TypedWitness.scalarHost.control.json" \
  swift test --package-path build/noctium-swift
```

The typed smoke case exercises five callbacks, reads a staged private value across callback boundaries, rejects a crossed attempt ID without advancing, and returns 14. It also checks that cancellation invalidates a pending private request.

The native test uses the `TypedWitness.ScalarWitness.claim` ledger entrypoint from the same Lean source. It rejects altered control bytes and an incomplete witness, generates and verifies a K9 proof, and checks the consumed session rejects further use. To run the opt-in proof test, set `NOCTIUM_SWIFT_PROOF_FIXTURE` to a directory containing `target.json` with the authenticated target descriptor and `srs` with the exact matching K9 proof parameters. Set `NOCTIUM_SWIFT_CHAIN_PARAMETERS` to the absolute path of [`development.params`](../../runtime/tests/fixtures/ledger-parameters/development.params). Assemble the bundle with the selected profile, current compiler artifacts, matched keys and ledger parameters. Use `TEST_RUNNER_NOCTIUM_SWIFT_PROOF_FIXTURE` for the same test under Xcode.

The host reports for [macOS](host-conformance/swift-macos.json) and the [iOS simulator](host-conformance/swift-ios-simulator.json) record runs of this native test. Each names its target and circuit size.

For a local K9 proof without funding, use the [PrivateClaim fixture](android-1598-qualification.md#k9-privateclaim-proof-on-android).
Run the following command on Apple Silicon macOS with Xcode and the
`aarch64-apple-darwin` Rust target.

```bash
bash sdk/swift/replay-private-claim-proof.sh build/experiments/private-claim
```

The script runs `testK9PrivateClaimProofOnly` on macOS only. The test rejects
malformed chain parameters and a zero secret. It then generates and verifies a
K9 proof, checks the digest of the public intent, and checks that the result
reports no funding and no submission. When it ends, the script removes its
working folder with the package, the Swift build outputs, the module caches and
the test log. The test accepts one pinned bundle digest. A bundle from the
current compiler has another digest, so the test has not run with one yet.

The development transaction test uses the same source witness. It deploys and calls the contract on the isolated chain, rejects an altered signing request, and requires durable detach. It reopens the journal with a fresh client and adapter using no wallet seed, checks the exact recovered sealed bytes, and commits staged private state after finality. The runs on macOS and in the iOS simulator need new evidence on Ledger 10.

To run this test, build with `--localnet`. Set `NOCTIUM_SWIFT_LOCALNET_FIXTURE` to the proof fixture directory with additional `client.json` and `localnet.json` files in the native header's formats. The test uses the funded public development seed and creates its own journal under the fixture directory. Use `TEST_RUNNER_NOCTIUM_SWIFT_LOCALNET_FIXTURE` with Xcode. Execute funded integration tests against the same seed serially.

The original one-time claim regression uses `NOCTIUM_SWIFT_PRIVATE_CLAIM_FIXTURE` (or `TEST_RUNNER_NOCTIUM_SWIFT_PRIVATE_CLAIM_FIXTURE` under Xcode). Supply `proof.json` with the full proof descriptor, `srs` with the K9 parameters, `runtime-config.json` with the published synthetic claim inputs, and the same localnet and client configuration files. Run the `testOriginalPrivateClaimLocalnet` test. It rejects an altered secret, verifies the proof, finalizes deployment and claim, and exports the finalized public state.

Run `noctium-runtime ARTIFACT_DIRECTORY --check-state STATE_FILE --expect-rejection` with the matching native profile. The artifact directory holds the bundle plan as `source-plan.json`, its `noctium.json`, the relation as `zkir/claim.zkir`, `ledger.params`, the original `runtime-config.json`, and `native-contract.json` with the finalized call's `address`. This re-executes the same claim against the Swift test's exported state in the native checker. [Private claim fixture workflow](native-contract.md#compile-the-actual-lean-source)

The K9 claim on macOS and in the iOS simulator needs evidence on Ledger 10.

A separate 18 December K9 receipt replay finalized a fresh Swift deployment at block 5 and claim at block 8 on its own disposable network. The live Rust auditor checked canonical inclusion, the submitted proof, and both public states before teardown. This run needs evidence on Ledger 10. See the [receipt replay procedure](private-claim-receipt-replay.md), [mobile receipts](private-claim-receipts-2026-12-18.json), and [four-host receipt report](private-claim-desktop-receipts-2026-12-18.json).

The SDK has not run on a physical device. It has no interface for an application's own wallet, node or journal. [Swift smoke tests](../../sdk/swift/Tests/NoctiumTests/WitnessSessionTests.swift) · [Follow-up issue](https://github.com/awjreynolds/noctium/issues/87)

To repeat the simulator test, run the package scheme against a booted simulator ID.

```sh
export TEST_RUNNER_NOCTIUM_SWIFT_PLAN="$PWD/build/swift-witness-plans/TypedWitness.scalarHost.control.json"
cd build/noctium-swift
xcodebuild test -scheme Noctium -destination "id=SIMULATOR_ID" \
  -parallel-testing-enabled NO -derivedDataPath ../swift-ios-test
```
