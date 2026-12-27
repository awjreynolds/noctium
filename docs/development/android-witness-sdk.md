# Kotlin witness SDK for Android

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

The Kotlin SDK runs Noctium host-control plans and generates and verifies proofs on Android through the shared Rust runtime. The Android archive links one arm64-v8a native library and needs no Node process. Use a worker thread for witness execution and local proving.

The SDK cannot submit a transaction to a public network. The default archive runs witnesses and proofs and has no transaction client. An archive built with `--localnet` can complete a transaction only on the local development network. An application cannot connect its own wallet, node or journal. Another program cannot submit the proof either, because the SDK returns a commitment in place of the randomness that sealing needs.

## Build and import

Install Rust 1.100.0, JDK 21, Kotlin, CMake, Android SDK Platform 35 and the Android NDK. Set `ANDROID_SDK_ROOT` and `ANDROID_NDK_HOME` to their installation directories. Put `cargo`, `kotlinc`, `python3` and `zip` on your path.

```sh
rustup target add --toolchain 1.100.0 aarch64-linux-android
bash sdk/android/package.sh build/noctium-android.aar
```

Add the AAR to your Android application and link the Kotlin standard library. The archive targets API 24 and newer on arm64 and includes the keep rules for its JNI entrypoints. The build uses the locked Rust runtime and aligns native ELF segments to 16 KiB. [Android NDK build guide](https://developer.android.com/ndk/guides/other_build_systems) · [Android page-size requirements](https://developer.android.com/guide/practices/page-sizes)

## Run a witness

Compile your `noctium_control` declaration with `--emit control`. Pass the emitted plan, invocation inputs and host capability registrations in the Control ABI's UTF-8 begin envelope.

```kotlin
import org.noctium.sdk.WitnessSession

WitnessSession.open(beginEnvelope).use { session ->
    val step = session.advance()
    // Inspect the private host step and dispatch any registered callback.
}
```

On `need_host`, retrieve the separate private request with `privateRequest()`. Pass the exact correlated JSON reply to `resume()` and advance again. Use `typed = false` for a v1 reply. `cancel()` invalidates the pending callback, and `close()` frees the native invocation. `NoctiumFailure.status` carries the native error code. Keep step data, provider arguments and staged writes out of application logs. The app owns the copies it receives as byte arrays. [Control ABI](../../runtime/include/noctium_control.h)

## Prove a completed witness

Use `NativeWitness.open` for a ledger entrypoint. Provide the native target descriptor with the bundle directory's canonical path, the independently pinned manifest digest, the entrypoint and ledger parameters. Provide the exact bundled control plan, the initial state, the matching SRS bytes and the begin envelope containing the inputs and host context. [Target and proof descriptors](../../runtime/include/noctium_native.h)

```kotlin
import org.noctium.sdk.NativeWitness

NativeWitness.open(targetDescriptor, initialState, chainParameters, srs, controlPlan, beginEnvelope).use { invocation ->
    runCallbacksUntilCompleted(invocation.session)
    invocation.prepareProof(proofDescriptor).use { proof ->
        val publicIntent = proof.proveLocally()
    }
}
```

`chainParameters` holds the current ledger parameters of the chain that will run the call, in tagged Ledger 10 encoding. Read them again for each attempt. A Midnight indexer returns them as hex, with or without a `0x` prefix, for the GraphQL query `{ block { ledgerParameters } }`, and `DevelopmentLocalnet` returns them as hex in the `chainParameters` field of `context()`. Empty, malformed or oversized bytes give status 8. The witness checks them when it opens, before any provider is asked. If the chain's parameters change while the providers answer, the client refuses the call with `ChainParametersChanged`. Open a new witness with the new bytes.

The application supplies `runCallbacksUntilCompleted`. Successful preparation consumes the target and witness. Proving retains the private preimage in the native runtime and returns the verified public intent projection.

For an entrypoint supplied with explicit inputs, use `NativeProof.open(descriptor, configuration, chainParameters, srs)`. The descriptor includes the bundle's canonical path, manifest and parameter digests, profile, K, TTL, proof capability and maximum response size. The private configuration contains the declared inputs and initial state. [Native proof descriptor](../../runtime/include/noctium_native.h)

## Fund and submit on the development localnet

Build with `bash sdk/android/package.sh --localnet build/noctium-android-localnet.aar` to include the development adapter. The default archive leaves out everything in this section. The adapter authenticates the pinned development genesis and accepts a loopback endpoint. Use the native header's configuration, transaction descriptor and deployment setup. Supply a funded public development seed to fund a transaction. [Development stack](../../scripts/localnet10/README.md) · [Native client interface](../../runtime/include/noctium_native.h)

```kotlin
import org.noctium.sdk.DevelopmentLocalnet
import org.noctium.sdk.DevelopmentTransaction.Command
import org.noctium.sdk.startDevelopmentCall

DevelopmentLocalnet(configuration, developmentSeed).use { adapter ->
    provedWitness.startDevelopmentCall(clientDescriptor).use { call ->
        drive(call, adapter, call.send(Command.PREPARE))
        storeRecoveryContext(call.recoveryContext())
        drive(call, adapter, call.send(Command.SUBMIT))
        observeUntilFinalized(call, adapter)
        drive(call, adapter, call.send(Command.COMMIT))
    }
}
```

Save the proof result with the inputs shown to the owner. Set
`ApprovalSubject.intentSha256` from `intentSha256` for a call or
`deploymentIntentSha256` for deployment. Both funding and signing must
match this value. A missing digest gives native status 9. A malformed or
different digest gives status 10. Never copy the expected digest from
the pending request or hash the public projection.

The application supplies the driver, storage and finality loop. The driver passes each pending step to `resolve`. Funding and signing need a decision from the wallet owner. `approvalRequest(pending, expecting)` returns a copy of the contract, event, entrypoint, intent digest, network, fee limit and request ID, or throws when Rust asks for any other action. Pass that value to `resolve` to approve it. An unapproved funding request throws. An unapproved signing request records a refusal. No other request accepts an approval. The call takes ownership of the witness's staged private writes. Persist `recoveryContext()` in app-private storage before submitting. Keep the handle until the runtime acknowledges durable state and accepts `close()`. A refused `close()` throws and keeps the handle. `close(adapter)` fails any pending request, reloads the journal record and tries again. It never funds, signs or broadcasts. After a restart, open the same journal with `DevelopmentLocalnet(configuration)` and recover with `DevelopmentTransaction.recover(clientDescriptor, context, transactionId)`. Supply the transaction ID you saved outside the journal. If the record holds any other transaction, the first step returns `step_error` with `noctium_client_Identity`, and Rust refuses every later command except `RELOAD`. Remove the funding cache, source and DUST digest fields for this recovery-only adapter. Resolve recovery requests, observe a finalized receipt, then send `COMMIT` to acknowledge the private writes. Keep the recovery bytes and private host values out of logs.

If `send` or `advance` throws `NoctiumFailure` with status 5, nothing changed. Call it again when another native call has ended. If `resolve` reports the same limit, retry with the same pending bytes and approval when a slot opens. The native client keeps any completed reply, so retrying resumes the request without repeating a broadcast, journal write or private state change.

Pass a returned step to `DevelopmentTransaction.Refusal.read(step)` to find an outcome that needs its own response. It returns null for any other step.

- `StaleState`: the contract state changed after the call was proved. The wallet was not asked. A witness or proof handle always starts from the initial state of its own deployment, so no call from this handle can succeed after any change. A call on a later state needs `noctium_client_contract_call_start` or `noctium_client_contract_witness_start` from the [C ABI](native-client-abi.md). This package does not wrap them yet.
- `OutsideTimeToDismiss`: The work before fee collection exceeds the ledger time limit for this transaction size. Split the call into smaller calls.
- `ChainParametersChanged`: the chain's ledger parameters differ from the ones that the call was proved with. A difference in the fee prices alone is accepted. The wallet was not asked. Read the parameters from the chain again and prove a new call.
- `NoRecord`: the journal holds no such attempt. Do not wait for it. This says nothing about the chain. If the journal was lost, the call may have landed, so read the contract state first.
- `IncludedElsewhere`: another finalized transaction carried this attempt, so it can never land again. The call may have failed there, and no private write was committed. Read the contract state before deciding what to do.
- `StateSuperseded`: the call is finalized and took effect. Another transaction also changed the contract after the call was prepared. No private write was committed. Never repeat the call. Keep the journal record, because it holds the staged private values. Read the contract state and reconcile them.
- `FailedInPart`: the call is finalized, but it failed in part. The fee was taken. `guaranteedPartApplied` is true when the part before the checkpoint, or token movements, also took effect. No private write was committed. Read the contract state and the balances. Never repeat the call blindly.
- `Rejected`: final. The attempt can never land. Either the chain adapter reported from the first submission that no node can have taken it, or its time to live passed and Rust's own complete scan of finalized blocks did not find it. Prove a new call if it is still needed. Rust reports this one as a finished step with phase `Rejected`, without an error.
- `Conflicted`: the call was accepted and took effect, but the private store held another revision than the call was prepared on, so none of its private writes was applied. Never repeat the call. Keep the journal record, because it holds the staged private values. Read the contract state and reconcile the private state. Rust reports this one after a commit, or on recovery, as a finished step with phase `Conflicted`, without an error. Treat it as an accepted call, not as a failed one.
- `ReportedExpired`: not final. A relay reported the expiry, and Rust could not check it. The transaction may still land, so a replacement can take effect twice. `DevelopmentLocalnet` reads the chain itself and never reports this one.

After `IncludedElsewhere`, `StateSuperseded` or `FailedInPart`, Rust refuses to submit the attempt again, also after a reload. The journal does not record `IncludedElsewhere` or `StateSuperseded`. It records `FailedInPart` only when the contract state at the checkpoint is the one Rust predicted, and Rust then reports a finished step with phase `PartiallyAccepted`. A recovered transaction must observe the chain to learn the others.

A recovered attempt that was prepared or cancelled but never submitted has no refusal, so `Refusal.read` returns null. Read `phase` in the first finished step. `Prepared` or `Cancelled` means that this journal never sent the attempt, because Rust writes `Submitted` to the journal before it broadcasts. Observing such an attempt cannot give an outcome.

Use `startDevelopmentDeployment(clientDescriptor, setup)` to fund and deploy the retained deployment. For an explicit-input proof, call `startDevelopmentCall(clientDescriptor, setup)` with its private journal setup. [Development instrumentation](../../sdk/android/tests/DevelopmentSmoke.kt)

## Run the Android smoke test

Use an arm64 Android emulator. Set `ANDROID_SDK_ROOT` to the SDK with platform 35 and Build Tools 35.0.0, and set `KOTLIN_HOME` to the Kotlin installation. Select your disposable emulator serial with `adb devices`.

```sh
.lake/build/bin/noctium compile tests/WitnessSource.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit control --output build/android-witness-plans
bash sdk/android/tests/package-smoke.sh build/noctium-android.aar \
  build/android-witness-plans/TypedWitness.scalarHost.control.json build/noctium-witness-smoke.apk
bash sdk/android/tests/check-smoke-emulator.sh EMULATOR_SERIAL &&
  adb -s EMULATOR_SERIAL install build/noctium-witness-smoke.apk &&
  adb -s EMULATOR_SERIAL shell am instrument -w -r org.noctium.sdk.tests/.WitnessSmoke
```

Pass a fourth argument to `package-smoke.sh` to include the authenticated proof case. Point it at a directory containing `bundle/` for the scalar typed-witness claim, the matching K9 parameters in `srs`, and its pinned descriptor in `target.json`. The APK copies the bundle into app-private storage and supplies `bundleDirectory`.

### Record the proof preflight

For a proof run, select a booted API 35 ARM64 emulator. Set `SERIAL` to its explicit serial, `FIXTURE` to the public proof directory, and `MANIFEST_SHA256` to the independently approved digest of its bundle manifest. Use the emulator executable from the SDK used to start this image. Run from the repository root.

```sh
export ADB="$ANDROID_SDK_ROOT/platform-tools/adb"
export ANDROID_EMULATOR="$ANDROID_SDK_ROOT/emulator/emulator"
aar=build/noctium-android.aar
apk=build/noctium-k7-proof.apk
bash sdk/android/tests/package-smoke.sh "$aar" \
  build/android-witness-plans/TypedWitness.scalarHost.control.json "$apk" "$FIXTURE"
python3 sdk/android/tests/check-smoke-proof.py "$SERIAL" "$aar" "$apk" "$MANIFEST_SHA256" \
  > build/android-k7-preflight.json &&
  "$ADB" -s "$SERIAL" install "$apk" &&
  "$ADB" -s "$SERIAL" shell am instrument -w -r org.noctium.sdk.tests/.WitnessSmoke
```

The read-only preflight checks the default AAR, matching APK ARM64 library, K9 parameter digest, bundle inventory and `TypedWitness.ScalarWitness.claim` witness binding against the Ledger 10.1.0.0-rc.2 and ZKIR 4.0.0-rc.2 profile. A wrong package or profile stops the command before device access. A wrong emulator ABI stops installation. The JSON records the serial, API, ABI, build fingerprint, host emulator binary version, artifact hashes and replay arguments. The host version describes the selected executable. The preflight does not identify the running emulator process independently.

Keep the preflight JSON with the instrumentation output. Require `INSTRUMENTATION_CODE: -1` and `Noctium Android authenticated witness proof passed`. The witness-only APK omits the proof marker. A preflight result alone establishes neither native proof verification nor agreement with a Rust reference run. For cross-host qualification, retain the matching Rust proof report and compare the typed callback replies, result and public statement on the same pinned inputs. The historical receipts below cover their original builds.

Exercise the host checks without an Android SDK using `python3 -m unittest discover -s sdk/android/tests -p 'test_check_*.py'`. The tests use the tracked scalar operation, synthetic packages and simulated device responses.

### Development transaction test

Pass `--localnet` to `package-smoke.sh` and use the localnet AAR. Add `localnet/client.json`, `localnet/localnet.json` and `localnet/params/` to the public proof fixture. The parameter directory contains the pinned DUST files and the K12 SRS selected by the DUST circuit. The test replaces the journal and cache paths with app-private paths.

```sh
adb -s EMULATOR_SERIAL reverse tcp:29944 tcp:29944
adb -s EMULATOR_SERIAL shell am instrument -w -r org.noctium.sdk.tests/.DevelopmentSmoke
```

Use the test's loopback endpoint on port 29944 and run funded tests sharing the same development seed serially. Check for instrumentation code `-1` and the transaction and private recovery result.

## Reproduce the original one-time claim

Use the same development APK command with a fixture directory for `PrivateClaim.claim`. Include its authenticated `bundle/`, the K9 parameters in `srs` and the pinned proof options in `target.json`. Add the public development inputs from the claim fixture generator as `synthetic-claim.json`. This file selects the K9 case and becomes an APK test asset. Use synthetic inputs. [Fixture generation](native-contract.md#compile-the-actual-lean-source)

Capture the instrumentation output. Expect code `-1` and the marker `Noctium Android K9 private claim passed`. Decode the hex following `NOCTIUM_PUBLIC_STATE` into a binary state file. For the native replay check, use the bundle plan as `source-plan.json`, its `noctium.json`, its relation as `zkir/claim.zkir`, `ledger.params`, the synthetic inputs as `runtime-config.json` and a `native-contract.json` containing the finalized contract address under `address`. [Native replay workflow](swift-witness-sdk.md#qualification)

```sh
noctium-runtime ARTIFACT_DIRECTORY --check-state STATE_FILE --expect-rejection
```

## Qualification

These reports record Kotlin proofs on the Android 35 arm64 emulator: an [SDK
call](host-conformance/android-emulator.json) and a [K9
claim](private-claim-hosts-all-2026-12-26.json). Each names its target and circuit size. Larger
circuits are allowed, but not yet proved on a phone or recorded here. No proof has run on a physical
Android phone.

The SDK takes the public parameters as one byte array, which holds at most 2,147,483,647 bytes. The
parameters for K23 have 1,610,613,124 bytes and fit. Those for K24 have 3,221,225,860 bytes, so K23
is the largest circuit that an Android application can prove. This is a calculation from the sizes.
[Memory and time by circuit size](portable-artifacts.md#circuit-size-and-memory)

On ZKIR 3.2.1 the default proof APK passed on the arm64 AOSP Android 35 emulator with Rust 1.100.0, NDK r30, Kotlin 1.9.24 and Temurin 21. It completed five typed callbacks, read a staged value, rejected a crossed reply, and generated and verified a K7 proof after producing result 14. It rejected an altered control plan and an incomplete witness. The default AAR measured 7,343,471 bytes. [Witness instrumentation](../../sdk/android/tests/WitnessSmoke.kt)

The transaction test of the development APK deploys and calls the typed-witness contract. It rejects an altered signing request and detach during active work. A fresh client and seedless adapter reopen the on-disk journal and recover the exact sealed transaction bytes. The private value is committed after finality. A finalized run needs evidence on Ledger 10. [Transaction instrumentation](../../sdk/android/tests/DevelopmentSmoke.kt)

Physical Android hardware remains unverified.

A 26 December Ledger 10 K9 receipt replay finalized a fresh Android deployment at block 9 and claim at block 12 on its own disposable network. The live Rust auditor checked canonical inclusion, the submitted proof, and both public states before teardown. See the [receipt replay procedure](private-claim-receipt-replay.md), [mobile receipts](private-claim-receipts-2026-12-26.json), and [four-host receipt report](private-claim-desktop-receipts-2026-12-26.json). Physical Android hardware remains unverified.
