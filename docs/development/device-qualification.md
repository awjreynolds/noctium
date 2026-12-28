# Physical-device qualification

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

No physical phone has run this code yet. This page describes how to run it on one.
Each platform has one command. The command finds the phone, builds and installs a
test app, runs the scalar witness cases from [SDK host conformance](host-conformance.md),
removes the app and writes a report to `docs/development/device-conformance/`.

| Phone | Command from the repository root |
| --- | --- |
| Android | `bash scripts/proofs/qualify-device.sh android` |
| iPhone | `NOCTIUM_IOS_TEAM_ID=YOUR_TEAM_ID bash scripts/proofs/qualify-device.sh ios` |

Connect one phone with a USB cable and keep it unlocked. The command refuses to
run with no phone or with more than one. It ignores emulators, simulators and
devices connected over Wi-Fi.

## What you need

Both platforms need the Noctium toolchain on an Apple silicon Mac. The command
reads proving parameters from `build/verified-params` and the ScalarWitness bundle
from `build/experiments/scalar-witness/fixture/bundle`, both in the main checkout.
[prepare-qualification.py](../../sdk/typescript/test/prepare-qualification.py)
writes that bundle. Set `NOCTIUM_REPLAY_PARAMETERS` or `NOCTIUM_TYPED_WITNESS_BUNDLE`
to use other copies.
It checks every file against a pinned digest before it builds anything, and names a
missing file. An iPhone run needs `bls_midnight_2p9`. An Android run also needs
`bls_midnight_2p12` and the three files in `dust/11`.

### Android

- A phone with Android 7.0 or later and an arm64 processor.
- USB debugging. Open Settings, About phone, and tap Build number seven times.
  Then turn on USB debugging in Developer options and accept the key of this Mac.
- Docker, and free local port 39944. The ledger uses the two images named
  `NODE_IMAGE` and `RELAY_IMAGE` in `scripts/proofs/replay-bounded-scalars-finality.py`.
  The run never pulls an image. If one is missing, the command stops before the
  build and prints the `docker pull` command.
- The project Android tools under `build/toolchains`: `adb`, the NDK, the build
  tools, Kotlin and the JDK. A phone run does not need the emulator or its
  virtual device.

Some phones ask before they install an app over USB. Accept the prompt.

### iPhone

- iOS 17 or later. The SDK supports iOS 16, but XCTest in Xcode 27 does not. Tap
  Trust when the phone asks about this Mac.
- Developer Mode, under Settings, Privacy & Security. The phone restarts.
- Xcode 27 or later, signed in to an Apple account under Settings, Accounts.
- Network access. Xcode registers the phone and app. The command also downloads
  the Rust `aarch64-apple-ios` library into a temporary copy of the toolchain.

`NOCTIUM_IOS_TEAM_ID` holds the ten-character team ID. The command passes it to
Xcode and does not write it to the project or report. A paid team shows its ID on
the Apple Developer membership page. A free team does not. Create an Apple
Development certificate with Manage Certificates in Xcode, then read the `OU`
value that this command prints.

```sh
security find-certificate -c "Apple Development" -p | openssl x509 -noout -subject
```

A free personal team is enough. [Apple's limits](https://developer.apple.com/support/compare-memberships/)
for it are 10 App IDs, 3 devices and 3 installed apps on each phone. App IDs,
device registrations and provisioning profiles expire after 7 days. The command
uses 2 App IDs, one for the app and one for its tests, and reuses them for the
same team.

With a free team the first start fails until you trust the developer. The command
then waits. On the phone open Settings, General, VPN & Device Management, trust
your account and press Return. The app must be installed while you do this, so
run the command in a terminal.

The phone's name must not occur in the ordinary text of a report. Phone, Device
and any name of four to six digits or letters from A to F are refused. The command
then stops before the build and asks you to rename the phone until the run ends.
The default name iPhone and the marketing name, such as iPhone 17 Pro, are
accepted.

## Duration

Allow about 15 minutes for an Android phone and 10 for an iPhone. Nothing has run
on a phone yet, so these are estimates from the runs below on a 16-core Mac that
was also doing other work.

| Measured step | Time |
| --- | --- |
| All Android steps on the emulator, from an empty Cargo target to the finished report data | 10 minutes 12 seconds |
| iPhone builds with no phone and no signature: Mac verifier, Rust target, library and app | 4 minutes 57 seconds |
| The Android proof case on the emulator | 0.8 seconds |

Signing, installation and the first trust prompt add time on an iPhone. A run also
waits while another ledger holds port 39944.

Every run builds the Rust library and the Mac's own checks again in a private
directory and removes them at the end. Another checkout can replace files in the
shared build cache at any time. The run digests its build outputs, digests them again
at the end and refuses to write a report if one changed.

| Report | Digests |
| --- | --- |
| Android | Both APKs, the package they use, the library as `runtime`, `verifier` and `auditor` |
| iPhone | The test binary that contains the library as `tests`, the library as `runtime`, and `verifier` |

`verifier` is the Mac program that checks the phone's proof and writes the statement,
encoding and call data. `auditor` checks the receipts. The iPhone report does not
digest the host app NoctiumDeviceCheck, which starts the tests.

## What runs where

| Step | Android | iPhone |
| --- | --- | --- |
| Witness, wrong artifact, stale, crossed and cancelled cases | Phone | Phone |
| Proof and the SDK's own check of it | Phone | Phone |
| Deployment, lost submit reply, recovery and private commit | Phone | Not run |
| Verification of the public intent, with 22 altered fields | Mac | Mac |
| Comparison with a fresh Rust proof of the same inputs | Mac | Mac |
| Development ledger and receipt audit | Mac | Not run |

The ledger listens on `127.0.0.1` only, and the runner checks this before it
installs the submitting app. `adb reverse` carries port 39944 over the USB
connection. While that app is installed, any app on the phone can use the same port.
The ledger is disposable and holds only public development funds.

An iPhone has no equivalent. `devicectl` has no port forwarding command, and we
found no Apple documentation of a route from an app to a loopback port on the Mac.
Known workarounds listen on another interface of the Mac or add a relay to the app
over undocumented services. The runner uses neither.

The Mac cannot submit the iPhone's proof instead. The SDK exports the public
intent with a commitment to its binding randomness, and never the randomness that
sealing a transaction needs. The `swift-macos` report covers submission by the
same Swift package on a Mac, with a different proof. The iPhone report therefore
sets `submission` and `finalizedState` to `null` and lists them under `notRun`.

## What a report shows

The evidence kind is `device`. The checker derives it again from facts that the
phone reported. For an iPhone these are the `reality`, platform, device type and
transport from `devicectl`. For Android they are `ro.kernel.qemu`, `ro.boot.qemu`,
`ro.hardware` and the build fingerprint. A simulator or emulator report cannot use
a device name, and a device report cannot use a simulator or emulator name.

| Measurement | Meaning |
| --- | --- |
| `proofCaseSeconds` | The whole case with witness, refusals and proof. On Android it also includes app start |
| `proveLocallySeconds` | The time inside the SDK's `proveLocally()` call, measured by the test on the phone. The call creates the proof and verifies it |
| `peakMemoryBytes` | iPhone: the peak physical footprint that the app read about itself. Android: the highest resident size, sampled every 0.2 seconds, so a short peak can be missed |
| `appBytes` | The APK, or all files in the iPhone app. Both include the test fixture |
| `nativeBytes` | The Android JNI library, or the iPhone test binary that links the runtime |

The two memory values use different definitions. Do not compare them.

Reports hold the model and OS version, but no serial number, UDID, phone name,
team ID or account. The runner searches the finished report for the values below
and refuses to write it on a match. It cannot search for values shorter than four
characters.

| Phone | Values searched for |
| --- | --- |
| Android | The `adb` serial number, `ro.serialno` and `ro.boot.serialno`. The runner reads no phone name and no account |
| iPhone | The CoreDevice identifier, UDID, ECID, serial number, tunnel address, host names, phone name and team ID. The name is left out if it is iPhone or the marketing name. The runner reads no Apple account |

Compare all reports with one command. A phone without a report is listed as
pending and does not fail the comparison.

```sh
python3 -B scripts/proofs/sdk_device_conformance.py \
  docs/development/host-conformance/*.json \
  docs/development/device-conformance/*.json --pending browser --table
```

Leave out the `device-conformance` line until the first phone report exists.

The runner also prints this comparison. It fails while any desktop report is older
than the current source. The phone report is still saved.

## Limits

- One run covers one phone model, one OS version and one operation on a
  development ledger. It does not cover `PrivateClaim.claim` at K9, other phones,
  background execution, thermal limits, battery use or a public network.
- The apps are development builds. They are not store packages.
- An emulator that falsifies every property listed above would pass as a phone.
- The check of a saved report does not prove that a run took place. It checks the form
  of the report, its source and artifact digests, and that hosts agree. A report written by
  hand with fresh IDs would pass.
- A report does not approve a release.
- `tests/test_device_qualification.py` uses fake `adb` and `devicectl` programs.
  It exercises the runner only and is not device evidence.
- The device app was built for arm64 iOS without a signature. The same project
  passed its tests on a simulator. The Android steps passed on the project
  emulator, with the ledger and lost reply. Closing the terminal during the ledger
  step there removed the app, the port forward, the containers and the work
  directory. Signing, installation on an iPhone and `devicectl device copy from`
  have not run, because a simulator does not support that copy.

## Cleanup

The command removes its app, the port forward, the ledger containers and its work
directory, even after a failure or when you close the terminal. If you unplug the
phone during a run, it tells you to remove the app yourself. Run
`adb uninstall org.noctium.sdk.tests`, or delete NoctiumDeviceCheck from the Home
Screen. The next run checks for the app before it builds, and refuses to continue
while the app is installed.

Unplugging an Android phone also ends the port forward. If the phone is still
connected and the forward remains, the command fails and prints the command to
run: `adb reverse --remove tcp:39944`. The next run refuses to use a forward that
already exists.

After a failed iPhone run, `build/experiments/device-ios.log` holds the Xcode output. It
can name your phone and account, so do not share or commit it. A successful run
deletes it.

These stay until you remove them:

- USB debugging or Developer Mode on the phone, and its trust in this Mac.
- For an iPhone, the Apple Development certificate in your keychain, the
  provisioning profiles in Xcode, and the phone and App IDs in your Apple account.
