"""Use synthetic file bytes and host streams without invoking an SDK or node."""

from copy import deepcopy
from contextlib import contextmanager
import errno
from hashlib import sha256
import importlib
import json
import sys
from pathlib import Path
import subprocess
from types import SimpleNamespace
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts/proofs"))
handoff = importlib.import_module("private_claim_handoff")
replay = importlib.import_module("replay-private-claim-receipts")


class HandoffTest(unittest.TestCase):
    def setUp(self):
        experiments = ROOT / "build/experiments"
        experiments.mkdir(parents=True, exist_ok=True)
        scratch = tempfile.TemporaryDirectory(prefix="private-claim-handoff-test.", dir=experiments)
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.fixture = self.root / "proof"
        self.funding = self.root / "funding"
        (self.fixture / "bundle/keys").mkdir(parents=True)
        verifier = b"fixture verifier"
        (self.fixture / "bundle/keys/entrypoint.verifier").write_bytes(verifier)
        manifest = handoff.encode({"entries": [{"path": "keys/entrypoint.verifier",
                                                "sha256": sha256(verifier).hexdigest()}]})
        (self.fixture / "bundle/manifest.json").write_bytes(manifest)
        synthetic = b'{"source":"synthetic test placeholder"}'
        srs = b"fixture proof parameters"
        (self.fixture / "synthetic-claim.json").write_bytes(synthetic)
        (self.fixture / "srs").write_bytes(srs)
        self.record = {
            "material": dict(manifestSha256=sha256(manifest).hexdigest(), srsSha256=sha256(srs).hexdigest()),
            "specification": {"policy": dict(networkId="undeployed", genesis=handoff.K7["GENESIS"],
                                              specVersion=2001100, transactionVersion=4,
                                              profile=handoff.K9["PROFILE"], maxDust=10**22)},
        }
        (self.fixture / "target.json").write_bytes(handoff.K9["target_bytes"](self.record["material"]))
        funding = {"bls_midnight_2p13": b"fixture dust params"}
        for name in handoff.FUNDING["DUST"]:
            funding[name] = ("fixture " + name).encode()
        for name, payload in funding.items():
            target = self.funding / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(payload)
        dust_srs = sha256(funding.pop("bls_midnight_2p13")).hexdigest()
        self.enterContext(patch.object(handoff, "reviewed_record", return_value=self.record))
        # runpy functions retain their own globals, independently of the returned namespace.
        self.enterContext(patch.dict(handoff.K9["fixture_pins"].__globals__, {"SYNTHETIC": sha256(synthetic).hexdigest()}))
        self.enterContext(patch.dict(handoff.FUNDING, {
            "SRS": {13: dust_srs},
            "DUST": {name: sha256(payload).hexdigest() for name, payload in funding.items()},
        }))
        self.state = b"public test state"
        self.states = {"Deploy": (10, "a" * 64), "Call": (len(self.state), sha256(self.state).hexdigest())}
        self.enterContext(patch.object(handoff, "STATE", self.states))
        self.start = {"height": "1", "blockHash": "1" * 64}
        self.pair = {"deployment": self.row("Deploy", 2), "call": self.row("Call", 5)}

    def row(self, event, height):
        token = lambda n: f"{n:064x}"
        size, state = self.states[event]
        return dict(blockHash=token(height), finalizedHash=token(height + 1),
                    height=str(height), finalizedHeight=str(height + 1), contractAddress=token(100),
                    transactionId=token(height + 100), intentId=token(height + 200), event=event,
                    extrinsicHash=token(height + 300), extrinsicIndex=4,
                    contractStateBytes=size, contractStateSha256=state)

    def stage(self, host):
        work = self.root / host
        work.mkdir(exist_ok=True)
        return handoff.stage(host, work, self.fixture, self.funding)

    def test_host_layout_and_dev_chain_settings(self):
        for host, localnet, target, claim in (
            ("swift", ".", "proof.json", "runtime-config.json"),
            ("android", "localnet", "target.json", "synthetic-claim.json"),
        ):
            with self.subTest(host=host):
                out = self.stage(host)
                settings = json.loads((out / localnet / "localnet.json").read_bytes())
                client = json.loads((out / localnet / "client.json").read_bytes())
                descriptor = json.loads((out / target).read_bytes())
                self.assertEqual(client["policy"]["genesis"], handoff.K7["GENESIS"])
                self.assertEqual(client["policy"]["maxDust"], str(10**22))
                self.assertEqual(client["capabilities"]["funding"], "development")
                self.assertEqual(settings["endpoint"], handoff.K7["ENDPOINT"])
                self.assertEqual(settings["endpoint"], settings["parameterSource"])
                self.assertEqual(settings["publicDevelopmentGenesis"], True)
                self.assertEqual((settings.get("parameterCache"), descriptor.get("bundleDirectory")),
                                 (str(out / "params"), str(out / "bundle")) if host == "swift" else (None, None))
                self.assertEqual(descriptor["ttl"], 1)
                self.assertEqual(descriptor["k"], 9)
                self.assertEqual(descriptor["trustedManifestSha256"], self.record["material"]["manifestSha256"])
                self.assertEqual(descriptor["proofParametersSha256"], self.record["material"]["srsSha256"])
                self.assertEqual((out / claim).read_bytes(), (self.fixture / "synthetic-claim.json").read_bytes())
                for name in ["bls_midnight_2p13", *handoff.FUNDING["DUST"]]:
                    self.assertEqual((out / localnet / "params" / name).read_bytes(), (self.funding / name).read_bytes())
                self.assertEqual({str(p.relative_to(out)) for p in out.rglob("*") if p.is_file()}, {
                    claim, target, "srs", "bundle/manifest.json", "bundle/keys/entrypoint.verifier",
                    *(str(Path(localnet) / name) for name in ("client.json", "localnet.json")),
                    *(str(Path(localnet) / "params" / name) for name in ["bls_midnight_2p13", *handoff.FUNDING["DUST"]]),
                })

    def test_stage_refuses_substitutions_and_unpinned_private_inputs(self):
        changes = (self.fixture / "target.json", self.fixture / "synthetic-claim.json",
                   self.fixture / "srs", self.fixture / "bundle/manifest.json",
                   self.fixture / "bundle/keys/entrypoint.verifier", self.funding / "bls_midnight_2p13",
                   self.funding / "dust/10/spend.prover")
        for path in changes:
            with self.subTest(path=path.name):
                previous = path.read_bytes()
                path.write_bytes(previous + b"x")
                with self.assertRaises(ValueError):
                    self.stage("swift")
                path.write_bytes(previous)
                self.assertFalse((self.root / "swift/funded-fixture").exists())
        extra = self.fixture / "bundle/private.json"
        extra.write_text("extra")
        with self.assertRaises(ValueError):
            self.stage("android")
        extra.unlink()
        extra.symlink_to(self.fixture / "synthetic-claim.json")
        with self.assertRaises(ValueError):
            self.stage("android")
        self.assertFalse((self.root / "android/funded-fixture").exists())

    def android_stream(self, pair=None, *, state=None):
        return b"\n".join([
            b"INSTRUMENTATION_RESULT: stream=Noctium Android witness passed",
            handoff.ANDROID_MARKER.encode(), handoff.encode(self.pair if pair is None else pair),
            handoff.ANDROID_STATE.encode() + (self.state if state is None else state).hex().encode(),
            b"INSTRUMENTATION_CODE: -1",
        ])

    def test_android_uses_funded_selector_and_validates_inline_state(self):
        good = self.android_stream()
        self.assertEqual(handoff.receipts("android", good, 0, self.start), self.pair)
        for bad in (good.replace(b"K9 private claim passed", b"K9 proof-only passed"),
                    good.replace(b"CODE: -1", b"CODE: 0"), good + b"\nsecret=x",
                    good.replace(b'"event":"Call"', b'"event":"Call","event":"Call"'),
                    self.android_stream(state=b"x" * len(self.state))):
            with self.assertRaises(ValueError):
                handoff.receipts("android", bad, 0, self.start)
        with self.assertRaises(ValueError):
            handoff.receipts("android", good, 1, self.start)

    def test_swift_uses_funded_selector_and_validates_public_state_file(self):
        name = "swift-claim-0123456789abcdef.state"
        record = dict(self.pair, stateFile=name)
        path = self.root / name
        path.write_bytes(self.state)
        good = b"\n".join([
            (handoff.SWIFT_CASE + " started.").encode(),
            handoff.SWIFT_MARKER.encode() + handoff.encode(record),
            (handoff.SWIFT_CASE + " passed (1.0 seconds).").encode(),
        ])
        self.assertEqual(handoff.receipts("swift", good, 0, self.start, swift_fixture=self.root), self.pair)
        start, marker, passed = good.splitlines()
        buffered = b"\n".join([start, passed, marker])
        self.assertEqual(handoff.receipts("swift", buffered, 0, self.start, swift_fixture=self.root), self.pair)
        for bad in (buffered + b"\n" + marker, b"\n".join([passed, start, marker]),
                    good.replace(b"testOriginalPrivateClaimLocalnet", b"testK9PrivateClaimProofOnly"),
                    good.replace(name.encode(), b"../" + name.encode()),
                    good.replace(b" passed ", b" skipped "), good + b"\n" + good):
            with self.assertRaises(ValueError):
                handoff.receipts("swift", bad, 0, self.start, swift_fixture=self.root)
        path.unlink()
        actual = self.root / "state"
        actual.write_bytes(self.state)
        path.symlink_to(actual)
        with self.assertRaises(ValueError):
            handoff.receipts("swift", good, 0, self.start, swift_fixture=self.root)

    def test_swift_runner_pins_and_launches_the_resolved_debug_suite(self):
        work = self.root / "swift"
        debug = work / "build/debug"
        actual_debug = work / "build/arm64-apple-macosx/debug"
        suite = actual_debug / "NoctiumPackageTests.xctest"
        binary = suite / "Contents/MacOS/NoctiumPackageTests"
        binary.parent.mkdir(parents=True)
        binary.write_bytes(b"fixture Swift test binary")
        debug.symlink_to(actual_debug, target_is_directory=True)
        archive = work / "libnoctium_runtime.a"
        archive.write_bytes(b"fixture runtime archive")
        output = subprocess.CompletedProcess([], 0, stdout=b"fixture test output")
        build_files = {"swiftRuntime": archive, "swiftTests": debug / binary.relative_to(actual_debug)}
        with (
            patch.dict(replay.SWIFT, {"build": lambda work: build_files}),
            patch.object(replay.subprocess, "run", return_value=output) as launch,
            patch.object(handoff, "receipts", return_value=self.pair),
        ):
            run, pins = replay.swift_runner(work, self.fixture)
            self.assertEqual(pins["swiftTests"], handoff.file_pin(binary))
            debug.unlink()
            self.assertEqual(run(self.start), self.pair)
        self.assertEqual(launch.call_args.args[0], ["xcrun", "xctest", "-XCTest", handoff.SWIFT_SELECTOR, suite])

    def test_swift_runner_refuses_build_paths_outside_owned_work(self):
        work = self.root / "swift"
        work.mkdir()
        runtime = self.root / "external-runtime.a"
        runtime.write_bytes(b"fixture external runtime")
        alias = work / "libnoctium_runtime.a"
        alias.symlink_to(runtime)
        with patch.dict(replay.SWIFT, {"build": lambda work: {"swiftRuntime": alias}}):
            with self.assertRaises(ValueError):
                replay.swift_runner(work, self.fixture)

    def test_receipt_rejects_crossed_or_malformed_data(self):
        mutations = {
            "contractAddress": "8" * 64, "transactionId": self.pair["deployment"]["transactionId"],
            "intentId": self.pair["deployment"]["intentId"], "event": "Deploy", "extrinsicIndex": True,
            "contractStateBytes": True, "contractStateSha256": "a" * 64, "height": "05",
            "finalizedHeight": "4", "blockHash": self.pair["deployment"]["finalizedHash"],
            "privateWitness": "unexpected",
        }
        for field, value in mutations.items():
            with self.subTest(field=field):
                pair = deepcopy(self.pair)
                pair["call"][field] = value
                with self.assertRaises(ValueError):
                    handoff.receipts("android", self.android_stream(pair), 0, self.start)
        with self.assertRaises(ValueError):
            handoff.receipts("android", self.android_stream(), 0, {"height": "2", "blockHash": "9" * 64})

    def test_android_cleanup_after_instrumentation_failure(self):
        calls = []
        apk = self.root / "app.apk"

        def adb(*arguments, timeout):
            calls.append(arguments)
            if arguments[-1] == "sys.boot_completed":
                return "1"
            if arguments[-1] == "ro.boot.qemu.avd_name":
                return "owned-avd"
            if arguments[0] in ("shell", "reverse") and "instrument" not in arguments:
                return ""
            if arguments[0] in ("install", "uninstall"):
                return "Success"
            raise RuntimeError("instrumentation failure")

        def dispatch(*arguments, timeout=15):
            return adb(*arguments, timeout=timeout)

        with patch.dict(replay.ANDROID, {"command": lambda *args: None}):
            with self.assertRaisesRegex(RuntimeError, "instrumentation failure"):
                replay.instrument(dispatch, {}, apk, "owned-avd", "emulator-5580", "test-app")
        relay = replay.ANDROID_K7["PORT"]
        self.assertEqual(calls[-5:], [
            ("reverse", "--no-rebind", relay, relay), ("install", apk),
            ("shell", "am", "instrument", "-w", "-r", handoff.ANDROID_SELECTOR),
            ("uninstall", "test-app"), ("reverse", "--remove", relay),
        ])

    def test_driver_audits_and_waits_only_between_ledgers(self):
        work = self.root / "run"
        work.mkdir()
        ledger = []
        pairs = {"swift": self.pair, "android": deepcopy(self.pair)}
        for row in pairs["android"].values():
            for key in ("contractAddress", "transactionId", "intentId", "extrinsicHash"):
                row[key] = sha256(row[key].encode()).hexdigest()
        binds = 0
        auditor = self.root / "auditor"
        auditor.write_bytes(b"fixture auditor")
        auditor.chmod(0o700)
        args = SimpleNamespace(raw=self.root, funding_cache=self.funding, host=["swift", "android"], execute=True,
                               auditor=auditor, auditor_sha256=handoff.file_pin(auditor))

        @contextmanager
        def disposable(prefix, *, separate_relay_bridge):
            self.assertIs(separate_relay_bridge, True)
            ledger.append(("start", prefix))
            try:
                yield handoff.K7["ENDPOINT"]
            finally:
                ledger.append(("stop", prefix))

        def bind(address):
            nonlocal binds
            self.assertEqual(address, ("127.0.0.1", 39944))
            binds += 1
            ledger.append(("bind", binds))
            if binds == 2:
                raise OSError(errno.EADDRINUSE, "previous relay still held the port")

        @contextmanager
        def socket():
            yield SimpleNamespace(bind=bind)

        def run(host, start):
            self.assertEqual(start, self.start)
            ledger.append(("sdk", host))
            return pairs[host]

        def audit(endpoint, receipts, start, binary, pin, params):
            self.assertEqual((endpoint, receipts, start, binary, pin),
                             (handoff.K7["ENDPOINT"], pairs[params.parents[1].name], self.start,
                              work / "receipt-auditor", args.auditor_sha256))
            self.assertEqual(handoff.file_pin(binary), handoff.file_pin(auditor))
            self.assertTrue(params.is_file())
            ledger.append(("audit", start))

        with (
            patch.object(handoff, "retained_fixture", return_value=self.fixture),
            patch.object(replay, "swift_runner", return_value=(lambda start: run("swift", start),
                                                                 {"swiftTests": "a" * 64})),
            patch.object(replay, "android_runner", return_value=(lambda start: run("android", start),
                                                                   {"androidTests": "b" * 64})),
            patch.object(replay, "audit", side_effect=audit),
            patch.object(replay.socket, "socket", side_effect=socket),
            patch.object(replay.time, "monotonic", side_effect=[0, 0]),
            patch.object(replay.time, "sleep", side_effect=lambda seconds: ledger.append(("sleep", seconds))),
            patch.object(replay.CHAIN, "disposable_node", disposable),
            patch.dict(handoff.K7, {"capture_start": lambda endpoint: self.start}),
        ):
            report = replay.replay(args, work)
        self.assertEqual([event for event, _ in ledger], [
            "bind", "start", "sdk", "audit", "stop",
            "bind", "sleep", "bind", "bind", "start", "sdk", "audit", "stop",
        ])
        self.assertEqual(ledger[6], ("sleep", 0.2))
        for host, pair in pairs.items():
            self.assertEqual(report["hosts"][host]["receipts"], pair)

    def test_loopback_probe_does_not_retry_an_occupied_port(self):
        busy = OSError(errno.EADDRINUSE, "port in use")
        with patch.object(replay.socket, "socket") as socket, patch.object(replay.time, "sleep") as sleep:
            socket.return_value.__enter__.return_value.bind.side_effect = busy
            with self.assertRaises(OSError) as caught:
                replay.probe_loopback(39944)
            self.assertIs(caught.exception, busy)
            socket.return_value.__enter__.return_value.bind.assert_called_once_with(("127.0.0.1", 39944))
            sleep.assert_not_called()

    def test_loopback_handoff_stops_at_deadline_and_propagates_other_errors(self):
        for reason, clock, delays in (
            (errno.EADDRINUSE, [0, 9.875, 10], [0.125]),
            (errno.EACCES, [0, 0], []),
        ):
            with (
                self.subTest(reason=reason),
                patch.object(replay.socket, "socket") as socket,
                patch.object(replay.time, "monotonic", side_effect=clock),
                patch.object(replay.time, "sleep") as sleep,
            ):
                bind = socket.return_value.__enter__.return_value.bind
                bind.side_effect = OSError(reason, "port unavailable")
                with self.assertRaises(OSError) as caught:
                    replay.wait_for_loopback_release(39944)
                self.assertEqual(caught.exception.errno, reason)
                self.assertEqual(bind.call_count, len(delays) + 1)
                self.assertEqual([call.args[0] for call in sleep.call_args_list], delays)

    def test_relay_bridge_is_opt_in_and_removed_after_success(self):
        chain = replay.CHAIN
        for isolated in (False, True):
            with self.subTest(separate_relay_bridge=isolated):
                calls = []

                def docker(*args):
                    calls.append(args)
                    if args[:3] == ("network", "create", "--internal"):
                        return "node-bridge-id"
                    if args[:3] == ("network", "create", "--driver"):
                        return "relay-bridge-id"
                    if args[0] in ("create", "run"):
                        return "node-id" if args[args.index("--name") + 1] == "test-id" else "relay-id"
                    return ""

                with (
                    patch.object(chain, "docker", side_effect=docker),
                    patch.object(chain, "rpc", return_value="0x" + chain.GENESIS),
                    patch.object(chain.secrets, "token_hex", return_value="id"),
                    patch.object(chain.time, "sleep"),
                ):
                    with chain.disposable_node("test-", separate_relay_bridge=isolated) as endpoint:
                        self.assertEqual(endpoint, handoff.K7["ENDPOINT"])

                create = [call for call in calls if call[0] in ("create", "run")]
                self.assertEqual(len(create), 2)
                self.assertEqual(create[0][create[0].index("--network") + 1], "test-id")
                self.assertIn("127.0.0.1:39944:9944", create[1])
                self.assertIn(("network", "connect", "test-id", "relay-id"), calls)
                if isolated:
                    self.assertEqual(create[1][0], "create")
                    self.assertEqual(create[1][create[1].index("--network") + 1], "test-id-relay-bridge")
                    self.assertIn(("network", "create", "--driver", "bridge", "test-id-relay-bridge"), calls)
                    relay_cleanup = ("rm", "-f", "-v", "relay-id")
                    network_cleanup = [("network", "rm", "node-bridge-id"), ("network", "rm", "relay-bridge-id")]
                else:
                    self.assertEqual(create[1][0], "run")
                    self.assertNotIn("--network", create[1])
                    self.assertIn("--rm", create[1])
                    relay_cleanup = ("stop", "--time", "2", "relay-id")
                    network_cleanup = [("network", "rm", "node-bridge-id")]
                expected = [relay_cleanup, ("stop", "--time", "10", "node-id"),
                            ("rm", "-v", "node-id"), *network_cleanup]
                self.assertEqual(calls[-len(expected):], expected)

    def test_relay_bridge_is_removed_after_relay_start_failure(self):
        chain = replay.CHAIN
        calls = []

        def docker(*args):
            calls.append(args)
            if args[:3] == ("network", "create", "--internal"):
                return "node-bridge-id"
            if args[:3] == ("network", "create", "--driver"):
                return "relay-bridge-id"
            if args[0] == "create":
                return "node-id" if args[args.index("--name") + 1] == "test-id" else "relay-id"
            if args == ("start", "relay-id"):
                raise RuntimeError("relay start failed")
            return ""

        with (
            patch.object(chain, "docker", side_effect=docker),
            patch.object(chain, "rpc") as rpc,
            patch.object(chain.secrets, "token_hex", return_value="id"),
        ):
            with self.assertRaisesRegex(RuntimeError, "relay start failed"):
                with chain.disposable_node("test-", separate_relay_bridge=True):
                    self.fail("failed relay should not produce an endpoint")
        rpc.assert_not_called()
        self.assertEqual(calls[-5:], [
            ("rm", "-f", "-v", "relay-id"), ("stop", "--time", "10", "node-id"),
            ("rm", "-v", "node-id"), ("network", "rm", "node-bridge-id"),
            ("network", "rm", "relay-bridge-id"),
        ])

    def test_phase_hides_child_diagnostics_and_command(self):
        failure = subprocess.CalledProcessError(1, ["child", "secret-command-argument"],
                                                stderr=b"private output")
        with self.assertRaises(SystemExit) as stopped:
            with replay.phase("SDK execution"):
                raise failure
        self.assertEqual(str(stopped.exception), "PrivateClaim K9 replay failed during SDK execution")
        self.assertTrue(stopped.exception.__suppress_context__)


if __name__ == "__main__":
    unittest.main()
