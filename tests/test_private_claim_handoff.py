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
    swift_state_file = "swift-claim-0123456789abcdef.state"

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
        manifest = handoff.encode({"compiler": {"sourceDigest": "a" * 64},
                                   "entries": [{"path": "keys/entrypoint.verifier",
                                                "sha256": sha256(verifier).hexdigest()}]})
        (self.fixture / "bundle/manifest.json").write_bytes(manifest)
        synthetic = b'{"source":"synthetic test placeholder"}'
        srs = b"fixture proof parameters"
        (self.fixture / "synthetic-claim.json").write_bytes(synthetic)
        (self.fixture / "srs").write_bytes(srs)
        self.record = {
            "material": dict(manifestSha256=sha256(manifest).hexdigest(), srsSha256=sha256(srs).hexdigest()),
            "specification": {"compilerDigest": "a" * 64, "policy": dict(networkId="undeployed", genesis=handoff.K7["GENESIS"],
                                              specVersion=3000000, transactionVersion=4,
                                              profile=handoff.K9["PROFILE"], maxDust=10**22)},
        }
        (self.fixture / "target.json").write_bytes(handoff.K9["target_bytes"](self.record["material"]))
        funding = {"bls_midnight_2p12": b"fixture dust params"}
        for name in handoff.FUNDING["DUST"]:
            funding[name] = ("fixture " + name).encode()
        for name, payload in funding.items():
            target = self.funding / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(payload)
        dust_srs = sha256(funding.pop("bls_midnight_2p12")).hexdigest()
        self.enterContext(patch.object(handoff, "reviewed_record", return_value=self.record))
        # runpy functions retain their own globals, independently of the returned namespace.
        self.enterContext(patch.dict(handoff.K9["fixture_pins"].__globals__, {"SYNTHETIC": sha256(synthetic).hexdigest()}))
        self.enterContext(patch.dict(handoff.FUNDING, {
            "SRS": {12: dust_srs},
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

    def test_receipt_step_resolves_only_the_deployment_directory(self):
        script = (ROOT / "scripts/evidence-steps.sh").read_text().split("  R9d-receipts)\n", 1)[1]
        command = script.split("    capture recovery", 1)[0]
        work = self.root / "receipts"
        work.mkdir()
        deployment = self.root / "R9d-deployment.fresh"
        deployment.mkdir()
        alias = self.root / "R9d-deployment.current"

        def path_for(target):
            alias.symlink_to(target, target_is_directory=True)
            try:
                return subprocess.run(["bash", "-ec", 'work=$1; require_input() { :; }\n' + command
                                       + 'printf "%s" "${args[1]}"', "bash", work],
                                      capture_output=True, text=True)
            finally:
                alias.unlink()

        for target in (work, self.root.parent):
            refused = path_for(target)
            self.assertEqual(refused.returncode, 1)
            self.assertEqual(refused.stderr, "expected a sibling deployment run\n")
            self.assertEqual(refused.stdout, "")
        (deployment / "run").symlink_to(self.fixture, target_is_directory=True)
        result = path_for(deployment)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, str(deployment / "run"))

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
                for name in ["bls_midnight_2p12", *handoff.FUNDING["DUST"]]:
                    self.assertEqual((out / localnet / "params" / name).read_bytes(), (self.funding / name).read_bytes())
                self.assertEqual({str(p.relative_to(out)) for p in out.rglob("*") if p.is_file()}, {
                    claim, target, "srs", "bundle/manifest.json", "bundle/keys/entrypoint.verifier",
                    *(str(Path(localnet) / name) for name in ("client.json", "localnet.json")),
                    *(str(Path(localnet) / "params" / name) for name in ["bls_midnight_2p12", *handoff.FUNDING["DUST"]]),
                })

    def rejected(self, reason):
        return self.assertRaisesRegex(ValueError, f"^K9 development handoff rejected: {reason}$")

    def test_stage_refuses_substitutions_and_unpinned_private_inputs(self):
        for host in ("swift", "android"):
            work = self.root / f"good-{host}"
            work.mkdir()
            handoff.stage(host, work, self.fixture, self.funding)
        changes = (self.fixture / "target.json", self.fixture / "synthetic-claim.json",
                   self.fixture / "srs", self.fixture / "bundle/manifest.json",
                   self.fixture / "bundle/keys/entrypoint.verifier", self.funding / "bls_midnight_2p12",
                   self.funding / "dust/11/spend.prover")
        for path in changes:
            with self.subTest(path=path.name):
                previous = path.read_bytes()
                path.write_bytes(previous + b"x")
                if path.name == "manifest.json":
                    refusal = self.rejected("manifest digest")
                elif path.is_relative_to(self.funding):
                    refusal = self.rejected("funding digest")
                else:
                    refusal = self.assertRaisesRegex(ValueError, "^PrivateClaim host check failed: fixture files$")
                with refusal:
                    self.stage("swift")
                path.write_bytes(previous)
                self.assertFalse((self.root / "swift/funded-fixture").exists())
        extra = self.fixture / "bundle/private.json"
        extra.write_text("extra")
        with self.assertRaisesRegex(ValueError, "^PrivateClaim host check failed: fixture files$"):
            self.stage("android")
        extra.unlink()
        extra.symlink_to(self.fixture / "synthetic-claim.json")
        with self.assertRaisesRegex(ValueError, "^PrivateClaim host check failed: fixture link$"):
            self.stage("android")
        self.assertFalse((self.root / "android/funded-fixture").exists())

    def android_stream(self, pair=None, *, state=None, drop_call_submit=False):
        marker = handoff.ANDROID_RECOVERY_MARKER if drop_call_submit else handoff.ANDROID_MARKER
        return b"\n".join([
            b"INSTRUMENTATION_RESULT: stream=Noctium Android witness passed",
            marker.encode(), handoff.encode(self.pair if pair is None else pair),
            handoff.ANDROID_STATE.encode() + (self.state if state is None else state).hex().encode(),
            b"INSTRUMENTATION_CODE: -1",
        ])

    def swift_stream(self, pair=None, *, drop_call_submit=False):
        selector = handoff.SWIFT_RECOVERY_SELECTOR if drop_call_submit else handoff.SWIFT_SELECTOR
        case = "Test Case '-[" + selector.replace("/", " ") + "]'"
        marker = handoff.SWIFT_RECOVERY_MARKER if drop_call_submit else handoff.SWIFT_MARKER
        record = dict(self.pair if pair is None else pair, stateFile=self.swift_state_file)
        return b"\n".join([
            (case + " started.").encode(),
            marker.encode() + handoff.encode(record),
            (case + " passed (1.0 seconds).").encode(),
        ])

    def mobile_streams(self):
        (self.root / self.swift_state_file).write_bytes(self.state)
        return (
            ("swift", self.swift_stream, handoff.SWIFT_MARKER, handoff.SWIFT_RECOVERY_MARKER,
             {"swift_fixture": self.root}),
            ("android", self.android_stream, handoff.ANDROID_MARKER, handoff.ANDROID_RECOVERY_MARKER, {}),
        )

    def test_mobile_recovery_rejects_crossed_modes_and_markers(self):
        recovery = {"boundary": "lostSubmitAcknowledgement", "callSubmitDispatches": 1,
                    "recoveredSameTransaction": True, "seedless": True}
        pair = dict(self.pair, recovery=recovery)
        for host, stream, marker, recovery_marker, kwargs in self.mobile_streams():
            ordinary = stream()
            recovered = stream(pair, drop_call_submit=True)
            ordinary_marker = next(line for line in ordinary.splitlines() if line.startswith(marker.encode()))
            lost_marker = next(line for line in recovered.splitlines() if line.startswith(recovery_marker.encode()))
            with self.subTest(host=host):
                self.assertEqual(handoff.receipts(host, ordinary, 0, self.start, **kwargs), self.pair)
                self.assertEqual(handoff.receipts(host, recovered, 0, self.start, drop_call_submit=True,
                                                  **kwargs), (self.pair, recovery))
            mode_error = "Swift case start" if host == "swift" else "Android marker"
            marker_error = "Swift marker" if host == "swift" else "Android marker"
            extra_error = "Swift marker count" if host == "swift" else "Android line count"
            for label, bad, mode, reason in (
                ("recovery output in ordinary mode", recovered, False, mode_error),
                ("ordinary output in recovery mode", ordinary, True, mode_error),
                ("wrong marker", recovered.replace(recovery_marker.encode(), marker.encode()), True, marker_error),
                ("mixed markers", recovered + b"\n" + ordinary_marker, True, extra_error),
                ("duplicate recovery marker", recovered + b"\n" + lost_marker, True, extra_error),
            ):
                with self.subTest(host=host, mutation=label), self.rejected(reason):
                    handoff.receipts(host, bad, 0, self.start, drop_call_submit=mode, **kwargs)
        crossed_selector = self.swift_stream(pair, drop_call_submit=True).replace(
            handoff.SWIFT_RECOVERY_SELECTOR.replace("/", " ").encode(),
            handoff.SWIFT_SELECTOR.replace("/", " ").encode(),
        )
        with self.rejected("Swift case start"):
            handoff.receipts("swift", crossed_selector, 0, self.start, swift_fixture=self.root,
                             drop_call_submit=True)

    def test_mobile_recovery_requires_exact_nested_payload(self):
        recovery = {"boundary": "lostSubmitAcknowledgement", "callSubmitDispatches": 1,
                    "recoveredSameTransaction": True, "seedless": True}
        valid = dict(self.pair, recovery=recovery)
        mutations = (
            ("missing recovery", self.pair),
            ("not an object", dict(self.pair, recovery=[recovery])),
            ("missing seedless", dict(self.pair, recovery={key: value for key, value in recovery.items()
                                                          if key != "seedless"})),
            ("wrong boundary", dict(self.pair, recovery=dict(recovery, boundary="afterFinality"))),
            ("second dispatch", dict(self.pair, recovery=dict(recovery, callSubmitDispatches=2))),
            ("Boolean count", dict(self.pair, recovery=dict(recovery, callSubmitDispatches=True))),
            ("floating count", dict(self.pair, recovery=dict(recovery, callSubmitDispatches=1.0))),
            ("crossed transaction", dict(self.pair, recovery=dict(recovery, recoveredSameTransaction=False))),
            ("integer seedless flag", dict(self.pair, recovery=dict(recovery, seedless=1))),
            ("extra nested field", dict(self.pair, recovery=dict(recovery, privateContext={}))),
        )
        for host, stream, _, _, kwargs in self.mobile_streams():
            handoff.receipts(host, stream(valid, drop_call_submit=True), 0, self.start,
                             drop_call_submit=True, **kwargs)
            handoff.receipts(host, stream(), 0, self.start, **kwargs)
            for label, record in mutations:
                with self.subTest(host=host, mutation=label), self.rejected("recovery payload"):
                    handoff.receipts(host, stream(record, drop_call_submit=True), 0, self.start,
                                     drop_call_submit=True, **kwargs)
            duplicate = stream(valid, drop_call_submit=True).replace(
                b'"seedless":true', b'"seedless":true,"seedless":true',
            )
            with self.subTest(host=host, mutation="duplicate recovery key"), self.assertRaisesRegex(
                    ValueError, "^invalid ScalarWitness finality evidence: duplicate field$"):
                handoff.receipts(host, duplicate, 0, self.start, drop_call_submit=True, **kwargs)
            with self.subTest(host=host, mutation="recovery payload in ordinary mode"), self.rejected("receipt pair fields"):
                handoff.receipts(host, stream(valid), 0, self.start, **kwargs)

    def test_android_uses_funded_selector_and_validates_inline_state(self):
        good = self.android_stream()
        self.assertEqual(handoff.receipts("android", good, 0, self.start), self.pair)
        for bad, reason in (
            (good.replace(b"K9 private claim passed", b"K9 proof-only passed"), "Android marker"),
            (good.replace(b"CODE: -1", b"CODE: 0"), "Android instrumentation code"),
            (good + b"\nsecret=x", "Android line count"),
        ):
            with self.rejected(reason):
                handoff.receipts("android", bad, 0, self.start)
        duplicate = good.replace(b'"event":"Call"', b'"event":"Call","event":"Call"')
        with self.assertRaisesRegex(ValueError, "^invalid ScalarWitness finality evidence: duplicate field$"):
            handoff.receipts("android", duplicate, 0, self.start)
        with self.rejected("Android state digest"):
            handoff.receipts("android", self.android_stream(state=b"x" * len(self.state)), 0, self.start)
        with self.rejected("test exit code"):
            handoff.receipts("android", good, 1, self.start)

    def test_swift_uses_funded_selector_and_validates_public_state_file(self):
        name = self.swift_state_file
        path = self.root / name
        path.write_bytes(self.state)
        good = self.swift_stream()
        self.assertEqual(handoff.receipts("swift", good, 0, self.start, swift_fixture=self.root), self.pair)
        start, marker, passed = good.splitlines()
        buffered = b"\n".join([start, passed, marker])
        self.assertEqual(handoff.receipts("swift", buffered, 0, self.start, swift_fixture=self.root), self.pair)
        with self.rejected("Swift marker count"):
            handoff.receipts("swift", buffered + b"\n" + marker, 0, self.start, swift_fixture=self.root)
        for bad, reason in zip((b"\n".join([passed, start, marker]),
                    good.replace(b"testOriginalPrivateClaimLocalnet", b"testK9PrivateClaimProofOnly"),
                    good.replace(b" passed ", b" skipped "), good + b"\n" + good),
                               ("Swift case start", "Swift case start", "Swift case result", "Swift case count"), strict=True):
            with self.rejected(reason):
                handoff.receipts("swift", bad, 0, self.start, swift_fixture=self.root)
        with self.rejected("Swift state filename"):
            handoff.receipts("swift", good.replace(name.encode(), b"../" + name.encode()), 0, self.start,
                             swift_fixture=self.root)
        path.unlink()
        actual = self.root / "state"
        actual.write_bytes(self.state)
        path.symlink_to(actual)
        with self.rejected("regular file path"):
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
            patch.dict(replay.SWIFT, {"build": lambda work, *, lost_submit: build_files}),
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
        alias.write_bytes(runtime.read_bytes())
        binary = work / "Tests.xctest/Contents/MacOS/Tests"
        binary.parent.mkdir(parents=True)
        binary.write_bytes(b"fixture tests")
        products = {"swiftRuntime": alias, "swiftTests": binary}
        with patch.dict(replay.SWIFT, {"build": lambda work, *, lost_submit: products}):
            replay.swift_runner(work, self.fixture)
            alias.unlink()
            alias.symlink_to(runtime)
            with self.rejected("Swift build path"):
                replay.swift_runner(work, self.fixture)

    def test_receipt_rejects_crossed_or_malformed_data(self):
        mutations = {
            "contractAddress": "8" * 64, "transactionId": self.pair["deployment"]["transactionId"],
            "intentId": self.pair["deployment"]["intentId"], "event": "Deploy", "extrinsicIndex": True,
            "contractStateBytes": True, "contractStateSha256": "a" * 64, "height": "05",
            "finalizedHeight": "4", "blockHash": self.pair["deployment"]["finalizedHash"],
            "privateWitness": "unexpected",
        }
        handoff.receipts("android", self.android_stream(), 0, self.start)
        reasons = {
            "contractAddress": "contract address", "transactionId": "reused transactionId",
            "intentId": "reused intentId", "event": "receipt event", "extrinsicIndex": "extrinsic index",
            "contractStateBytes": "state size", "contractStateSha256": "state digest",
            "finalizedHeight": "finalized block order", "blockHash": "reused block", "privateWitness": "receipt fields",
        }
        for field, value in mutations.items():
            with self.subTest(field=field):
                pair = deepcopy(self.pair)
                pair["call"][field] = value
                refusal = (self.assertRaisesRegex(ValueError, "^invalid ScalarWitness finality evidence: height$")
                           if field == "height" else self.rejected(reasons[field]))
                with refusal:
                    handoff.receipts("android", self.android_stream(pair), 0, self.start)
        with self.assertRaisesRegex(ValueError, "^invalid ScalarWitness finality evidence: deployment before or at start$"):
            handoff.receipts("android", self.android_stream(), 0, {"height": "2", "blockHash": "9" * 64})

    def audit_arguments(self):
        auditor = self.root / "offline-auditor"
        auditor.write_bytes(b"fixture comparator executable")
        return (handoff.K7["ENDPOINT"], self.pair, self.start, auditor, handoff.file_pin(auditor),
                self.fixture / "srs")

    def audit_envelope(self):
        return {"receipts": self.pair, "publicStatementSuffix": {
            "arity": 75, "sha256": "0af16c3eae73e872694156ac19ba675f6b2597eb2ff884f30f7ef609719d0958",
        }}

    def test_audit_selects_the_requested_output_envelope(self):
        arguments = self.audit_arguments()
        endpoint, _, _, auditor, _, srs = arguments
        envelope = self.audit_envelope()
        for suffix in (False, True):
            output = handoff.encode(envelope if suffix else self.pair)
            with (
                self.subTest(verified_public_suffix=suffix),
                patch.dict(handoff.K7, {"rpc": lambda *args: "0x" + self.start["blockHash"]}),
                patch.object(replay.subprocess, "run", return_value=SimpleNamespace(stdout=output)) as run,
            ):
                replay.audit(*arguments, verified_public_suffix=suffix)
                self.assertEqual(run.call_args.args[0],
                                 [auditor, *(["--verified-public-suffix"] if suffix else []), endpoint, srs])
                self.assertEqual(run.call_args.kwargs["input"], handoff.encode(self.pair))
                self.assertIs(run.call_args.kwargs["check"], True)

    def test_audit_checks_binary_srs_and_finalized_start_before_running(self):
        endpoint, pair, start, auditor, pin, srs = self.audit_arguments()
        other_srs = self.root / "crossed-srs"
        other_srs.write_bytes(b"different proof parameters")
        for suffix in (False, True):
            self.accept_audit((endpoint, pair, start, auditor, pin, srs), suffix)
            for label, args, hash_value in (
                ("auditor", (endpoint, pair, start, auditor, sha256(b"wrong binary").hexdigest(), srs),
                 start["blockHash"]),
                ("SRS", (endpoint, pair, start, auditor, pin, other_srs), start["blockHash"]),
                ("finalized start", (endpoint, pair, start, auditor, pin, srs), "9" * 64),
            ):
                with (
                    self.subTest(verified_public_suffix=suffix, pin=label),
                    patch.dict(handoff.K7, {"rpc": lambda *args: "0x" + hash_value}),
                    patch.object(replay.subprocess, "run") as run,
                ):
                    reason = {"auditor": "auditor digest", "SRS": "parameter digest",
                              "finalized start": "start block hash"}[label]
                    with self.rejected(reason):
                        replay.audit(*args, verified_public_suffix=suffix)
                    run.assert_not_called()

    def test_audit_rejects_malformed_envelopes_and_comparator_pins(self):
        arguments = self.audit_arguments()
        envelope = self.audit_envelope()
        comparator = envelope["publicStatementSuffix"]
        good = handoff.encode(envelope)
        cases = (
            ("bare receipts in suffix mode", True, handoff.encode(self.pair)),
            ("suffix envelope in ordinary mode", False, good),
            ("missing receipts", True, handoff.encode({"publicStatementSuffix": comparator})),
            ("extra envelope field", True, handoff.encode(dict(envelope, unexpected=True))),
            ("non-object envelope", True, handoff.encode([envelope])),
            ("malformed JSON", True, b"{"),
            ("wrong comparator digest", True,
             handoff.encode(dict(envelope, publicStatementSuffix=dict(comparator, sha256="0" * 64)))),
            ("wrong field count", True,
             handoff.encode(dict(envelope, publicStatementSuffix=dict(comparator, arity=74)))),
            ("float field count", True,
             handoff.encode(dict(envelope, publicStatementSuffix=dict(comparator, arity=75.0)))),
            ("duplicate comparator key", True, good.replace(b'"arity":75', b'"arity":75,"arity":75')),
            ("duplicate envelope key", True,
             good.replace(b'"receipts":', b'"receipts":{},"receipts":', 1)),
        )
        self.assert_rejected_audit_outputs(arguments, cases)

    def test_audit_rejects_bad_receipt_count_fields_and_identity_in_either_mode(self):
        arguments = self.audit_arguments()
        envelope = self.audit_envelope()
        pairs = (
            ("missing receipt", {"call": self.pair["call"]}),
            ("third receipt", dict(self.pair, other=self.pair["call"])),
            ("non-object receipt", dict(self.pair, call=[])),
            ("malformed receipt field", dict(self.pair, call=dict(self.pair["call"], extrinsicIndex=True))),
            ("changed valid receipt", dict(self.pair, call=dict(self.pair["call"], extrinsicIndex=5))),
        )
        cases = []
        for suffix in (False, True):
            for name, pair in pairs:
                output = dict(envelope, receipts=pair) if suffix else pair
                cases.append((name, suffix, handoff.encode(output)))
            output = handoff.encode(envelope if suffix else self.pair)
            cases.append(("duplicate receipt field", suffix,
                          output.replace(b'"event":"Call"', b'"event":"Call","event":"Call"')))
        self.assert_rejected_audit_outputs(arguments, cases)

    def accept_audit(self, arguments, suffix):
        output = handoff.encode(self.audit_envelope() if suffix else self.pair)
        with (
            patch.dict(handoff.K7, {"rpc": lambda *args: "0x" + self.start["blockHash"]}),
            patch.object(replay.subprocess, "run", return_value=SimpleNamespace(stdout=output)),
        ):
            replay.audit(*arguments, verified_public_suffix=suffix)

    def assert_rejected_audit_outputs(self, arguments, cases):
        for suffix in (False, True):
            self.accept_audit(arguments, suffix)
        reasons = {
            "bare receipts in suffix mode": "audit envelope fields",
            "suffix envelope in ordinary mode": "receipt pair fields",
            "missing receipts": "audit envelope fields", "extra envelope field": "audit envelope fields",
            "non-object envelope": "audit envelope fields", "wrong comparator digest": "public statement suffix",
            "wrong field count": "public statement suffix", "float field count": "public statement suffix",
            "missing receipt": "receipt pair fields", "third receipt": "receipt pair fields",
            "non-object receipt": "receipt fields", "malformed receipt field": "extrinsic index",
            "changed valid receipt": "audited receipts",
        }
        with patch.dict(handoff.K7, {"rpc": lambda *args: "0x" + self.start["blockHash"]}):
            for label, suffix, output in cases:
                with (
                    self.subTest(output=label, verified_public_suffix=suffix),
                    patch.object(replay.subprocess, "run", return_value=SimpleNamespace(stdout=output)) as run,
                ):
                    if label.startswith("duplicate "):
                        refusal = self.assertRaisesRegex(ValueError, "^invalid ScalarWitness finality evidence: duplicate field$")
                    elif label == "malformed JSON":
                        refusal = self.assertRaisesRegex(ValueError, "^invalid PrivateClaim auditor JSON$")
                    else:
                        refusal = self.rejected(reasons[label])
                    with refusal:
                        replay.audit(*arguments, verified_public_suffix=suffix)
                    run.assert_called_once()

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

        def audit(endpoint, receipts, start, binary, pin, params, *, verified_public_suffix=False):
            self.assertFalse(verified_public_suffix)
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
        self.assertEqual(report["compilerDigest"], "a" * 64)

    def test_a_bundle_of_another_compiler_stops_before_the_sdks(self):
        self.record["specification"]["compilerDigest"] = "6" * 64
        args = SimpleNamespace(raw=self.root, host=["swift"], execute=True)
        with (
            patch.object(handoff, "retained_fixture", return_value=self.fixture),
            patch.object(handoff, "stage", side_effect=AssertionError("staged an SDK")),
            self.assertRaisesRegex(
                SystemExit, "^PrivateClaim K9 replay failed during retained input verification$"),
        ):
            replay.replay(args, self.root)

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

    def test_genesis_adapter_only_accepts_the_pinned_loopback(self):
        calls = []

        def rpc(method, params):
            calls.append((method, params))
            return "0x" + replay.CHAIN.GENESIS

        with patch.dict(handoff.K7, rpc=rpc):
            replay.CHAIN.wait_for_genesis(handoff.K7["ENDPOINT"])
            with self.assertRaisesRegex(handoff.HandoffError, "^K9 development handoff rejected: endpoint$"):
                replay.CHAIN.rpc("chain_getBlockHash", [0], endpoint="http://127.0.0.1:39945")
        self.assertEqual(calls, [("chain_getBlockHash", [0])])

    def test_genesis_startup_waits_for_null_and_transport_errors(self):
        chain = replay.CHAIN
        with (
            patch.object(chain, "rpc", side_effect=[OSError(), None, "0x" + chain.GENESIS]) as rpc,
            patch.object(chain.time, "sleep") as sleep,
        ):
            chain.wait_for_genesis()
            self.assertEqual(rpc.call_count, 3)
            self.assertEqual([call.args for call in sleep.call_args_list], [(1,), (1,)])

    def test_genesis_startup_stops_on_wrong_chain_or_timeout(self):
        chain = replay.CHAIN
        for value, count, message in [
            (None, 60, "no genesis after 60 attempts"),
            ("0x" + "ab" * 32, 1, f"received 0x{'ab' * 32}, expected 0x{chain.GENESIS}"),
            ("private sentinel", 1, f"received no block hash, expected 0x{chain.GENESIS}"),
        ]:
            with (
                self.subTest(value=value),
                patch.object(chain, "rpc", return_value=value) as rpc,
                patch.object(chain.time, "sleep") as sleep,
                self.assertRaisesRegex(RuntimeError, message) as caught,
            ):
                chain.wait_for_genesis()
            self.assertNotIn("private sentinel", str(caught.exception))
            self.assertEqual(rpc.call_count, count)
            self.assertEqual(sleep.call_count, count - 1)

    def test_genesis_startup_timeout_cleans_up_both_bridges(self):
        chain = replay.CHAIN
        with (
            patch.object(chain, "docker", side_effect=[
                "image", "internal", "external", "node", "", "relay", "", "",
                "", "", "", "", "",
            ]) as docker,
            patch.object(chain, "rpc", return_value=None),
            patch.object(chain.time, "sleep"),
            self.assertRaisesRegex(RuntimeError, "no genesis after 60 attempts"),
        ):
            with chain.disposable_node("test-", separate_relay_bridge=True):
                self.fail("ledger became available without genesis")
        self.assertEqual([call.args for call in docker.call_args_list[-5:]], [
            ("rm", "-f", "-v", "relay"), ("stop", "--time", "10", "node"),
            ("rm", "-v", "node"), ("network", "rm", "internal"),
            ("network", "rm", "external"),
        ])

    def test_genesis_startup_failure_shows_the_node_before_cleanup(self):
        chain = replay.CHAIN
        for genesis, shown, message in (
            (None, None, "no genesis after 60 attempts"),
            (None, OSError("log unavailable"), "no genesis after 60 attempts"),
            ("0x" + chain.GENESIS, None, "caller failed"),
        ):
            events = []

            def show(node):
                events.append(("show", node))
                if shown:
                    raise shown

            with (
                self.subTest(genesis=genesis, shown=shown),
                patch.object(chain, "docker", side_effect=lambda *args: args[0]),
                patch.object(chain, "cleanup", side_effect=lambda *_: events.append("cleanup")),
                patch.object(chain, "rpc", return_value=genesis),
                patch.object(chain.time, "sleep"),
                self.assertRaisesRegex(RuntimeError, message) as caught,
            ):
                with chain.disposable_node("test-", on_failure=show):
                    raise RuntimeError("caller failed")
            self.assertEqual(events, [("show", "create"), "cleanup"])
            self.assertEqual(getattr(caught.exception, "__notes__", []), [str(shown)] if shown else [])

    def test_genesis_startup_success_shows_no_node(self):
        chain = replay.CHAIN
        with (
            patch.object(chain, "docker", side_effect=lambda *args: args[0]),
            patch.object(chain, "cleanup"),
            patch.object(chain, "rpc", return_value="0x" + chain.GENESIS),
            patch.object(chain.time, "sleep"),
        ):
            with chain.disposable_node("test-", on_failure=lambda _: self.fail("shown")):
                pass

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
