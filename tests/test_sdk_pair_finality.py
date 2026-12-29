"""Exercise pair deployment validation without a node or Cargo."""
from contextlib import contextmanager, redirect_stdout
from hashlib import sha256
import io
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = runpy.run_path(str(ROOT / "tests/compiler_fixture.py"))
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-pair-finality.py"))
GLOBALS = CHECK["run"].__globals__
COMPILER = FIXTURE["digest"](CHECK["IDENTITY"], ROOT)
OPS = (
    "TypedWitness.PairWitness.claim",
    "TypedWitness.PairCallArguments.claim",
    "TypedWitness.PairCaller.forward",
)
GENESIS = CHECK["AUDIT"]["GENESIS"]
START = {"height": "0", "blockHash": GENESIS}
URL = "http://127.0.0.1:39944"


def digest(number):
    return f"{number:064x}"


def sample(pins=None):
    if pins is None:
        pins = CHECK["PINS"]
    source = {"source": "WitnessSource", "sourceSha256": digest(1), "manifestSha256": digest(2),
              "files": {op + ext: digest(10 + 2 * index + kind)
                        for index, op in enumerate(OPS)
                        for kind, ext in enumerate((".zkir", ".impact.json"))}}
    rows = []
    for index, op in enumerate(OPS):
        contract, name = op.rsplit(".", 1)
        manifest, verifier = pins[op]
        rows.append({
            "operation": op, "contractName": contract, "entrypoint": name,
            "manifestSha256": manifest, "compilerManifestSha256": source["manifestSha256"],
            "sourceSha256": source["sourceSha256"], "circuitSha256": source["files"][op + ".zkir"],
            "planSha256": source["files"][op + ".impact.json"], "verifierKeySha256": verifier,
            "installedVerifierSha256": verifier,
            "state": {"route": digest(101)} if index == 2 else {"total": "0"},
            "receipt": {
                "event": "Deploy", "height": str(3 * index + 1), "finalizedHeight": str(3 * index + 2),
                "contractAddress": digest(100 + index), "transactionId": digest(110 + index),
                "blockHash": digest(120 + 2 * index), "finalizedHash": digest(121 + 2 * index),
                "extrinsicIndex": 0, "extrinsicHash": digest(130 + index),
                "contractStateSha256": digest(140 + index), "contractStateBytes": 1482,
                "intentId": digest(150 + index),
            },
        })
    report = {**CHECK["HEADER"], "start": dict(START), "compilerDigest": COMPILER, "deployments": rows,
              "registrySha256": CHECK["SDK"]["registry_pin"]}
    return report, source


def synthetic_config(root, compilers=None):
    config = {}
    pins = {}
    for index, op in enumerate(OPS):
        bundle = root / f"bundle-{index}"
        (bundle / "keys").mkdir(parents=True)
        manifest = json.dumps({
            "entries": [{"role": "source", "name": "contracts/WitnessSource.lean"}],
            "operation": op, "compiler": {"sourceDigest": (compilers or {}).get(op, COMPILER)}}).encode()
        verifier = f"test verifier {index}".encode()
        (bundle / "manifest.json").write_bytes(manifest)
        (bundle / "keys/entrypoint.verifier").write_bytes(verifier)
        pins[op] = sha256(manifest).hexdigest(), sha256(verifier).hexdigest()
        config[op] = {"bundle": str(bundle), "manifestSha256": pins[op][0]}
    path = root / "pair-config.json"
    path.write_text(json.dumps(config))
    return path, config, pins


class PairFinalityReport(unittest.TestCase):
    def reject(self, edit, text):
        report, source = sample()
        CHECK["validate"](report, source)
        edit(report)
        with self.assertRaisesRegex(ValueError, text):
            CHECK["validate"](report, source)

    def test_ordered_deployments(self):
        self.assertEqual(tuple(CHECK["PINS"]), OPS)
        report, source = sample()
        self.assertIs(report["releaseCredit"], False)
        self.assertEqual(CHECK["validate"](report, source), [row["receipt"] for row in report["deployments"]])

    def test_network_and_release_controls(self):
        for key, value in (
            ("schemaVersion", True), ("profile", "midnight-ledger-8-zkir-3.2.0"),
            ("genesis", digest(5)), ("networkId", "mainnet"), ("releaseCredit", True),
            ("releaseCredit", 0), ("runtimeCodeFingerprint", digest(6)),
            ("runtimeMetadataFingerprint", digest(7)), ("registrySha256", digest(8)),
            ("journal", {}),
        ):
            with self.subTest(key=key, value=value):
                self.reject(
                    lambda report: report.update({key: value}),
                    "wrong pair deployment network or profile",
                )

    def test_a_record_without_a_compiler_is_refused(self):
        for edit in (lambda report: report.pop("compilerDigest"),
                     lambda report: report.update(compilerDigest="A" * 64)):
            self.reject(edit, "the record names no compiler digest")

    def test_operation_and_state_controls(self):
        self.reject(
            lambda report: report["deployments"].pop(),
            "pair deployment count$",
        )
        self.reject(
            lambda report: report["deployments"].append(report["deployments"][0]),
            "pair deployment count$",
        )
        self.reject(
            lambda report: report["deployments"].reverse(),
            r"wrong deployed operation, state or key for TypedWitness\.PairWitness\.claim",
        )
        for key in ("operation", "contractName", "manifestSha256", "circuitSha256",
                    "planSha256", "verifierKeySha256", "installedVerifierSha256"):
            with self.subTest(key=key):
                self.reject(
                    lambda report: report["deployments"][0].update(
                        {key: report["deployments"][1][key]}
                    ),
                    r"wrong deployed operation, state or key for TypedWitness\.PairWitness\.claim",
                )
        for key, value in (
            ("entrypoint", "forward"), ("sourceSha256", digest(7)),
            ("compilerManifestSha256", digest(8)), ("state", {"total": 0}), ("extra", {}),
        ):
            with self.subTest(key=key):
                self.reject(
                    lambda report: report["deployments"][0].update({key: value}),
                    r"wrong deployed operation, state or key for TypedWitness\.PairWitness\.claim",
                )
        self.reject(
            lambda report: report["deployments"][2].update(state={"route": digest(100)}),
            r"wrong deployed operation, state or key for TypedWitness\.PairCaller\.forward",
        )

    def test_receipt_order_and_identity_controls(self):
        shared = "invalid ScalarWitness finality evidence"
        for key, value, text in (
            ("event", "Call", shared + ": receipt event$"),
            ("contractStateBytes", 0, "unexpected deployment receipt"),
            ("contractStateBytes", True, "unexpected deployment receipt"),
            ("contractStateSha256", "unknown", shared + ": receipt digest encoding$"),
            ("intentId", "0x" + digest(5), "unexpected deployment receipt"),
            ("height", "04", shared + ": height$"), ("height", "2", "deployment order"),
            ("finalizedHeight", "3", shared + ": finalized block order$"), ("extrinsicIndex", True, shared + ": extrinsic index$"),
            ("body", [], "unexpected deployment receipt"),
        ):
            with self.subTest(key=key, value=value):
                self.reject(
                    lambda report: report["deployments"][1]["receipt"].update({key: value}), text
                )
        for key, text in (
            ("contractAddress",
             r"wrong deployed operation, state or key for TypedWitness\.PairCaller\.forward"),
            ("intentId", "reused deployment address or intent"), ("transactionId", shared + ": reused transaction$"),
            ("extrinsicHash", shared + ": reused extrinsic$"), ("blockHash", shared + ": reused block$"), ("finalizedHash", shared + ": reused block$"),
        ):
            with self.subTest(reused=key):
                self.reject(lambda report: report["deployments"][1]["receipt"].update(
                    {key: report["deployments"][0]["receipt"][key]}), text)
        self.reject(
            lambda report: report["start"].update(blockHash=digest(9)),
            "invalid ScalarWitness finality evidence: start genesis$",
        )
        self.reject(
            lambda report: report["start"].update(height="1", blockHash=digest(120)),
            "deployment order",
        )
        self.reject(
            lambda report: report["deployments"][1]["receipt"].update(blockHash=GENESIS),
            "deployment order",
        )


class PairFinalityReplay(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.enterContext(FIXTURE["inventory"](CHECK["IDENTITY"]))
        self.config, self.settings, self.pins = synthetic_config(self.root)
        self.enterContext(patch.dict(GLOBALS, PINS=self.pins))

    def test_checks_actual_bundle_bytes(self):
        self.assertEqual(CHECK["check_config"](self.config), self.settings)
        for op in OPS:
            bundle = Path(self.settings[op]["bundle"])
            for artifact in ("manifest.json", "keys/entrypoint.verifier"):
                with self.subTest(op=op, artifact=artifact):
                    path = bundle / artifact
                    raw = path.read_bytes()
                    path.write_bytes(raw + b" ")
                    with self.assertRaisesRegex(ValueError, "changed .*" + artifact):
                        CHECK["check_config"](self.config)
                    path.write_bytes(raw)
        crossed = {**self.settings, OPS[0]: {**self.settings[OPS[0]], "bundle": self.settings[OPS[1]]["bundle"]}}
        self.config.write_text(json.dumps(crossed))
        with self.assertRaisesRegex(ValueError, "changed .* manifest.json"):
            CHECK["check_config"](self.config)
        crossed[OPS[0]]["manifestSha256"] = self.pins[OPS[1]][0]
        self.config.write_text(json.dumps(crossed))
        with self.assertRaisesRegex(ValueError, "wrong pair manifest"):
            CHECK["check_config"](self.config)

    def replay(self, *, fault=None, preflight=False, composed=False):
        work = self.root / "work"
        work.mkdir(exist_ok=True)
        report, source = sample(self.pins)
        registry = self.root / "registry.json"
        raw = json.dumps({"sources": [source]}).encode()
        registry.write_bytes(raw)
        registry_pin = sha256(raw).hexdigest()
        report["registrySha256"] = registry_pin
        rust = {key: value for key, value in report.items() if key not in {"start", "compilerDigest", "registrySha256"}}
        events = []
        witness = "localnet::tests::sdk_pair_deployment::sdk_pair_funded_witness_preflight"
        if composed:
            k7 = self.root / "build/verified-params/bls_midnight_2p9"
            k7.parent.mkdir(parents=True)
            k7.write_bytes(b"fixture")
            (work / "params").mkdir()

        @contextmanager
        def node(prefix, *, separate_relay_bridge):
            self.assertEqual(prefix, "noctium-sdk-pair-")
            self.assertIs(separate_relay_bridge, True)
            events.append("enter")
            try:
                yield URL
            finally:
                events.append("exit")

        external = subprocess.run

        def run(command, **options):
            return external(command, **options) if command[0] == "git" else cargo(command, **options)

        def cargo(command, *, cwd, env, check, stdout, text, timeout):
            case = CHECK["PREFLIGHT"] if not events else CHECK["CASE"]
            if composed and events == ["preflight"]:
                case = witness
            self.assertEqual(command, [*CHECK["CARGO"], case, "--", "--exact", "--ignored",
                                       "--nocapture", "--color", "never"])
            self.assertEqual(cwd, ROOT)
            self.assertEqual((check, stdout, text, timeout), (True, subprocess.PIPE, True, 1200))
            staged = Path(env["NOCTIUM_SDK_PAIR_DEPLOY_CONFIG"])
            self.assertEqual(json.loads(staged.read_bytes()), self.settings)
            self.assertEqual(env["CARGO_TARGET_DIR"], str(ROOT / "runtime/target"))
            if case in (CHECK["PREFLIGHT"], witness):
                events.append("witness" if case == witness else "preflight")
                self.assertNotIn("NOCTIUM_SDK_PAIR_DEPLOY_NODE", env)
            else:
                events.append("deploy")
                self.assertEqual(env["NOCTIUM_SDK_PAIR_DEPLOY_NODE"], URL)
                self.assertEqual(env["NOCTIUM_SDK_PAIR_DEPLOY_CACHE"], str(work / "params"))
                if fault == "report":
                    rust["deployments"][2]["state"] = {"route": digest(100)}
                evidence = Path(env["NOCTIUM_SDK_PAIR_DEPLOY_EVIDENCE"])
                self.assertEqual(evidence, work / "deployments.json")
                evidence.write_text(json.dumps(rust))
            output = f"test {case} ... ok\n"
            if fault == "preflight" and case == CHECK["PREFLIGHT"]:
                output = "running 0 tests\n"
            if fault == "selection" and case == CHECK["CASE"]:
                output *= 2
            return subprocess.CompletedProcess(command, 0, stdout=output)

        def audit(rows, start):
            self.assertEqual(rows, [entry["receipt"] for entry in rust["deployments"]])
            self.assertEqual(start, START)
            events.append("audit")
            if fault == "chain":
                raise ValueError("ledger state mismatch")
            if fault == "manifest":
                manifest = Path(self.settings[OPS[0]]["bundle"]) / "manifest.json"
                manifest.write_bytes(manifest.read_bytes() + b" ")
            if fault == "registry":
                registry.write_bytes(raw + b" ")
            if fault == "staged":
                alternate = self.root / "alternate"
                manifest = Path(self.settings[OPS[0]]["bundle"])
                (alternate / "keys").mkdir(parents=True)
                for name in ("manifest.json", "keys/entrypoint.verifier"):
                    (alternate / name).write_bytes((manifest / name).read_bytes())
                amended = {**self.settings, OPS[0]: {**self.settings[OPS[0]], "bundle": str(alternate)}}
                (work / "config.json").write_text(json.dumps(amended))

        capture = Mock(return_value=dict(START))
        params = Mock()
        output = io.StringIO()
        with (
            patch.dict(CHECK["SDK"], registry_pin=registry_pin),
            patch.dict(CHECK["AUDIT"], capture_start=capture, SRS=sha256(b"fixture").hexdigest()),
            patch.dict(CHECK["COUNTER"], check_chain=audit),
            patch.dict(CHECK["COUNTER"]["CHAIN"], disposable_node=node),
            patch.dict(CHECK["COUNTER"]["FUNDS"], prepare_parameters=params),
            patch("subprocess.run", side_effect=run),
            redirect_stdout(output),
        ):
            args = (work, self.config, registry, {"NOCTIUM_CHECKOUT": str(self.root)}, preflight)
            if fault is None:
                result = CHECK["run"](*args, composed=composed)
                self.assertEqual(result, None if preflight else report)
            else:
                reasons = {
                    "preflight": "wrong Rust test selection",
                    "selection": "wrong Rust test selection",
                    "report": "wrong deployed operation, state or key",
                    "chain": "ledger state mismatch",
                    "manifest": "changed .* manifest.json",
                    "registry": "changed replay inputs",
                    "staged": "changed replay inputs",
                }
                with self.assertRaisesRegex(ValueError, reasons[fault]):
                    CHECK["run"](*args)
        params.assert_called_once_with(work, cache=self.root)
        self.assertEqual(output.getvalue(), "")
        if preflight or fault == "preflight":
            capture.assert_not_called()
            self.assertEqual(events, ["preflight", "witness"] if composed else ["preflight"])
        else:
            capture.assert_called_once_with(URL)
            expected = ["preflight", "enter", "deploy"]
            if fault not in {"selection", "report"}:
                expected.append("audit")
            self.assertEqual(events, [*expected, "exit"])

    def test_a_run_refuses_bundles_of_another_compiler(self):
        for compilers, text in (
            ({OPS[1]: "6" * 64}, "name different compilers"),
            (dict.fromkeys(OPS, "6" * 64), "the bundles name compiler 6+, but commit "),
        ):
            with self.subTest(text=text), tempfile.TemporaryDirectory() as directory:
                config, _, pins = synthetic_config(Path(directory).resolve(), compilers)
                registry = Path(directory) / "registry.json"
                registry.write_text(json.dumps({"sources": [sample(pins)[1]]}))
                with (
                    patch.dict(GLOBALS, PINS=pins, run_case=Mock()),
                    patch.dict(CHECK["SDK"], registry_pin=CHECK["digest"](registry.read_bytes())),
                    self.assertRaisesRegex(ValueError, text),
                ):
                    CHECK["run"](Path(directory), config, registry, {}, True)

    def test_preflight_never_starts_node(self):
        self.replay(preflight=True)

    def test_composed_preflight_checks_witness_before_node(self):
        self.replay(preflight=True, composed=True)

    def test_failed_preflight_stops_before_node(self):
        self.replay(fault="preflight")

    def test_live_replay_returns_report_after_node_cleanup(self):
        self.replay()

    def test_validation_or_chain_failure_cleans_node_without_publication(self):
        for fault in ("selection", "report", "chain"):
            with self.subTest(fault=fault):
                self.replay(fault=fault)

    def test_mutated_replay_inputs_are_rejected_after_audit(self):
        for fault in ("registry", "staged", "manifest"):
            with self.subTest(fault=fault):
                self.replay(fault=fault)


if __name__ == "__main__":
    unittest.main()
