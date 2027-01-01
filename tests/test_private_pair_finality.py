"""Exercise the private-pair replay without Cargo, wallet data, or a node."""
from contextlib import contextmanager
import hashlib
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = runpy.run_path(str(ROOT / "tests/compiler_fixture.py"))
PINS = runpy.run_path(str(ROOT / "scripts/record_pins.py"))["pins_of"]("pairs")
DRIVER = runpy.run_path(str(ROOT / "scripts/proofs/replay-private-pair-finality.py"))
OLD = runpy.run_path(str(ROOT / "tests/test_sdk_pair_finality.py"))
SDK = DRIVER["SDK"]
PAIR = DRIVER["PAIR"]
COUNTER = DRIVER["COUNTER"]
AUDIT = DRIVER["AUDIT"]
CALLEE, CALLER = (DRIVER[key] for key in ("CALLEE", "CALLER"))
START, URL, COMPILER, digest = (OLD[key] for key in ("START", "URL", "COMPILER", "digest"))


def bundle(root, operation, source, compiler=COMPILER):
    root.mkdir(exist_ok=True)
    names = [source, "noctium.json", operation + ".zkir", operation + ".impact.json", "entrypoint.verifier"]
    files = {}
    entries = []
    for index, name in enumerate(names):
        path = "keys/entrypoint.verifier" if name == "entrypoint.verifier" else f"file-{index}"
        raw = f"{operation} {name}\n".encode()
        destination = root / path
        destination.parent.mkdir(exist_ok=True)
        destination.write_bytes(raw)
        files[name] = SDK["digest"](raw)
        entries.append({"role": "source" if name == source else "artifact", "name": name, "path": path, "sha256": files[name], "size": len(raw)})
    raw = SDK["encoded"]({"compiler": {"sourceDigest": compiler}, "entries": entries})
    (root / "manifest.json").write_bytes(raw)
    return {"bundle": str(root), "manifestSha256": SDK["digest"](raw)}, files


class PrivatePairReplay(unittest.TestCase):
    def setUp(self):
        directory = self.enterContext(tempfile.TemporaryDirectory())
        self.root = Path(directory).resolve()
        self.enterContext(FIXTURE["inventory"](PAIR["IDENTITY"]))
        self.work = self.root / "work"
        self.work.mkdir()
        self.config, settings, pins = OLD["synthetic_config"](self.root)
        old_root = Path(settings[CALLEE]["bundle"])
        settings[CALLEE], files = bundle(old_root, CALLEE, "contracts/WitnessSource.lean")
        pins[CALLEE] = settings[CALLEE]["manifestSha256"], files["entrypoint.verifier"]
        self.config.write_bytes(SDK["encoded"](settings))
        private, _ = bundle(self.root / "private", CALLER, "tests/PairPrivateCaller.lean")
        self.private = self.root / "private.json"
        self.private.write_bytes(SDK["encoded"]({CALLER: private}))
        self.source = {"source": "WitnessSource", "sourceSha256": files["contracts/WitnessSource.lean"],
                       "manifestSha256": files["noctium.json"], "files": files}
        self.registry = self.root / "registry.json"
        self.registry.write_bytes(SDK["encoded"]({"sources": [self.source]}))
        self.enterContext(patch.dict(SDK, registry_pin=SDK["digest"](self.registry.read_bytes())))
        self.enterContext(patch.dict(PAIR["check_config"].__globals__, PINS=pins))
        self.enterContext(patch.dict(PAIR, PINS=pins))
        self.enterContext(patch.dict(DRIVER["run"].__globals__, CALLER_MANIFEST=private["manifestSha256"]))
        self.deployments = DRIVER["deployment_evidence"](self.config, self.private, self.source)
        for fields, root in zip(self.deployments, (old_root, self.root / "private"), strict=True):
            key = (root / "keys/entrypoint.verifier").read_bytes()
            self.assertEqual(fields["installedVerifierSha256"], hashlib.sha256(key).hexdigest())
        self.report, _ = OLD["sample"]()
        self.report["registrySha256"] = SDK["registry_pin"]
        self.report["deployments"].pop(0)
        for deployment, fields in zip(self.report["deployments"], self.deployments, strict=True):
            deployment.update(fields)
        callee, caller = [entry["receipt"] for entry in self.report["deployments"]]
        self.report.update(
            call={**caller, "event": "Call", "height": "10", "finalizedHeight": "11",
                  "blockHash": digest(126), "finalizedHash": digest(127), "transactionId": digest(113),
                  "extrinsicHash": digest(133), "intentId": digest(153)},
            callee={"contractAddress": callee["contractAddress"], "contractStateBytes": 1486,
                    "contractStateSha256": digest(143)},
            result={"total": "14", "route": callee["contractAddress"]},
        )
        self.params = (self.root / "build/verified-params/bls_midnight_2p9")
        self.params.parent.mkdir(parents=True)
        self.params.write_bytes(b"K7 fixture")
        self.enterContext(patch.dict(AUDIT, SRS=SDK["digest"](self.params.read_bytes())))
        DRIVER["validate"](self.report, self.deployments)
        self.audit = PAIR["inclusion_audit"](SDK["encoded"](self.report))

    def test_record_needs_the_reader_that_decoded_both_states(self):
        validate, reader = DRIVER["validate_recovered"], "the separate reader did not confirm this composed call"
        record = {**self.report, "inclusionAudit": self.audit, "recovery": DRIVER["RECOVERY"]}
        self.assertEqual(validate(record, self.deployments), DRIVER["validate"](self.report, self.deployments))
        old_reader = DRIVER["MODULE"] + "sdk_pair_cold_audit"
        for name, changed in (
            ("missing", {key: value for key, value in record.items() if key != "inclusionAudit"}),
            ("reader without the states", {**record, "inclusionAudit": {**self.audit, "case": old_reader}}),
            ("other evidence", {**record, "callee": {**record["callee"], "contractStateSha256": digest(999)}}),
        ):
            with self.subTest(changed=name), self.assertRaisesRegex(ValueError, reader):
                validate(changed, self.deployments)

    def test_rejects_crossed_caller_source(self):
        self.report["deployments"][1]["sourceSha256"] = self.source["sourceSha256"]
        with self.assertRaisesRegex(ValueError, "wrong deployed operation, state or key"):
            DRIVER["validate"](self.report, self.deployments)

    def test_rejects_non_local_release_claim(self):
        self.report["releaseCredit"] = True
        with self.assertRaisesRegex(ValueError, "wrong pair deployment network or profile"):
            DRIVER["validate"](self.report, self.deployments)

    def test_private_bundle_pin_cannot_be_replaced(self):
        settings = PAIR["load"](self.private)
        path = Path(settings[CALLER]["bundle"]) / "manifest.json"
        path.write_bytes(path.read_bytes() + b" ")
        settings[CALLER]["manifestSha256"] = SDK["digest"](path.read_bytes())
        self.private.write_bytes(SDK["encoded"](settings))
        with self.assertRaisesRegex(ValueError, "wrong .* bundle pin"):
            DRIVER["deployment_evidence"](self.config, self.private, self.source)

    def test_rejects_a_record_without_a_compiler(self):
        for value in (None, "A" * 64):
            self.report["compilerDigest"] = value
            with self.assertRaisesRegex(ValueError, "the record names no compiler digest"):
                DRIVER["validate"](self.report, self.deployments)
        del self.report["compilerDigest"]
        with self.assertRaisesRegex(ValueError, "the record names no compiler digest"):
            DRIVER["validate"](self.report, self.deployments)

    def test_a_run_refuses_a_caller_bundle_of_another_compiler(self):
        private, _ = bundle(self.root / "private", CALLER, "tests/PairPrivateCaller.lean", "6" * 64)
        self.private.write_bytes(SDK["encoded"]({CALLER: private}))
        with (
            patch.dict(DRIVER["run"].__globals__, CALLER_MANIFEST=private["manifestSha256"]),
            self.assertRaisesRegex(ValueError, "the bundles name compiler 6+, but commit "),
        ):
            DRIVER["run"](self.work, self.config, self.registry, self.private, {}, True)

    def replay(self, *, fault=None, preflight=False, interrupt_writer=False):
        phases = []
        writer_binary = self.root / "runtime-test"

        def build_binary(env):
            phases.append("build")
            self.assertNotIn(DRIVER["NODE_ENV"], env)
            self.assertNotIn(DRIVER["STAGE_ENV"], env)
            return writer_binary

        def interrupt(binary, case, env):
            phases.append("kill")
            self.assertEqual((binary, case), (writer_binary, DRIVER["RESUME"]))
            self.assertEqual(env[DRIVER["STAGE_ENV"]], "kill")
            self.assertEqual(env[DRIVER["NODE_ENV"]], URL)
            self.assertEqual(Path(env[DRIVER["JOURNAL_ENV"]]), self.work / "journal")
            evidence = Path(env[DRIVER["EVIDENCE_ENV"]])
            self.assertEqual(evidence, self.work / "public-inclusion.json")
            self.assertEqual(evidence.read_bytes(), SDK["encoded"](self.report))
            if fault == "interrupt":
                raise ValueError("writer did not exit from SIGKILL")
            if fault == "post-interrupt":
                evidence.write_bytes(b"{}")

        @contextmanager
        def node(prefix, *, separate_relay_bridge):
            self.assertEqual((prefix, separate_relay_bridge), ("noctium-private-pair-", True))
            phases.append("enter")
            try:
                yield URL
            finally:
                phases.append("exit")

        def check_chain(rows, start):
            self.assertEqual(start, START)
            self.assertEqual(rows[:-2], [item["receipt"] for item in self.report["deployments"]])
            self.assertEqual(rows[-2:], [self.report["call"], {**self.report["call"], **self.report["callee"]}])
            phases.append("chain")
            if fault == "chain":
                raise ValueError("chain differs")

        external = subprocess.run

        def run(command, **options):
            return external(command, **options) if command[0] == "git" else rust(command, **options)

        def rust(command, *, cwd, env, **options):
            self.assertEqual(cwd, ROOT)
            self.assertEqual(command[-6:], ["--", "--exact", "--ignored", "--nocapture", "--color", "never"])
            name = command[-7]
            staged = Path(env[DRIVER["CONFIG_ENV"]])
            self.assertEqual(staged, self.work / "config.json")
            self.assertEqual(staged.read_bytes(), self.config.read_bytes())
            private = Path(env[DRIVER["PRIVATE_CONFIG_ENV"]])
            self.assertEqual(private.read_bytes(), self.private.read_bytes())
            output = f"test {name} ... ok\n"
            if name in (PAIR["PREFLIGHT"], DRIVER["MODULE"] + "sdk_pair_funded_witness_preflight",
                        DRIVER["PREFLIGHT"]):
                phases.append(name.rsplit("::", 1)[-1])
                for key in ("NODE_ENV", "JOURNAL_ENV", "EVIDENCE_ENV", "STAGE_ENV"):
                    self.assertNotIn(DRIVER[key], env)
                return subprocess.CompletedProcess(command, 0, stdout=output)
            self.assertEqual(env[DRIVER["NODE_ENV"]], URL)
            evidence = Path(env[DRIVER["EVIDENCE_ENV"]])
            if name == DRIVER["COMPOSE"]:
                self.assertIs(options["stderr"], subprocess.DEVNULL)
                phases.append("compose")
                public = {key: self.report[key] for key in DRIVER["COMPOSE_FIELDS"]}
                if fault == "leak":
                    public["journal"] = {}
                evidence.write_bytes(SDK["encoded"](public))
            elif name == DRIVER["MODULE"] + "sdk_pair_state_audit":
                phases.append("cold")
                self.assertNotIn(DRIVER["JOURNAL_ENV"], env)
                self.assertEqual(evidence.read_bytes(), SDK["encoded"](self.report))
                if fault == "cold":
                    output = ""
                if fault == "pre-interrupt":
                    evidence.write_bytes(b"{}")
            else:
                self.assertEqual(name, DRIVER["RESUME"])
                self.assertIs(options["stderr"], subprocess.DEVNULL)
                stage = env[DRIVER["STAGE_ENV"]]
                phases.append(stage)
                self.assertEqual(evidence.read_bytes(), SDK["encoded"](self.report))
                if fault != "marker" or stage != "lost":
                    output += f"NOCTIUM_SDK_PAIR_DUAL_{stage.upper()}\n"
                if stage == "lost":
                    if fault == "audited":
                        evidence.write_bytes(b"{}")
                    if fault == "submitted":
                        (self.work / "deployments.json").write_bytes(b"{}")
                if stage == "terminal":
                    if fault == "registry":
                        self.registry.write_bytes(b"{}")
                    if fault == "bundle":
                        metadata = self.root / "private/file-1"
                        metadata.write_bytes(b"X" + metadata.read_bytes()[1:])
            return subprocess.CompletedProcess(command, 0, stdout=output)

        env = {DRIVER[key]: "stale" for key in ("NODE_ENV", "JOURNAL_ENV", "EVIDENCE_ENV", "STAGE_ENV")}
        env["NOCTIUM_CHECKOUT"] = str(self.root)
        changed_audit = r"changed replay input or evidence public-inclusion.json"
        reasons = {"chain": "chain differs", "leak": "unexpected pair evidence fields",
                   "cold": "wrong Rust test selection", "marker": "wrong restart marker",
                   "interrupt": "writer did not exit from SIGKILL",
                   "audited": changed_audit, "pre-interrupt": changed_audit, "post-interrupt": changed_audit,
                   "submitted": r"changed replay input or evidence deployments.json",
                   "registry": r"changed replay input or evidence registry.json",
                   "bundle": "changed .* bundle artifact"}
        with (
            patch.dict(COUNTER["CHAIN"], disposable_node=node),
            patch.dict(COUNTER["FUNDS"], prepare_parameters=lambda work, **_: (work / "params").mkdir()),
            patch.dict(COUNTER, check_chain=check_chain),
            patch.dict(AUDIT, capture_start=lambda _: dict(START)),
            patch.dict(PAIR, restart_binary=build_binary),
            patch.dict(DRIVER["INTERRUPTER"], interrupt=interrupt),
            patch("subprocess.run", side_effect=run),
        ):
            arguments = self.work, self.config, self.registry, self.private, env, preflight
            if fault is None:
                return phases, DRIVER["run"](*arguments, interrupt_writer=interrupt_writer)
            with self.assertRaisesRegex(ValueError, reasons[fault]):
                DRIVER["run"](*arguments, interrupt_writer=interrupt_writer)
        self.assertEqual(phases[-1], "exit")
        if fault in {"audited", "submitted", "marker"}:
            self.assertEqual(phases[-2], "lost")
        return phases, None

    def test_preflight_never_starts_node(self):
        phases, result = self.replay(preflight=True)
        self.assertEqual(phases, ["sdk_pair_deployment_bundle_preflight", "sdk_pair_funded_witness_preflight",
                                  "sdk_pair_dual_preflight"])
        self.assertIsNone(result)

    def test_publication_requires_both_audits_and_three_restarts(self):
        phases, result = self.replay()
        self.assertEqual(phases[-8:], ["enter", "compose", "chain", "cold", "lost", "commit", "terminal", "exit"])
        self.assertEqual(result, {**self.report, "inclusionAudit": self.audit, "recovery": {
            "boundary": "callerCasSynced", "lostCasReply": True, "privateCommits": 2,
            "lostExchanges": 1, "commitExchanges": 2, "terminalExchanges": 0,
        }})
        self.assertIs(result["releaseCredit"], False)

    def test_interruption_preflight_builds_writer_without_starting_node(self):
        phases, result = self.replay(preflight=True, interrupt_writer=True)
        self.assertEqual(phases, ["sdk_pair_deployment_bundle_preflight", "sdk_pair_funded_witness_preflight",
                                  "sdk_pair_dual_preflight", "build"])
        self.assertIsNone(result)

    def test_interruption_replaces_lost_stage_and_reports_verified_sigkill(self):
        phases, result = self.replay(interrupt_writer=True)
        self.assertEqual(phases[-9:], ["build", "enter", "compose", "chain", "cold",
                                      "kill", "commit", "terminal", "exit"])
        self.assertEqual(result, {**self.report, "inclusionAudit": self.audit, "recovery": {
            "boundary": "callerCasSynced", "lostCasReply": True, "privateCommits": 2,
            "lostExchanges": 1, "commitExchanges": 2, "terminalExchanges": 0,
            "writerExit": "SIGKILL", "checkpoint": "afterCallerCasSyncBeforeReply",
        }})

    def test_interruption_failure_stops_before_recovery(self):
        phases, _ = self.replay(fault="interrupt", interrupt_writer=True)
        self.assertEqual(phases[-3:], ["cold", "kill", "exit"])

    def test_rejects_changed_audit_before_interruption(self):
        phases, _ = self.replay(fault="pre-interrupt", interrupt_writer=True)
        self.assertEqual(phases[-2:], ["cold", "exit"])

    def test_rejects_changed_audit_after_interruption(self):
        phases, _ = self.replay(fault="post-interrupt", interrupt_writer=True)
        self.assertEqual(phases[-3:], ["cold", "kill", "exit"])

    def test_rejects_chain_fault(self):
        self.replay(fault="chain")

    def test_refuses_to_publish_a_record_that_its_own_reader_refuses(self):
        with (patch.dict(PAIR, inclusion_audit=lambda data: {}),
              self.assertRaisesRegex(ValueError, "the separate reader did not confirm this composed call")):
            self.replay()

    def test_rejects_cold_audit_failure(self):
        self.replay(fault="cold")

    def test_rejects_missing_restart_marker(self):
        self.replay(fault="marker")

    def test_rejects_private_fields_in_submitted_report(self):
        self.replay(fault="leak")

    def test_rejects_changed_cold_audited_report(self):
        self.replay(fault="audited")

    def test_rejects_changed_submitted_report(self):
        self.replay(fault="submitted")

    def test_rejects_changed_registry(self):
        self.replay(fault="registry")

    def test_rejects_changed_bundle_artifact(self):
        self.replay(fault="bundle")


class PrivatePairRetained(unittest.TestCase):
    INTERRUPTED = False
    PATH = ROOT / "docs/development/sdk-private-pair-finality.json"
    PIN = PINS["sdk-private-pair-finality"]
    REFERENCE = ROOT / "docs/development/sdk-pair-callee-recovery.json"
    REFERENCE_PIN = PINS["sdk-pair-callee-recovery"]

    def setUp(self):
        self.raw = self.PATH.read_bytes()
        self.report = DRIVER["ART"]["strict_json"](self.raw, self.PATH.name)
        existing = self.REFERENCE.read_bytes()
        self.assertEqual(SDK["digest"](existing), self.REFERENCE_PIN)
        callee, _ = DRIVER["ART"]["strict_json"](existing, self.REFERENCE.name)["deployments"]
        self.deployments = (
            {key: value for key, value in callee.items() if key not in {"receipt", "state"}},
            {
                "operation": CALLER, "contractName": "TypedWitness.PairPrivateCaller", "entrypoint": "forward",
                "manifestSha256": "b600245b81e7599ffc1c2ea73ecb8267ec8b1d5f626ea9128d75ccecf5ac009e",
                "sourceSha256": "82c05adb141e6803b413369c5940690d6ac053a0545cffb2a7137ebaa936f682",
                "compilerManifestSha256": "951c6b0ecbe0decad1768fc50c8a8e8b3eb65ce0290366cb98231c5a09d0325b",
                "circuitSha256": "ee5daa4e9c4baed62161a8cf747038b31a7b100e261491495b5a47cdf8854826",
                "planSha256": "19d9d76a384ae2d84846289ad7f61b31ba774776b1905de220340565ec21985f",
                "verifierKeySha256": "2fadaa8a4ba26405c4e27c0150472050edaf4387329df24a0b9309dff5d50af4",
                "installedVerifierSha256": "2fadaa8a4ba26405c4e27c0150472050edaf4387329df24a0b9309dff5d50af4",
            },
        )
        saved = runpy.run_path(str(ROOT / "tests/pending_inputs.py"))["historical_receipt"](self.PATH.stem)
        if saved and saved["registrySha256"] != SDK["registry_pin"]:
            with self.assertRaisesRegex(ValueError, "wrong pair deployment network or profile"):
                self.check_public_record(self.report)
            self.enterContext(patch.dict(SDK, registry_pin=saved["registrySha256"]))
            caller = saved["deployments"][1]
            self.deployments = self.deployments[0], {key: caller[key] for key in self.deployments[1]}
        self.check_public_record(self.report)

    def check_public_record(self, report):
        return DRIVER["validate_recovered"](report, self.deployments, interrupted=self.INTERRUPTED)

    def check_pin(self, data):
        DRIVER["require"](SDK["digest"](data) == self.PIN, "unexpected retained report digest")

    def test_retained_public_record(self):
        self.check_pin(self.raw)
        rows = self.check_public_record(self.report)
        self.assertEqual(rows[:2], [entry["receipt"] for entry in self.report["deployments"]])
        self.assertEqual(rows[2:], [self.report["call"], {**self.report["call"], **self.report["callee"]}])

    def test_rejects_replaced_public_transaction(self):
        original = self.report["call"]["transactionId"].encode()
        substituted = self.raw.replace(original, digest(900).encode())
        self.assertNotEqual(substituted, self.raw)
        with self.assertRaisesRegex(ValueError, "unexpected retained report digest"):
            self.check_pin(substituted)

    def test_rejects_old_single_writer_caller(self):
        existing = DRIVER["ART"]["strict_json"](self.REFERENCE.read_bytes(), self.REFERENCE.name)
        self.report["deployments"][1] = existing["deployments"][1]
        with self.assertRaisesRegex(ValueError, "wrong deployed operation, state or key"):
            self.check_public_record(self.report)

    def test_rejects_crossed_installed_keys(self):
        callee, caller = self.report["deployments"]
        caller["installedVerifierSha256"] = callee["installedVerifierSha256"]
        with self.assertRaisesRegex(ValueError, "wrong deployed operation, state or key"):
            self.check_public_record(self.report)

    def test_rejects_fake_result(self):
        self.report["result"]["total"] = "15"
        with self.assertRaisesRegex(ValueError, "unexpected composed call successor"):
            self.check_public_record(self.report)

    def test_rejects_registry_credit(self):
        self.report["registryCredit"] = True
        with self.assertRaisesRegex(ValueError, "wrong pair deployment network or profile"):
            self.check_public_record(self.report)

    def test_rejects_private_fields(self):
        self.report["call"]["privateInputs"] = {}
        with self.assertRaisesRegex(ValueError, "unexpected primary call receipt"):
            self.check_public_record(self.report)

    def test_rejects_recovery_counter_and_type_changes(self):
        for key, value in (
            ("privateCommits", 1), ("lostExchanges", True), ("commitExchanges", 1),
            ("terminalExchanges", False), ("lostCasReply", 1), ("boundary", "calleeAccepted"),
            ("snapshot", {}),
        ):
            with self.subTest(key=key):
                fake = {**self.report, "recovery": {**self.report["recovery"], key: value}}
                with self.assertRaisesRegex(ValueError, "wrong pair recovery summary"):
                    self.check_public_record(fake)


class InterruptedPairRetained(PrivatePairRetained):
    PATH = ROOT / "docs/development/sdk-private-pair-interruption.json"
    PIN = PINS["sdk-private-pair-interruption"]
    INTERRUPTED = True

    def test_rejects_wrong_exit_and_checkpoint(self):
        for key, value in (("writerExit", "SIGTERM"), ("checkpoint", "afterCalleeCasSync")):
            with self.subTest(key=key):
                recovery = {**self.report["recovery"], key: value}
                with self.assertRaisesRegex(ValueError, "wrong pair recovery summary"):
                    self.check_public_record({**self.report, "recovery": recovery})

    def test_separate_funded_transaction(self):
        prior = DRIVER["ART"]["strict_json"](PrivatePairRetained.PATH.read_bytes(), "prior replay")
        self.assertNotEqual(self.report["call"]["transactionId"], prior["call"]["transactionId"])
        with self.assertRaisesRegex(ValueError, "wrong pair recovery summary"):
            self.check_public_record(prior)


if __name__ == "__main__":
    unittest.main()
