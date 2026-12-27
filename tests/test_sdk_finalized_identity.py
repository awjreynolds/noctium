"""Offline coverage checks for retained ConstructorPreflight finality."""
import copy
import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-finalized-identity.py"))
CHECK = CHECKER["check"]
DEPLOY = "sdk-initializer-finality.json"
INSPECT = "sdk-inspection-finality.json"
GENERATED = "sdk-generated-inspection-finality.json"
REPORTS = (DEPLOY, INSPECT, GENERATED)
SAMPLE = "sdk-initializer-deployment.json"
INIT_OP = "ConstructorPreflight.constructor"
INSPECT_OP = "ConstructorPreflight.inspect"


class FinalizedIdentity(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        self.evidence = self.root / "docs/development"
        self.evidence.mkdir(parents=True)
        self.original = {}
        for filename in (SAMPLE, *REPORTS):
            raw = (ROOT / "docs/development" / filename).read_bytes()
            self.original[filename] = raw
            (self.evidence / filename).write_bytes(raw)
        sample = json.loads(self.original[SAMPLE])
        self.registry = sample["registrySha256"]
        self.target = sample["targetProfile"]
        self.rows = {
            INIT_OP: {
                "operation": INIT_OP, "declaration": "ConstructorPreflight", "kind": "constructor",
                "schemaSha256": sample["constructorSchemaSha256"],
                "artifactSha256": {k: v for k, v in sample["artifactSha256"].items() if not k.endswith(".zkir")},
            },
            INSPECT_OP: {
                "operation": INSPECT_OP, "declaration": "ConstructorPreflight", "kind": "entrypoint", "index": 0,
                "binding": "bindings/typescript/ConstructorPreflight.inspect.ts",
                "plan": "ConstructorPreflight.inspect.impact.json", "zkir": "ConstructorPreflight.inspect.zkir",
                "artifactSha256": sample["artifactSha256"],
            },
        }
        self.check()

    def check(self):
        return CHECK(self.rows, self.target, self.registry, root=self.root)

    def test_retained_identity_without_live_services(self):
        with patch("http.client.HTTPConnection", side_effect=AssertionError("unexpected network")):
            with patch("subprocess.run", side_effect=AssertionError("unexpected external program")):
                result = self.check()
        self.assertIs(result["releaseCredit"], False)
        self.assertEqual(result["scope"], "retained-disposable-finality")
        self.assertEqual(result["finalityReportSha256"], {
            name: hashlib.sha256(self.original[name]).hexdigest() for name in REPORTS
        })
        self.assertEqual(result["deploymentEvidenceSha256"], hashlib.sha256(self.original[SAMPLE]).hexdigest())
        self.assertEqual(result["genesis"], json.loads(self.original[DEPLOY])["genesis"])
        self.assertEqual(result["registrySha256"], self.registry)
        self.assertEqual(result["inspectVerifierSha256"],
                         json.loads(self.original[SAMPLE])["rustReplay"]["inspectVerifierSha256"])
        for op, reports in ((INIT_OP, {DEPLOY}), (INSPECT_OP, {INSPECT, GENERATED})):
            row = result["operations"][op]
            self.assertEqual(set(row["finalityReportSha256"]), reports)
            self.assertEqual(row["artifactSha256"], self.rows[op]["artifactSha256"])
            self.assertEqual(row["seeds"], ["0", "19", "65535"])
        for deployment, entry in zip(result["deployments"], json.loads(self.original[INSPECT])["deployments"],
                                     strict=True):
            self.assertEqual(deployment["seedValue"], entry["seedValue"])
            self.assertEqual(deployment["taggedDeploySha256"], entry["receipt"]["contractAddress"])
            self.assertEqual(deployment["deployedStateSha256"], entry["receipt"]["contractStateSha256"])
            self.assertEqual(deployment["inspectSuccessorSha256"], entry["call"]["contractStateSha256"])

    def test_report_digest_and_exact_inventory(self):
        for filename, raw in self.original.items():
            with self.subTest(filename=filename):
                path = self.evidence / filename
                try:
                    path.write_bytes(raw + b" ")
                    with self.assertRaisesRegex(ValueError, "changed finalized identity evidence"):
                        self.check()
                    path.unlink()
                    with self.assertRaisesRegex(ValueError, "missing_finalized_identity_file"):
                        self.check()
                    path.symlink_to(ROOT / "docs/development" / filename)
                    with self.assertRaisesRegex(ValueError, "symlink_finalized_identity_path"):
                        self.check()
                finally:
                    path.unlink(missing_ok=True)
                    path.write_bytes(raw)

    def test_exact_registry_schema_operations_and_artifacts(self):
        for operation, field, value in (
            (INIT_OP, "schemaSha256", "0" * 64),
            (INIT_OP, "artifactSha256", self.rows[INSPECT_OP]["artifactSha256"]),
            (INIT_OP, "operation", INSPECT_OP),
            (INSPECT_OP, "index", False),
            (INSPECT_OP, "zkir", self.rows[INSPECT_OP]["plan"]),
            (INSPECT_OP, "artifactSha256", {**self.rows[INSPECT_OP]["artifactSha256"], "extra.zkir": "0" * 64}),
        ):
            with self.subTest(operation=operation, field=field), patch.dict(self.rows[operation], {field: value}):
                with self.assertRaisesRegex(ValueError, "artifact identity"):
                    self.check()
        with self.assertRaisesRegex(ValueError, "artifact identity"):
            CHECK(self.rows, self.target, "0" * 64, root=self.root)
        with self.assertRaisesRegex(ValueError, "artifact identity"):
            CHECK(self.rows, {**self.target, "sha256": "0" * 64}, self.registry, root=self.root)

    def repinned_report(self, filename, report, error):
        path = self.evidence / filename
        raw = json.dumps(report).encode()
        path.write_bytes(raw)
        if filename == SAMPLE:
            pins = CHECKER["FINALITY"]
            changed = {"DEPLOYMENT_PIN": hashlib.sha256(raw).hexdigest()}
        else:
            pins = CHECKER["FINALITY_REPORTS"]
            _, operation, generated = pins[filename]
            changed = {filename: (hashlib.sha256(raw).hexdigest(), operation, generated)}
        try:
            with patch.dict(pins, changed), self.assertRaisesRegex(ValueError, error):
                self.check()
        finally:
            path.write_bytes(self.original[filename])

    def test_repin_cannot_cross_network_or_operation(self):
        report = json.loads(self.original[INSPECT])
        self.repinned_report(INSPECT, {**report, "genesis": "0" * 64}, "initializer identity")
        self.repinned_report(INSPECT, json.loads(self.original[DEPLOY]), "initializer identity")
        self.repinned_report(DEPLOY, {**json.loads(self.original[DEPLOY]), "releaseCredit": True},
                             "initializer identity")

    def test_repin_cannot_cross_seed_states_or_skip_call(self):
        good = json.loads(self.original[INSPECT])
        report = copy.deepcopy(good)
        report["deployments"][0]["receipt"]["contractStateSha256"] = good["deployments"][1]["receipt"][
            "contractStateSha256"]
        self.repinned_report(INSPECT, report, "invalid ScalarWitness finality evidence: state digest$")
        report = copy.deepcopy(good)
        report["deployments"][0]["call"]["contractStateSha256"] = good["deployments"][1]["call"][
            "contractStateSha256"]
        self.repinned_report(INSPECT, report, "invalid ScalarWitness finality evidence: state digest$")
        report = copy.deepcopy(good)
        report["deployments"][0]["call"]["contractAddress"] = good["deployments"][1]["receipt"]["contractAddress"]
        self.repinned_report(INSPECT, report, "initializer contract address$")
        report = copy.deepcopy(good)
        report["deployments"][1].pop("call")
        self.repinned_report(INSPECT, report, "initializer seed fields$")

    def test_repin_cannot_cross_generated_transcript_or_deploy_action(self):
        report = json.loads(self.original[GENERATED])
        report["deployments"][0]["transcriptSha256"] = report["deployments"][1]["transcriptSha256"]
        self.repinned_report(GENERATED, report, "generated client transcript")
        sample = json.loads(self.original[SAMPLE])
        cases = sample["taggedDeployActions"]["cases"]
        cases[0]["taggedDeploySha256"] = cases[1]["taggedDeploySha256"]
        self.repinned_report(SAMPLE, sample, "deploy action identity")
        sample = json.loads(self.original[SAMPLE])
        sample["rustReplay"]["inspectVerifierSha256"] = "0" * 64
        self.repinned_report(SAMPLE, sample, "verifier identity")


if __name__ == "__main__":
    unittest.main()
