"""Check rejected candidate and infrastructure classifications without native tools."""
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / "tests/private-claim-sequence-checker.mjs"
RUNNER = runpy.run_path(str(ROOT / "scripts/proofs/check-private-claim-sequence.py"))
STATE = [
    {"name": "acceptedRoot", "kind": {"cell": "Native"}},
    {"name": "campaignId", "kind": {"cell": "Native"}},
    {"name": "spent", "kind": {"map": ["Native", "Bool"]}},
]


class SequenceBoundaryTest(unittest.TestCase):
    def setUp(self):
        parent = ROOT / "build/experiments"
        parent.mkdir(parents=True, exist_ok=True)
        self.work = Path(self.enterContext(tempfile.TemporaryDirectory(dir=parent)))
        self.ledger = self.write("ledger.mjs", "export {}")
        self.fixture = self.write("fixture.json", "{}")
        self.call = self.write("call.json", "{}")

    def write(self, name, text):
        path = self.work / name
        path.write_text(text)
        return path

    def check(self, state, module):
        checker = self.write("checker.mjs", module)
        plan = self.write("plan.json", json.dumps({"state": state}))
        result = subprocess.run(["node", CHECKER, "compare", self.ledger, checker, plan, self.call, self.fixture],
                                capture_output=True, check=False, text=True, timeout=20)
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertFalse(result.stderr)
        return json.loads(result.stdout)

    def test_native_build_identity_cannot_cross_modes(self):
        verify = RUNNER["verify_native"]
        historical, rebuilt = RUNNER["NATIVE_ZKIR_SHA256"], RUNNER["REBUILT_BINARY"]
        manifest = RUNNER["REBUILT_MANIFEST"]
        for binary, record, accepted in [(historical, None, True), (rebuilt, manifest, True),
                                          (rebuilt, None, False), (historical, manifest, False),
                                          (rebuilt, "0" * 64, False), ("0" * 64, manifest, False)]:
            with self.subTest(binary=binary, record=record), patch.dict(
                verify.__globals__, {"digest": lambda path: path}
            ):
                if accepted:
                    self.assertEqual(verify(binary, record), binary)
                else:
                    with self.assertRaises(RUNNER["CheckFailure"]):
                        verify(binary, record)

    def test_behavior_changing_state_schema_is_a_candidate_difference(self):
        # A stub rejects ZKIR decoding so both tests stop before using the ledger.
        module = "export const Zkir = {fromJson() {throw Error()}}; export const check = () => null;"
        reordered = [{key: row[key] for key in reversed(row)} for row in STATE]
        self.assertEqual(self.check(reordered, module)["firstDivergence"]["boundary"], "native-call-decode")
        for state in (
            [STATE[1], STATE[0], STATE[2]],
            STATE[:2],
            [*STATE[:2], {"name": "spent", "kind": {"map": ["Native", "Native"]}}],
        ):
            with self.subTest(state=state):
                report = self.check(state, module)
                self.assertEqual(report["classification"], "candidate-difference")
                self.assertEqual(report["firstDivergence"]["boundary"], "impact-state-layout")

    def test_incomplete_checker_module_is_an_infrastructure_failure(self):
        for module in ("export const check = () => null;", "export const Zkir = {fromJson() {throw Error()}};"):
            with self.subTest(module=module):
                report = self.check(STATE, module)
                self.assertEqual(report["classification"], "infrastructure-failure")
                self.assertEqual(report["firstDivergence"]["boundary"], "zkir-checker-load")

    def test_child_report_requires_exact_types_and_exit_status(self):
        expected = RUNNER["expected_sample"](self.call, self.call)
        validate = RUNNER["check_sample"]
        raw = json.dumps(expected)
        self.assertEqual(validate(subprocess.CompletedProcess([], 0, raw), expected), expected)
        for code, output in [(1, raw), (2, raw), (0, "null"), (0, "[]"), (0, "{"),
                             (0, '{"status":"passed",' + raw[1:]),
                             (0, raw.replace("true", "1", 1)), (0, raw.replace("true", "false", 1)),
                             (0, json.dumps({**expected, "replay": {"unexpected": "private-sentinel"}}))]:
            with self.assertRaises(RUNNER["CheckFailure"]) as caught:
                validate(subprocess.CompletedProcess([], code, output), expected)
            self.assertEqual(caught.exception.boundary, "native-sample-report")
            self.assertNotIn("private-sentinel", json.dumps(vars(caught.exception)))

    def test_public_failure_fields_are_closed(self):
        validate = RUNNER["check_sample"]
        detail = {"boundary": "impact-state-layout", "step": 3, "field": "state-schema"}
        valid = {"status": "failed", "classification": "candidate-difference", "firstDivergence": detail}
        with self.assertRaises(RUNNER["CheckFailure"]) as caught:
            validate(subprocess.CompletedProcess([], 2, json.dumps(valid)), {})
        self.assertEqual((caught.exception.boundary, caught.exception.step), ("impact-state-layout", 3))
        for change in ({"classification": "private-sentinel"}, {"extra": "private-sentinel"},
                       *({"firstDivergence": {**detail, k: v}} for k, v in (
                           ("step", True), ("step", -1), ("field", {"private-sentinel": 1}),
                           ("boundary", "private-sentinel"), ("field", "private-sentinel")))):
            with self.assertRaises(RUNNER["CheckFailure"]) as caught:
                validate(subprocess.CompletedProcess([], 2, json.dumps({**valid, **change})), {})
            self.assertEqual(caught.exception.boundary, "native-sample-report")
            self.assertNotIn("private-sentinel", json.dumps(vars(caught.exception)))

    def test_unreadable_child_output_is_infrastructure(self):
        with patch.object(subprocess, "run", side_effect=UnicodeDecodeError("utf8", b"\xff", 0, 1, "secret")):
            with self.assertRaises(RUNNER["CheckFailure"]) as caught:
                RUNNER["run"](["candidate"], self.work, allow_failure=True)
        self.assertEqual(caught.exception.classification, "infrastructure-failure")
        self.assertNotIn("secret", str(caught.exception))

    def test_signal_is_infrastructure_even_when_semantic_refusal_is_allowed(self):
        run = RUNNER["run"]
        with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], -9)):
            with self.assertRaises(RUNNER["CheckFailure"]) as error:
                run(["candidate"], self.work, allow_failure=True)
        self.assertEqual(error.exception.classification, "infrastructure-failure")
        self.assertEqual(error.exception.boundary, "command-signal")
        with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 1)):
            self.assertEqual(run(["candidate"], self.work, allow_failure=True).returncode, 1)


if __name__ == "__main__":
    unittest.main()
