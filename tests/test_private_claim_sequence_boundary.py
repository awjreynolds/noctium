"""Check rejected candidate and infrastructure classifications without native tools."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import runpy
import subprocess
import sys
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

    def refused(self, boundary, check, *arguments):
        with self.assertRaises(RUNNER["CheckFailure"]) as caught:
            check(*arguments)
        self.assertEqual(caught.exception.classification, "infrastructure-failure")
        self.assertEqual(caught.exception.boundary, boundary)

    def program(self, version, extra=""):
        tool = self.write("zkir", f"#!/bin/sh\n{extra}echo 'midnight-zkir {version}'\n")
        tool.chmod(0o755)
        return tool

    def test_only_the_published_native_program_is_accepted(self):
        published = RUNNER["published_program"].__globals__
        pins = published["RELEASES"]["compactc"]["programs"][published["release_platform"]()]
        good = self.program("4.0.0-rc.2")
        pin = RUNNER["digest"](good)
        with patch.dict(pins, {"zkir-v4": f"sha256:{pin}"}):
            self.assertEqual(RUNNER["verify_native"](good), pin)
            marker = self.work / "ran"
            other = self.program("4.0.0-rc.2", f"touch '{marker}'\n")
            self.refused("native-zkir-pin", RUNNER["verify_native"], other)
            self.assertFalse(marker.exists())
            self.refused("native-zkir-pin", RUNNER["verify_native"], self.work / "absent")
        self.refused("native-zkir-pin", RUNNER["verify_native"], self.program("4.0.0-rc.2"))
        old = self.program("4.0.0-rc.1")
        with patch.dict(pins, {"zkir-v4": f"sha256:{RUNNER['digest'](old)}"}):
            self.refused("native-zkir-pin", RUNNER["verify_native"], old)

    def test_only_the_files_of_the_published_package_are_accepted(self):
        package = self.work / "package"
        (package / "snippets").mkdir(parents=True)
        files = {"package.json": '{"version": "4.0.0-rc.2"}', "module.js": "a", "module.wasm": "b",
                 "snippets/inline.js": "c"}
        for name, text in files.items():
            (package / name).write_text(text)
        verify, pin = RUNNER["verify_package"], RUNNER["package_digest"](package)
        verify(package, pin, "official-checker-pin")
        for name, text in files.items():
            with self.subTest(changed=name):
                for changed in (text + " ", text[:-1] + "?"):
                    (package / name).write_text(changed)
                    self.refused("official-checker-pin", verify, package, pin, "official-checker-pin")
                (package / name).unlink()
                self.refused("official-checker-pin", verify, package, pin, "official-checker-pin")
                (package / name).write_text(text)
        verify(package, pin, "official-checker-pin")
        moved = (package / "snippets/inline.js").rename(package / "inline.js")
        self.refused("official-checker-pin", verify, package, pin, "official-checker-pin")
        moved.rename(package / "snippets/inline.js")
        verify(package, pin, "official-checker-pin")
        (package / "added.js").write_text("d")
        self.refused("official-checker-pin", verify, package, pin, "official-checker-pin")
        self.refused("official-checker-pin", verify, self.work / "none", pin, "official-checker-pin")

    def test_the_checker_must_report_the_published_module(self):
        self.write("other.wasm", "other")
        with patch.dict(RUNNER["main"].__globals__, {"CHECKER": self.work}):
            expected = RUNNER["expected_sample"](self.call, self.call)
        self.assertEqual(expected["nativeChecker"]["wasmSha256"], RUNNER["CHECKER_WASM"])
        other = {**expected, "nativeChecker": {**expected["nativeChecker"], "wasmSha256": "0" * 64}}
        for report in (expected, other):
            sample = subprocess.CompletedProcess([], 0, json.dumps(report))
            if report is expected:
                self.assertEqual(RUNNER["check_sample"](sample, expected), expected)
            else:
                self.refused("native-sample-report", RUNNER["check_sample"], sample, expected)

    def test_the_command_refuses_each_unpublished_input(self):
        package = self.work / "package"
        package.mkdir()
        (package / "module.js").write_text("a")
        pin = RUNNER["package_digest"](package)
        tool = str(self.program("4.0.0-rc.2"))
        command = ["check", "--lake-cache-root", str(ROOT), "--noctium", tool, "--native-zkir", tool]
        accepted = {"CHECKER": package, "LEDGER": package}
        for boundary, pins in (("official-checker-pin", {}), ("ledger-package-pin", {"CHECKER_FILES": pin}),
                               ("native-zkir-pin", {"CHECKER_FILES": pin, "LEDGER_FILES": pin})):
            with (self.subTest(boundary=boundary), patch.object(sys, "argv", command),
                  patch.dict(RUNNER["main"].__globals__, {**accepted, **pins}),
                  redirect_stdout(StringIO()) as output):
                self.assertEqual(RUNNER["main"](), 1)
                report = json.loads(output.getvalue())
                self.assertEqual(report["firstDivergence"]["boundary"], boundary)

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
        for (code, output), reason in zip([(1, raw), (2, raw), (0, "null"), (0, "[]"), (0, "{"),
                             (0, '{"status":"passed",' + raw[1:]),
                             (0, raw.replace("true", "1", 1)), (0, raw.replace("true", "false", 1)),
                             (0, json.dumps({**expected, "replay": {"unexpected": "private-sentinel"}}))],
                                         ("exit-code", "failure-status", "report-object", "report-object", "json",
                                          "duplicate-field", "nativeChecker", "nativeChecker", "replay"), strict=True):
            with self.assertRaises(RUNNER["CheckFailure"]) as caught:
                validate(subprocess.CompletedProcess([], code, output), expected)
            self.assertEqual(caught.exception.boundary, "native-sample-report")
            self.assertEqual(caught.exception.field, reason)
            self.assertNotIn("private-sentinel", json.dumps(vars(caught.exception)))

    def test_public_failure_fields_are_closed(self):
        validate = RUNNER["check_sample"]
        detail = {"boundary": "impact-state-layout", "step": 3, "field": "state-schema"}
        valid = {"status": "failed", "classification": "candidate-difference", "firstDivergence": detail}
        with self.assertRaises(RUNNER["CheckFailure"]) as caught:
            validate(subprocess.CompletedProcess([], 2, json.dumps(valid)), {})
        self.assertEqual((caught.exception.boundary, caught.exception.step), ("impact-state-layout", 3))
        for change, reason in zip(({"classification": "private-sentinel"}, {"extra": "private-sentinel"},
                       *({"firstDivergence": {**detail, k: v}} for k, v in (
                           ("step", True), ("step", -1), ("field", {"private-sentinel": 1}),
                           ("boundary", "private-sentinel"), ("field", "private-sentinel")))),
                                  ("classification", "failure-fields", "step", "step", "field", "boundary", "field"), strict=True):
            with self.assertRaises(RUNNER["CheckFailure"]) as caught:
                validate(subprocess.CompletedProcess([], 2, json.dumps({**valid, **change})), {})
            self.assertEqual(caught.exception.boundary, "native-sample-report")
            self.assertEqual(caught.exception.field, reason)
            self.assertNotIn("private-sentinel", json.dumps(vars(caught.exception)))

    def test_unreadable_child_output_is_infrastructure(self):
        with patch.object(subprocess, "run", side_effect=UnicodeDecodeError("utf8", b"\xff", 0, 1, "secret")):
            with self.assertRaises(RUNNER["CheckFailure"]) as caught:
                RUNNER["run"](["candidate"], self.work, allow_failure=True)
        self.assertEqual(caught.exception.classification, "infrastructure-failure")
        self.assertEqual(caught.exception.boundary, "command-start-or-timeout")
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
