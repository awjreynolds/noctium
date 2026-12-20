"""Check the two-operation replay receipt and its failure boundaries."""
from copy import deepcopy
import json
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-pair-registration.py"))
REPLAY = CHECKER["replay"]
CHECK_RECEIPT = CHECKER["check_replay_receipt"]
RETAINED = (ROOT / CHECKER["REPLAY_RECEIPT"]).read_bytes()
RECEIPT = json.loads(RETAINED)
ARTIFACTS = {op: subject["artifactSha256"] for op, subject in RECEIPT["operations"].items()}
PROOF_REPORT = (ROOT / CHECKER["RETAINED"]).read_bytes()
SOURCE_REPORT = (ROOT / CHECKER["PAIR_SOURCE"]["RETAINED"]).read_bytes()


class PairRegistrationTest(unittest.TestCase):
    def test_retained_evidence(self):
        CHECKER["check_inputs"](ROOT)
        self.assertEqual(CHECK_RECEIPT(ROOT, ARTIFACTS), RECEIPT)
        self.assertEqual([row["declaration"] for row in json.loads(PROOF_REPORT)["evidence"]], [
            "Noctium.SDKPairRegistration.preservation",
            "Noctium.SDKPairRegistration.witness_preservation",
            "Noctium.SDKPairRegistration.arguments_preservation",
        ])

    def test_receipt_requires_both_complete_artifact_maps(self):
        witness, arguments = CHECKER["OPERATIONS"]
        witness_artifacts = ARTIFACTS[witness]
        crossed = {witness: ARTIFACTS[arguments], arguments: ARTIFACTS[witness]}
        incomplete = {witness: {name: pin for name, pin in witness_artifacts.items() if name != "noctium.json"},
                      arguments: ARTIFACTS[arguments]}
        for submitted in ({witness: witness_artifacts}, crossed, incomplete):
            with self.subTest(submitted=submitted), self.assertRaisesRegex(ValueError, "selected artifacts"):
                CHECK_RECEIPT(ROOT, submitted)

    def test_receipt_requires_pinned_regular_file(self):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            path = root / CHECKER["REPLAY_RECEIPT"]
            path.parent.mkdir(parents=True)
            (root / CHECKER["RETAINED"]).write_bytes(PROOF_REPORT)
            with self.assertRaisesRegex(ValueError, "missing regular file"):
                CHECK_RECEIPT(root, ARTIFACTS)
            path.symlink_to(ROOT / CHECKER["REPLAY_RECEIPT"])
            with self.assertRaisesRegex(ValueError, "missing regular file"):
                CHECK_RECEIPT(root, ARTIFACTS)
            path.unlink()
            path.write_bytes(RETAINED + b" \n")
            with self.assertRaisesRegex(ValueError, "unexpected pair registration replay receipt"):
                CHECK_RECEIPT(root, ARTIFACTS)

    def test_snapshot_reads_both_claim_bindings_and_rejects_symlinks(self):
        digest = CHECKER["digest"]
        with TemporaryDirectory() as temporary:
            directory = Path(temporary)
            for name in set().union(*ARTIFACTS.values()):
                path = directory / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(name.encode())
            snapshot = CHECKER["artifact_snapshot"](directory)
            self.assertEqual(snapshot, {op: {name: digest(name.encode()) for name in files}
                                        for op, files in ARTIFACTS.items()})
            binding = directory / f"bindings/typescript/{CHECKER['OPERATIONS'][1]}.ts"
            binding.unlink()
            binding.symlink_to(directory / "noctium.json")
            with self.assertRaisesRegex(ValueError, "symlink_pair_registration_artifact_path"):
                CHECKER["artifact_snapshot"](directory)

    def exercise_replay(self, *, failed_step=None, drift=None):
        with TemporaryDirectory() as temporary:
            directory = Path(temporary).resolve() / "pair-registration"
            directory.mkdir()
            receipt = directory / CHECKER["REPLAY_FILENAME"]
            events = []

            def validate(root):
                self.assertEqual(root, ROOT)
                events.append("inputs")
                if drift == "source" and events.count("inputs") == 2:
                    raise ValueError("changed source after audit")

            def snapshot(artifacts):
                self.assertEqual(artifacts, directory)
                events.append("snapshot")
                result = deepcopy(ARTIFACTS)
                if drift == "initial artifact" or (drift == "artifact" and events.count("snapshot") == 2):
                    result[CHECKER["OPERATIONS"][1]]["noctium.json"] = "0" * 64
                return result

            def launch(command, *, cwd, check, stdout):
                self.assertEqual(cwd, ROOT)
                self.assertTrue(check)
                if "-o" in command:
                    step = "compile"
                    self.assertEqual(command[-2:], [directory.parent / "imports" / Path(CHECKER["SOURCE"])
                                                    .with_suffix(".olean"), CHECKER["SOURCE"]])
                elif "--run" in command:
                    step = "driver"
                    self.assertEqual(command[-2:], [CHECKER["DRIVER"], directory])
                else:
                    step = "syntax"
                    self.assertEqual(command[-1], CHECKER["PAIR_SOURCE"]["DRIVER"])
                events.append(step)
                if step == failed_step:
                    if step == "compile":
                        raise subprocess.CalledProcessError(1, command)
                    return subprocess.CompletedProcess(command, 0, b"crossed output")
                if step == "compile":
                    stdout.write(PROOF_REPORT)
                    return subprocess.CompletedProcess(command, 0)
                output = SOURCE_REPORT if step == "syntax" else CHECKER["DIAGNOSTIC"]
                return subprocess.CompletedProcess(command, 0, output)

            def audit(work, exporter, **pins):
                self.assertEqual((work, exporter), (directory, "/mock/leanexport"))
                self.assertEqual(pins, {"module": "proofs.SDKPairRegistration", "stem": "pair-registration",
                                        "report_pin": CHECKER["REPORT"], "model_pin": CHECKER["MODEL"],
                                        "proofs_pin": CHECKER["PROOFS"]})
                self.assertEqual((work / "report.json").read_bytes(), PROOF_REPORT)
                self.assertFalse(receipt.exists())
                events.append("audit")
                if failed_step == "audit":
                    raise ValueError("proof audit rejected")
                if drift == "report":
                    (work / "report.json").write_bytes(PROOF_REPORT + b"changed\n")

            with patch.dict(REPLAY.__globals__, {"check_inputs": validate, "artifact_snapshot": snapshot}), \
                    patch.dict(CHECKER["VERIFY"], {"audit_report": audit}), \
                    patch.object(subprocess, "run", side_effect=launch):
                if failed_step or drift:
                    error = subprocess.CalledProcessError if failed_step == "compile" else ValueError
                    with self.assertRaises(error):
                        REPLAY(directory, directory, "/mock/leanexport")
                    self.assertFalse(receipt.exists())
                else:
                    REPLAY(directory, directory, "/mock/leanexport")
                    self.assertEqual(receipt.read_bytes(), RETAINED)
        return events

    def test_success_emits_exact_receipt_after_audit(self):
        self.assertEqual(self.exercise_replay(),
                         ["inputs", "snapshot", "compile", "syntax", "driver", "audit", "inputs", "snapshot"])

    def test_failed_checks_emit_no_receipt(self):
        for step in ("compile", "syntax", "driver", "audit"):
            with self.subTest(step=step):
                events = self.exercise_replay(failed_step=step)
                self.assertEqual(events[-1], step)
        for drift in ("source", "artifact", "report"):
            with self.subTest(drift=drift):
                self.exercise_replay(drift=drift)
        self.assertEqual(self.exercise_replay(drift="initial artifact"), ["inputs", "snapshot"])


if __name__ == "__main__":
    unittest.main()
