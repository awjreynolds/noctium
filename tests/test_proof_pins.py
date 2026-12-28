import hashlib
import json
from pathlib import Path
import runpy
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import claim_fixtures
import record_pins


class ProofPins(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.directory = self.root / "tests/fixtures/claim-manifests"
        for name in ("tests/fixtures/claim-manifests/deployment.json", "scripts/record-pins/private-claim.json",
                     "runtime/include/noctium_native.h"):
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, self.root / name)

        historical = runpy.run_path(str(ROOT / "tests/pending_inputs.py"))["historical_input"]
        manifest = historical("tests/fixtures/claim-manifests/deployment.json")
        if manifest:
            with self.assertRaisesRegex(ValueError, "^deployment ABI header mismatch$"):
                claim_fixtures.write(self.root)
            row, = [item for item in manifest["entries"] if item["role"] == "abi"]
            self.assertEqual(row["name"], "abi.schema.json")
            header = self.root / "runtime/include/noctium_native.h"
            row.update(claim_fixtures.entry(header.name, header.read_bytes()))
            path = self.directory / "deployment.json"
            path.write_text(json.dumps(manifest))
            pins = self.root / "scripts/record-pins/private-claim.json"
            values = json.loads(pins.read_bytes())
            values["nativeManifest"] = hashlib.sha256(path.read_bytes()).hexdigest()
            pins.write_text(json.dumps(values))

    def test_fixture_preserves_the_authenticated_deployment_header(self):
        claim_fixtures.write(self.root)
        manifest = json.loads((self.directory / "deployment.json").read_bytes())
        header = self.root / "runtime/include/noctium_native.h"
        row, = [item for item in manifest["entries"] if item["role"] == "abi"]
        self.assertEqual(row, dict(name=header.name, path="schema/" + header.name, role="abi",
                                   size=header.stat().st_size, sha256=hashlib.sha256(header.read_bytes()).hexdigest()))
        self.assertEqual((self.directory / "fixture.json").read_bytes(),
                         (json.dumps(manifest, sort_keys=True, separators=(",", ":")) + "\n").encode())
        self.assertEqual((self.directory / "abi.schema.json").read_bytes(),
                         (json.dumps(dict(abiVersion=1, profile=manifest["profile"]), indent=2) + "\n").encode())
        record_pins.save("claim-fixtures", record_pins.digests("claim-fixtures", self.root), self.root)
        self.assertEqual(record_pins.digests("claim-fixtures", self.root),
                         record_pins.load("claim-fixtures", record_pins.OWNERS["claim-fixtures"], self.root))

    def test_claim_fixture_refuses_changed_header_and_crossed_roles(self):
        header = self.root / "runtime/include/noctium_native.h"
        original = header.read_bytes()
        header.write_bytes(original[:-1] + bytes([original[-1] ^ 1]))
        with self.assertRaisesRegex(ValueError, "ABI header mismatch"):
            claim_fixtures.write(self.root)
        header.write_bytes(original)
        path = self.directory / "deployment.json"
        pins = self.root / "scripts/record-pins/private-claim.json"
        manifest = json.loads(path.read_bytes())
        row, = [e for e in manifest["entries"] if e["role"] == "abi"]
        schema = (json.dumps(dict(abiVersion=1, profile=manifest["profile"]), indent=2) + "\n").encode()
        for edit in ({"name": "other.h"}, {"path": "schema/other.h"}, {"role": "source"},
                     {"size": len(original) + 1}, claim_fixtures.entry("abi.schema.json", schema)):
            with self.subTest(edit=edit):
                before = row.copy()
                row.update(edit)
                path.write_text(json.dumps(manifest))
                values = json.loads(pins.read_bytes())
                values["nativeManifest"] = hashlib.sha256(path.read_bytes()).hexdigest()
                pins.write_text(json.dumps(values))
                with self.assertRaisesRegex(ValueError, "^deployment ABI header mismatch$"):
                    claim_fixtures.write(self.root)
                self.assertFalse((self.directory / "fixture.json").exists())
                self.assertFalse((self.directory / "abi.schema.json").exists())
                row.update(before)

    def test_changed_deployment_with_old_pin(self):
        path = self.directory / "deployment.json"
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "unverified deployment"):
            claim_fixtures.write(self.root)

    def test_sample_swap_during_corpus_replay(self):
        import runpy
        from unittest.mock import patch
        producer = runpy.run_path(str(ROOT / "scripts/proofs/produce-sdk-deployment.py"))
        corpus = producer["CORPUS"]
        with patch.dict(corpus["SAMPLE"], report=lambda *args: {"checked": True}), \
                patch.dict(corpus, report=lambda *args: {"sampleReportSha256": "0" * 64}):
            with self.assertRaisesRegex(ValueError, "sample changed"):
                producer["produce"](None, None, None, None, None, self.root)
        self.assertFalse((self.root / "corpus.json").exists())

    def test_review_pin_edit_without_review_stops_with_diff(self):
        import os
        import runpy
        from contextlib import redirect_stderr
        from io import StringIO
        from unittest.mock import patch
        review = runpy.run_path(str(ROOT / "scripts/proofs/pin_review.py"))
        path = self.root / "source"
        pin = self.root / "checker"
        path.write_text("before")
        old = review["digest"](path.read_bytes())
        pin.write_text(old)
        rows = [("R6-i", "source", old, "checker")]
        with patch.dict(os.environ, NOCTIUM_PIN_REVIEW=str(self.root / "review")), redirect_stderr(StringIO()) as log:
            review["check_sources"]("R6-i", rows, self.root)
            path.write_text("after")
            new = review["digest"](path.read_bytes())
            pin.write_text(new)
            with self.assertRaises(SystemExit) as stop:
                review["check_sources"]("R6-i", rows, self.root)
            self.assertEqual(stop.exception.code, 78)
            for text in ("REVIEW", "-" + old, "+" + new):
                self.assertIn(text, log.getvalue())
            self.assertEqual(pin.read_text(), new)

    def test_changed_root_list_stops_before_export(self):
        import os
        import runpy
        from contextlib import redirect_stderr
        from io import StringIO
        from unittest.mock import patch
        checker = runpy.run_path(str(ROOT / "scripts/proofs/check-observer-export.py"))
        candidate = self.root / "report.json"
        candidate.write_bytes(b'{"evidence":[]}')
        with patch.dict(os.environ, NOCTIUM_PIN_REVIEW=str(self.root / "review")), redirect_stderr(StringIO()) as log, \
                patch("subprocess.run", return_value=type("Diff", (), {"stdout": "source diff", "stderr": ""})()) as calls:
            with self.assertRaises(SystemExit) as stop:
                checker["audit_report"](self.root, "exporter", module="module", stem="test",
                                        report_pin=checker["REPORT"], model_pin=checker["MODEL"], proofs_pin=checker["PROOFS"])
            self.assertEqual(stop.exception.code, 78)
            self.assertEqual([c.args[0][:2] for c in calls.call_args_list], [["git", "diff"]])
            for text in (checker["REPORT"], hashlib.sha256(candidate.read_bytes()).hexdigest(), "source diff"):
                self.assertIn(text, log.getvalue())

    def test_compiler_product_drift_lists_all_affected_files(self):
        import os
        import runpy
        from contextlib import redirect_stderr
        from io import StringIO
        from unittest.mock import patch
        review = runpy.run_path(str(ROOT / "scripts/proofs/pin_review.py"))
        old = review["digest"](b"old")
        (self.root / "checker").write_text(old)
        case = {"source": "source", "pins": {name: {"sha256": old, "holders": ["checker"]}
                                              for name in ("plan", "noctium.json")}}
        for name in case["pins"]:
            (self.root / name).write_bytes(b"old")
        base = self.root / "approved" / self.root.name
        base.mkdir(parents=True)
        for name in case["pins"]:
            (base / name).write_bytes(b"old")
        with patch.dict(os.environ, NOCTIUM_PIN_REVIEW=str(self.root / "review"),
                        NOCTIUM_REVIEW_BASE=str(base.parent)), redirect_stderr(StringIO()) as log:
            self.assertFalse(review["check_emission"](self.root, case, self.root))
            for name in case["pins"]:
                (self.root / name).write_text(name)
            self.assertTrue(review["check_emission"](self.root, case, self.root))
            for name in case["pins"]:
                self.assertIn("new " + review["digest"](name.encode()), log.getvalue())
                self.assertIn("-old\n+" + name, log.getvalue())
            self.assertEqual((self.root / "checker").read_text(), old)

    def test_registration_producer_joins_the_same_run_and_both_artifact_maps(self):
        import runpy
        from unittest.mock import patch
        writer = runpy.run_path(str(ROOT / "scripts/proofs/write-sdk-readbacks.py"))
        coverage = writer["COVERAGE"]
        scalar, pair = coverage["REGISTRATION"], coverage["PAIR_REGISTRATION"]
        identity = {"commit": "1" * 40, "compilerDigest": "2" * 64,
                    "targetProfile": writer["NAMED"]["target_profile"](ROOT)}
        documents = {}
        for kind, checker in (("pair", pair), ("scalar", scalar)):
            path = self.root / f"{kind}-registration/replay.json"
            path.parent.mkdir()
            documents[kind] = json.loads((ROOT / checker["REPLAY_RECEIPT"]).read_bytes()) | identity
            documents[kind]["proofReportSha256"] = checker["REPORT"]
            if kind == "pair":
                documents[kind]["registrySha256"] = checker["SDK"]["registry_pin"]
            path.write_bytes(writer["NAMED"]["render"](documents[kind]))
        maps = {k: v["artifactSha256"] for k, v in documents["pair"]["operations"].items()}
        with patch.dict(writer["NAMED"], committed_identity=lambda _: identity), \
                patch.dict(scalar["SDK"], emitted_operation=lambda *_: (0, documents["scalar"]["artifactSha256"])), \
                patch.dict(pair, artifact_snapshot=lambda _: maps):
            self.assertEqual(len(writer["registrations"](self.root)), 2)
            for kind, field, reason in (
                ("scalar", "proofReportSha256", "selected evidence"),
                ("pair", "proofReportSha256", "selected artifacts"),
                ("pair", "registrySha256", "selected artifacts"),
            ):
                with self.subTest(kind=kind, field=field):
                    path = self.root / f"{kind}-registration/replay.json"
                    path.write_bytes(writer["NAMED"]["render"](documents[kind] | {field: "0" * 64}))
                    with self.assertRaisesRegex(ValueError, reason):
                        writer["registrations"](self.root)
                    path.write_bytes(writer["NAMED"]["render"](documents[kind]))
            path = self.root / "pair-registration/replay.json"
            path.write_bytes(writer["NAMED"]["render"](documents["pair"] | {"commit": "3" * 40}))
            with self.assertRaisesRegex(ValueError, "another run"):
                writer["registrations"](self.root)
            path.write_bytes(writer["NAMED"]["render"](documents["pair"]))
            maps[next(iter(maps))] = {}
            with self.assertRaisesRegex(ValueError, "selected artifacts"):
                writer["registrations"](self.root)

    def test_wrong_step_cannot_write_a_pin_even_when_the_owner_runs(self):
        import os
        from unittest.mock import patch
        with patch.dict(os.environ, NOCTIUM_RECORD_STEP="R6-i"):
            with self.assertRaisesRegex(ValueError, "wrong writer"):
                record_pins.save("elaboration", {"a": "a" * 64}, self.root)
        self.assertFalse((self.root / "scripts/record-pins/elaboration.json").exists())

    def test_external_model_is_not_its_own_approval(self):
        import os
        import subprocess
        model = self.root / "model"
        model.write_bytes(b"new model")
        env = dict(os.environ, NOCTIUM_PIN_REVIEW=str(self.root / "review"), BOUNDED_OPERATION_SHA256="0" * 64)
        cmd = [sys.executable, "-B", str(ROOT / "scripts/proofs/pin_review.py"), "model",
               "BOUNDED_OPERATION_SHA256", str(model)]
        result = subprocess.run(cmd, env=env, capture_output=True, text=True)
        self.assertEqual(result.returncode, 78)
        self.assertIn("old " + "0" * 64, result.stderr)
        actual = hashlib.sha256(model.read_bytes()).hexdigest()
        self.assertIn("new " + actual, result.stderr)
        self.assertEqual(subprocess.run(cmd, env=env | {"BOUNDED_OPERATION_SHA256": actual}).returncode, 0)

    def test_source_review_prepares_a_patch_without_applying_changes(self):
        import os
        import runpy
        import subprocess
        from contextlib import redirect_stderr
        from io import StringIO
        from unittest.mock import patch
        review = runpy.run_path(str(ROOT / "scripts/proofs/pin_review.py"))
        subject = self.root / "proof.lean"
        subject.write_bytes(b"new declaration")
        old = review["digest"](b"old declaration")
        holder = self.root / "checker.py"
        holder.write_text(f'PIN = "{old}"\n')
        catalog = self.root / "scripts/proofs/reviewed-inputs.json"
        catalog.parent.mkdir(exist_ok=True)
        rows = [["R6-i", subject.name, old, holder.name]]
        catalog.write_text(json.dumps(rows) + "\n")
        directory = self.root / "review"
        with patch.dict(os.environ, NOCTIUM_PIN_REVIEW=str(directory)), redirect_stderr(StringIO()):
            with self.assertRaises(SystemExit) as stop:
                review["check_sources"]("R6-i", rows, self.root)
        self.assertEqual(stop.exception.code, 78)
        proposal = directory / "proposed.patch"
        self.assertEqual(proposal.read_text().count(review["digest"](subject.read_bytes())), 2)
        subprocess.run(["git", "apply", "--check", proposal], cwd=self.root, check=True)
        self.assertIn(old, holder.read_text())
        self.assertIn(old, catalog.read_text())

    def test_negative_controls_keep_their_original_refusals(self):
        import subprocess
        shell = (ROOT / "scripts/proofs/replay-sdk-scalar.sh").read_text()
        patterns = runpy.run_path(str(ROOT / "scripts/list-unrun-tests.py"))["named_patterns"]
        self.assertNotIn("tests/*", patterns([("", shell)]))
        command = "check() {" + shell.split("check() {", 1)[1].split("\n}", 1)[0] + "\n}"
        probe = self.root / "tests"
        for file in (probe / "control.py", self.root / "production.py"):
            file.write_text('import os\nprint(os.getenv("NOCTIUM_PIN_REVIEW", "ordinary refusal"))\n')
        result = subprocess.run(["bash", "-ec", command + """
first_pass=false
export NOCTIUM_PIN_REVIEW=review
check python3 -B tests/control.py
check python3 -B production.py
"""], cwd=self.root, check=True, capture_output=True, text=True)
        self.assertEqual(result.stdout.splitlines(), ["ordinary refusal", "review"])


if __name__ == "__main__":
    unittest.main()
