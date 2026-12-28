import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import review_scalar_records as review


class ScalarRecordReview(unittest.TestCase):
    def test_each_review_binds_this_attempt_and_every_byte(self):
        request = dict(step="R8-write", session="current", run="R8-write.test", revision="a" * 40,
                       previous={"edition": "b" * 64}, proposed={"edition": "c" * 64}, proof="d" * 64)
        approval = dict(request, decision="approved", reviewer="reader")
        review.approved(request, approval)
        for key in approval:
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "exact current scalar records"):
                review.approved(request, {**approval, key: ""})
        with self.assertRaisesRegex(ValueError, "duplicate field"):
            review.parse(b'{"reviewer":"a","reviewer":"b"}')

    def test_current_rebuild_and_edition_have_separate_writers(self):
        graph = json.loads((ROOT / "scripts/evidence-graph.json").read_bytes())
        driver = (ROOT / "scripts/evidence-steps.sh").read_text()
        self.assertIn("R8-write", graph["R8"]["after"])
        self.assertTrue({"R6-i-first-pass", "R6-a", "R6-f", "R8-rebuild"} <= set(graph["R8-write"]["after"]))
        for step, owner in (("R8-rebuild", "sdk-rebuild"), ("R8-write", "sdk-edition")):
            node = graph[step]
            self.assertIs(node["exclusive"], True)
            self.assertIs(node["review"], True)
            self.assertEqual(set(node["outputs"]), {*review.records.OWNERS[owner], f"scripts/record-pins/{owner}.json"})
            body = driver.split(f"  {step})\n")[1].split(";;")[0]
            self.assertLess(body.index("scripts/review_scalar_records.py"), body.index("record_pins write " + owner))
            self.assertIn(f'cmp "$work/approved-pins.json" "scripts/record-pins/{owner}.json"', body)
        self.assertIn('NOCTIUM_SCALAR_EDITION="$work/edition" bash "$P/replay-sdk-scalar.sh" "$work/report"',
                      driver.split("  R8-write)\n")[1].split(";;")[0])
        self.assertNotIn("NOCTIUM_SCALAR_EDITION=", driver.split("  R8)\n")[1].split(";;")[0])
        self.assertEqual(review.DEPLOYED["REBUILD"], "docs/development/sdk-module-rebuild-current.json")
        self.assertNotIn("docs/development/sdk-module-rebuild-2026-12-18.json", graph["R8-rebuild"]["outputs"])

    def test_pending_rebuild_is_no_identity(self):
        identity = review.DEPLOYED["identity"]
        inputs = {review.DEPLOYED[name]: b"{}" for name in ("TARGET", "BUNDLE", "REBUILD")}
        inputs[review.DEPLOYED["REBUILD"]] = b'{"status":"pending","writer":"R8-rebuild"}'
        with patch.dict(identity.__globals__, read_inputs=lambda root: inputs):
            with self.assertRaisesRegex(ValueError, "missing current rebuild"):
                identity({}, {}, "")

    def test_scalar_approval_is_rechecked_under_the_commit_lock(self):
        accept = (ROOT / "scripts/refresh-evidence.py").read_text().split("def accept(")[1].split("def execute(")[0]
        self.assertIn('if name in ("R8-rebuild", "R8-write"):', accept)
        self.assertLess(accept.index('scalar["verify_result"](name, work, start_head, allowed)'), accept.index('git("commit"'))
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            raw = b'{"v":1}\n'
            pins = json.dumps({"record": review.evidence.digest(raw)}, indent=2).encode()
            files = {"record": raw, "pins": pins}
            request = {"proof": "proof", "revision": "head", "session": "fresh"}
            decision = dict(request, decision="approved", reviewer="reader")
            path = work / "approval.json"
            for name, data in files.items():
                (work / name).write_bytes(data)
            with patch.object(review, "ROOT", work), patch.object(review, "proposal", return_value=(request, {}, files)):
                for step in ("R8-rebuild", "R8-write"):
                    def check():
                        review.verify_result(step, work, "head", list(files))

                    with self.assertRaisesRegex(ValueError, "missing regular file"):
                        check()
                    path.write_text(json.dumps(decision))
                    check()
                    for field in ("proof", "session", "revision"):
                        path.write_text(json.dumps({**decision, field: "stale"}))
                        with self.assertRaisesRegex(ValueError, "exact current"):
                            check()
                    path.write_text(json.dumps(decision))
                    (work / "pins").write_bytes(pins.replace(b"  ", b"    "))
                    with self.assertRaisesRegex(ValueError, "changed before commit"):
                        check()
                    changed = raw + b" "
                    (work / "record").write_bytes(changed)
                    (work / "pins").write_text(json.dumps({"record": review.evidence.digest(changed)}, indent=2))
                    with self.assertRaisesRegex(ValueError, "changed before commit"):
                        check()
                    (work / "record").write_bytes(raw)
                    (work / "pins").write_bytes(pins)
                    check()
                    path.unlink()


if __name__ == "__main__":
    unittest.main()
