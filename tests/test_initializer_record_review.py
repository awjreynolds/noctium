import contextlib
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from code_rules.run_records import relabelled_hits


class InitializerRecordReview(unittest.TestCase):
    def test_initializer_addresses_never_authorize_a_new_record(self):
        path = "docs/development/sdk-initializer-deployment.json"
        other = "docs/development/other-initializer.json"
        table = "scripts/code_rules/reviewed-records.json"
        current = (ROOT / path).read_bytes()
        sample = json.loads(current)
        cases = sample["taggedDeployActions"]["cases"]
        old = current.replace(sample["registrySha256"].encode(), b"0" * 64)
        self.assertNotEqual(old, current)
        changed = current.replace(cases[0]["contractAddress"].encode(), b"0" * 64, 1)
        cases.append({**cases[0], "contractAddress": "1" * 64})
        added = json.dumps(sample).encode()
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def git(*args):
                subprocess.run(["git", "-c", "user.name=a", "-c", "user.email=a@example.invalid",
                                *args], cwd=root, check=True, capture_output=True)

            def hits():
                with contextlib.redirect_stdout(io.StringIO()):
                    return {hit.path for hit in relabelled_hits(root, "main")}

            git("init", "-b", "main")
            (root / path).parent.mkdir(parents=True)
            for name in (path, other):
                (root / name).write_bytes(old)
            git("add", ".")
            git("commit", "-m", "base")
            row = {"base": hashlib.sha256(old).hexdigest(), "new": hashlib.sha256(current).hexdigest()}
            (root / table).parent.mkdir(parents=True)
            (root / table).write_text(json.dumps({path: row, other: row}))
            (root / path).write_bytes(current)
            self.assertEqual(hits(), set())
            (root / other).write_bytes(current)
            self.assertEqual(hits(), {other})
            (root / other).write_bytes(old)
            for stage in ("before merge", "after merge"):
                if stage == "after merge":
                    git("commit", "-am", "approved report")
                for fault, data in (("changed address", changed), ("added address", added),
                                    ("extra byte", current + b" ")):
                    with self.subTest(stage=stage, fault=fault):
                        (root / path).write_bytes(data)
                        self.assertEqual(hits(), {path})
                (root / path).write_bytes(current)
                self.assertEqual(hits(), set())


if __name__ == "__main__":
    unittest.main()
