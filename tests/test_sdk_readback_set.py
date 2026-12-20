"""Keep the six current runtime reports together at the live qualification boundary."""
import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
COVERAGE = runpy.run_path(str(ROOT / "scripts/proofs/sdk-operation-coverage.py"))
CURRENT_BINDING = "c9a53bdebb62e41b14781030a825fcd793a3309633ff7abb07bbc28f3c49f0a0"


class ReadbackSet(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        self.originals = {path.name: path.read_bytes() for path in
                          (ROOT / "docs/development").glob("sdk-*-readback.json")}
        self.assertEqual(len(self.originals), 6)

    def populate(self):
        for name, raw in sorted(self.originals.items()):
            data = json.loads(raw)
            binding = "node_modules/@noctium/sdk/dist/binding.js"
            data["clientSha256"][binding] = CURRENT_BINDING
            if name == "sdk-inspect-readback.json":
                ctor = self.directory / "sdk-constructor-readback.json"
                data["constructorReadbackSha256"] = hashlib.sha256(ctor.read_bytes()).hexdigest()
            (self.directory / name).write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")

    def test_history_and_empty_directory_are_offline_only(self):
        for name in [None, *self.originals]:
            if name:
                (self.directory / name).write_bytes(self.originals[name])
            COVERAGE["check_readbacks"](self.directory)
            with self.assertRaises(ValueError):
                COVERAGE["check_readbacks"](self.directory, live=True)

    def test_unreviewed_report_cannot_join_current_inventory(self):
        self.populate()
        unrelated = self.directory / "proof-profile.json"
        unrelated.write_text("{}")
        COVERAGE["check_readbacks"](self.directory, live=True)
        extra = self.directory / "sdk-spare-readback.json"
        extra.write_bytes((self.directory / "sdk-scalar-readback.json").read_bytes())
        for live in (False, True):
            with self.subTest(live=live), self.assertRaisesRegex(ValueError, "unexpected sdk-spare-readback"):
                COVERAGE["check_readbacks"](self.directory, live=live)

    def test_reject_each_omission_or_mixed_edition(self):
        self.populate()
        for live in (False, True):
            COVERAGE["check_readbacks"](self.directory, live=live)
            for name, original in self.originals.items():
                with self.subTest(live=live, name=name):
                    path = self.directory / name
                    current = path.read_bytes()
                    try:
                        path.unlink()
                        with self.assertRaises(ValueError):
                            COVERAGE["check_readbacks"](self.directory, live=live)
                        path.write_bytes(original)
                        with self.assertRaises(ValueError):
                            COVERAGE["check_readbacks"](self.directory, live=live)
                    finally:
                        path.write_bytes(current)


if __name__ == "__main__":
    unittest.main()
