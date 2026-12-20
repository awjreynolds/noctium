"""Test named SDK readback transformation and comparison in isolation."""

import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
NAMED = runpy.run_path(str(ROOT / "scripts/proofs/sdk_named_readback.py"))
INSPECT = ROOT / "docs/development/sdk-inspect-readback.json"
CONSTRUCTOR = ROOT / "docs/development/sdk-constructor-readback.json"


class NamedReadback(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.directory = Path(self.temp.name)
        self.retained = self.directory / "sdk-inspect-readback.json"
        self.constructor = self.directory / "sdk-constructor-readback.json"
        self.retained.write_bytes(INSPECT.read_bytes())
        self.constructor.write_bytes(CONSTRUCTOR.read_bytes())
        self.pin = hashlib.sha256(self.retained.read_bytes()).hexdigest()
        self.output = self.directory / "measured.json"

    def write_expected(self):
        self.output.write_bytes(NAMED["expected"](self.retained, self.pin))

    def test_client_replaces_only_the_pinned_binding(self):
        source = json.loads(INSPECT.read_bytes())["clientSha256"]
        updated = NAMED["client"](source)
        self.assertEqual(updated[NAMED["BINDING"]], NAMED["CURRENT"])
        self.assertEqual(len(updated), len(source))
        for name, digest in source.items():
            if name != NAMED["BINDING"]:
                self.assertEqual(updated[name], digest)
        source[NAMED["BINDING"]] = "0" * 64
        with self.assertRaisesRegex(ValueError, "predecessor SDK binding"):
            NAMED["client"](source)

    def test_expected_and_check_accept_changed_client_result(self):
        self.write_expected()
        NAMED["check"](self.output, self.retained, self.pin)
        measured = json.loads(self.output.read_bytes())
        self.assertEqual(measured["clientSha256"][NAMED["BINDING"]], NAMED["CURRENT"])
        constructor_expected = NAMED["expected"](
            self.constructor, NAMED["CONSTRUCTOR"])
        self.assertEqual(measured["constructorReadbackSha256"],
                         hashlib.sha256(constructor_expected).hexdigest())

    def test_check_rejects_stale_binding(self):
        self.write_expected()
        measured = json.loads(self.output.read_bytes())
        measured["clientSha256"][NAMED["BINDING"]] = NAMED["PREVIOUS"]
        self.output.write_text(json.dumps(measured, indent=2, sort_keys=True) + "\n")
        with self.assertRaisesRegex(ValueError, "unexpected named SDK readback"):
            NAMED["check"](self.output, self.retained, self.pin)

    def test_expected_rejects_wrong_constructor_linkage(self):
        report = json.loads(self.retained.read_bytes())
        report["constructorReadbackSha256"] = "0" * 64
        self.retained.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        tampered_pin = hashlib.sha256(self.retained.read_bytes()).hexdigest()
        with self.assertRaisesRegex(ValueError, "unexpected constructor reference"):
            NAMED["expected"](self.retained, tampered_pin)

    def test_check_rejects_changed_result_fields(self):
        self.write_expected()
        measured = json.loads(self.output.read_bytes())
        measured["resultsSha256"] = "0" * 64
        self.output.write_text(json.dumps(measured, indent=2, sort_keys=True) + "\n")
        with self.assertRaisesRegex(ValueError, "unexpected named SDK readback"):
            NAMED["check"](self.output, self.retained, self.pin)

    def test_expected_rejects_tampered_baseline(self):
        self.retained.write_bytes(self.retained.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "unexpected retained readback"):
            NAMED["expected"](self.retained, self.pin)

    def test_read_rejects_symlink(self):
        link = self.directory / "linked.json"
        link.symlink_to(self.retained)
        with self.assertRaisesRegex(ValueError, "regular readback"):
            NAMED["read"](link)
        self.write_expected()
        self.output.unlink()
        self.output.symlink_to(self.retained)
        with self.assertRaisesRegex(ValueError, "regular readback"):
            NAMED["check"](self.output, self.retained, self.pin)


if __name__ == "__main__":
    unittest.main()
