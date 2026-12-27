import hashlib
import runpy
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
VERIFY = runpy.run_path(str(ROOT / "scripts/proofs/verify-proof-profile.py"))


class ProfileRefusals(unittest.TestCase):
    def test_canonical_profile(self):
        verify = VERIFY["verify"]
        operation = "PrivateClaim.claim"
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=scratch) as temporary:
            directory = Path(temporary)
            for name, data in (("proof-profile.json", b'{"operation":"PrivateClaim.claim","profile":{"name":"test","sha256":"'
                                + hashlib.sha256(b"target").hexdigest().encode() + b'"},"roles":[]}'),
                               ("proof-profile.md", b"markdown"), ("profiles/test-target.json", b"target")):
                path = directory / name
                path.parent.mkdir(exist_ok=True)
                path.write_bytes(data)
            raw = (directory / "proof-profile.json").read_bytes()
            pins = (hashlib.sha256(raw).hexdigest(), hashlib.sha256(b"markdown").hexdigest())
            with patch.dict(VERIFY["PINS"], {operation: pins, "other": pins}), patch.dict(
                    VERIFY["RENDER"], render_json=lambda report: raw.decode(), render_markdown=lambda report: "markdown"):
                self.assertEqual(verify(operation, directory, directory)["operation"], operation)
                with self.assertRaisesRegex(ValueError, "^proof profile operation mismatch$"):
                    verify("other", directory, directory)
                for renderer, reason in (("render_json", "JSON"), ("render_markdown", "Markdown")):
                    with patch.dict(VERIFY["RENDER"], {renderer: lambda report: "changed"}):
                        with self.assertRaisesRegex(ValueError, f"^proof profile {reason} rendering mismatch$"):
                            verify(operation, directory, directory)
                for name in ("proof-profile.json", "proof-profile.md", "profiles/test-target.json"):
                    path = directory / name
                    original = path.read_bytes()
                    path.write_bytes(original + b" ")
                    with self.assertRaises(ValueError) as caught:
                        verify(operation, directory, directory)
                    self.assertEqual(str(caught.exception),
                                     f"{path.name} differs from reviewed evidence, repeat the source audit and review")
                    path.write_bytes(original)


if __name__ == "__main__":
    unittest.main()
