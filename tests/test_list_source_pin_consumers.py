import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/list-source-pin-consumers.py"
RETAINED_BASE = "85440c40dbd2cb99f51aa431d5a9d2438be34ffb"
HEADER = "changed_path\tconsumer_path\tjson_pointer\tsha256"


def command(args, cwd):
    return subprocess.run(args, cwd=cwd, text=True, capture_output=True, check=False)


def write_json(root, path, value):
    destination = root / path
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(value), encoding="utf-8")


class ListSourcePinConsumersTests(unittest.TestCase):
    def test_pinned_objects_exact_keys_and_stable_rows(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.assertEqual(command(["git", "init", "-q"], root).returncode, 0)
            self.assertEqual(command(["git", "config", "user.email", "test@example.com"], root).returncode, 0)
            self.assertEqual(command(["git", "config", "user.name", "Test"], root).returncode, 0)
            write_json(root, "tests/z.json", {
                "sourceSha256": {"src/a.txt": "a" * 64, "a.txt": "b" * 64},
                "mention": "src/mentioned.txt",
            })
            write_json(root, "docs/development/b.json", {
                "sourceSha256": {
                    "src/a.txt": "b" * 64,
                    "src/a~b.txt": "c" * 64,
                    ":report.txt": "e" * 64,
                },
            })
            write_json(root, "tests/ignored.json", {
                "nested": {"sourceSha256": {"src/a.txt": "c" * 64}},
                "sourceSha256": {"src/short.txt": "d" * 63},
                "replay": "check src/mentioned.txt",
            })
            for path in ("src/a.txt", "src/a~b.txt", "src/short.txt", "src/mentioned.txt",
                         "src/not-pinned.txt", ":report.txt"):
                destination = root / path
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_text("source", encoding="utf-8")
            self.assertEqual(command(["git", "add", "--all"], root).returncode, 0)
            self.assertEqual(command(["git", "commit", "-qm", "base"], root).returncode, 0)
            base = command(["git", "rev-parse", "HEAD"], root).stdout.strip()

            # Current files and untracked JSON must not change the pinned scan.
            write_json(root, "tests/z.json", {"sourceSha256": {"src/a.txt": "f" * 64}})
            write_json(root, "tests/new.json", {"sourceSha256": {"src/a.txt": "e" * 64}})
            paths = ["src/mentioned.txt", "src/short.txt", "src/a~b.txt", "src/a.txt", "src/a.txt"]
            first = command([sys.executable, str(SCRIPT), "--base", base, *paths], root)
            second = command([sys.executable, str(SCRIPT), "--base", base, *reversed(paths)], root)
            self.assertEqual(first.returncode, 0, first.stderr)
            self.assertEqual(first.stdout, second.stdout)
            self.assertEqual(first.stdout.splitlines(), [
                HEADER,
                "src/a.txt\tdocs/development/b.json\t/sourceSha256/src~1a.txt\t" + "b" * 64,
                "src/a.txt\ttests/z.json\t/sourceSha256/src~1a.txt\t" + "a" * 64,
                "src/a~b.txt\tdocs/development/b.json\t/sourceSha256/src~1a~0b.txt\t" + "c" * 64,
            ])

            absent = command([sys.executable, str(SCRIPT), "--base", base,
                              "src/not-pinned.txt", "src/mentioned.txt", "a.txt", "src/short.txt"], root)
            self.assertEqual(absent.stdout.splitlines(), [HEADER])

            colon = command([sys.executable, str(SCRIPT), "--base", base, ":report.txt"], root)
            self.assertEqual(colon.returncode, 0, colon.stderr)
            self.assertEqual(colon.stdout.splitlines(), [
                HEADER,
                ":report.txt\tdocs/development/b.json\t/sourceSha256/:report.txt\t" + "e" * 64,
            ])

    def test_retained_receipt_consumers(self):
        if command(["git", "cat-file", "-e", RETAINED_BASE + "^{commit}"], ROOT).returncode:
            self.skipTest("retained base is unavailable in this checkout")
        result = command([
            sys.executable, str(SCRIPT), "--base", RETAINED_BASE,
            "tests/compact/composed-receive-u64-endpoint.mjs",
            "docs/development/swift-private-witness-visibility-receipt.json",
        ], ROOT)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines(), [
            HEADER,
            "docs/development/swift-private-witness-visibility-receipt.json\t"
            "tests/projected-bytes-witness-evidence.json\t"
            "/sourceSha256/docs~1development~1swift-private-witness-visibility-receipt.json\t"
            "222e38df51ab00b48e3b7e094530040ef20898ceb22144d1f940e8d43a59a705",
            "tests/compact/composed-receive-u64-endpoint.mjs\t"
            "tests/composed-receive-u64-endpoint-evidence.json\t"
            "/sourceSha256/tests~1compact~1composed-receive-u64-endpoint.mjs\t"
            "dcd145923c82ae153ab8d5992c7395979d84dd2e99b63e367a94ae0c52510dbf",
        ])

    def test_rejects_moving_base_and_noncanonical_path(self):
        for base, path in (("HEAD", "src/a.txt"), ("0" * 40, "../src/a.txt")):
            with self.subTest(base=base, path=path):
                result = command([sys.executable, str(SCRIPT), "--base", base, path], ROOT)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("error:", result.stderr)


if __name__ == "__main__":
    unittest.main()
