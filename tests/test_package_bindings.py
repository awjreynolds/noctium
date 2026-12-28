"""A compiled package contains the requested language bindings and no others."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CLAIMS = ("PairCallArguments.claim", "PairWitness.claim", "ScalarWitness.claim")
BINDINGS = {
    "rust": {f"bindings/rust/TypedWitness.{name}.rs" for name in CLAIMS},
    "typescript": {
        f"bindings/typescript/TypedWitness.{name}.ts" for name in (*CLAIMS, "PairCaller.forward")
    },
    None: set(),
}
SOURCES = {".rs", ".ts", ".js", ".mjs", ".swift", ".kt", ".java", ".h", ".hpp", ".c", ".cpp"}


def compile_package(output, bindings):
    selected = ["--bindings", bindings] if bindings else []
    subprocess.run(
        [ROOT / ".lake/build/bin/noctium", "compile", "contracts/WitnessSource.lean", "--target",
         "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json", "--emit", "ledger", "--emit",
         "witness", *selected, "--output", output],
        cwd=ROOT, check=True, capture_output=True, timeout=300)
    return {path.relative_to(output).as_posix(): path.read_bytes()
            for path in output.rglob("*") if path.is_file()}


class PackageBindingsTests(unittest.TestCase):
    def test_each_package_holds_only_the_requested_bindings(self):
        with tempfile.TemporaryDirectory() as directory:
            packages = {name: compile_package(Path(directory) / str(name), name)
                        for name in BINDINGS}
        plain = {path: data for path, data in packages[None].items() if path != "noctium.json"}
        for name, expected in BINDINGS.items():
            with self.subTest(bindings=name):
                files = packages[name]
                self.assertEqual({path for path in files if path.startswith("bindings/")}, expected)
                self.assertEqual({path for path in files if Path(path).suffix in SOURCES}, expected)
                index = json.loads(files.pop("noctium.json"))
                listed = {row["file"] for row in index["artifacts"]}
                self.assertEqual(listed, set(files))
                # Selecting a binding must not change the circuits, plans or controls.
                for path in expected:
                    del files[path]
                self.assertEqual(files, plain)


if __name__ == "__main__":
    unittest.main()
