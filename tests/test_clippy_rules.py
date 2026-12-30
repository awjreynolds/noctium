"""Test which code scripts/clippy-rules.sh refuses, with small planted packages."""

from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import tomllib
import unittest

ROOT = Path(__file__).resolve().parents[1]
RUNTIME = ROOT / "runtime"
LONG = "too_many_lines"
BORROW = "needless_borrow"


def long_function(name, attribute=""):
    lines = "".join(f"    total += {number};\n" for number in range(120))
    return f"{attribute}pub fn {name}() {{\n    let mut total = 0;\n{lines}    assert!(total > 0);\n}}\n"


def borrowed(name, attribute=""):
    return (f"{attribute}pub fn {name}() {{\n    let text = \"a\";\n"
            "    assert_eq!(str::len(&text), 1);\n}\n")


def in_test_module(text):
    return f"#[cfg(test)]\nmod tests {{\n{text}}}\n"


class ClippyRules(unittest.TestCase):
    def refused(self, files):
        """Run the script on a package with the lints of the runtime. Return its exit code and output."""
        with TemporaryDirectory() as name:
            package = Path(name)
            lints = tomllib.loads((RUNTIME / "Cargo.toml").read_text())["workspace"]["lints"]
            table = "".join(
                f"[lints.{tool}]\n" + "".join(f'{rule} = "{level}"\n' for rule, level in rules.items())
                for tool, rules in lints.items())
            (package / "Cargo.toml").write_text(
                f'[package]\nname = "planted"\nversion = "0.1.0"\nedition = "2024"\n{table}[workspace]\n')
            shutil.copy(RUNTIME / "clippy.toml", package)
            shutil.copy(RUNTIME / "rust-toolchain.toml", package)
            for path, text in ({"src/lib.rs": ""} | files).items():
                (package / path).parent.mkdir(exist_ok=True)
                (package / path).write_text(text)
            subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=package, check=True,
                           capture_output=True)
            run = subprocess.run(["bash", str(ROOT / "scripts/clippy-rules.sh"), name],
                                 capture_output=True, text=True, check=False)
            return run.returncode, run.stderr

    def test_a_long_function_is_refused_in_production_only(self):
        for path, text, wanted in (
            ("src/lib.rs", long_function("run"), True),
            ("src/bin/tool.rs", long_function("run") + "fn main() { run() }\n", True),
            ("src/lib.rs", in_test_module(long_function("run", "#[test]\n")), False),
            ("tests/long.rs", long_function("run", "#[test]\n"), False),
        ):
            with self.subTest(path=path, wanted=wanted):
                code, output = self.refused({path: text})
                self.assertEqual((code != 0, LONG in output), (wanted, wanted), output)

    def test_another_rule_is_refused_everywhere(self):
        for path, text in (
            ("src/lib.rs", borrowed("run")),
            ("src/lib.rs", in_test_module(borrowed("run", "#[test]\n"))),
            ("tests/borrow.rs", borrowed("run", "#[test]\n")),
            ("examples/borrow.rs", borrowed("run") + "fn main() { run() }\n"),
        ):
            with self.subTest(path=path):
                code, output = self.refused({path: text})
                self.assertEqual((code != 0, BORROW in output), (True, True), output)

    def test_clean_code_passes(self):
        self.assertEqual(self.refused({"src/lib.rs": "pub fn run() {}\n"})[0], 0)


if __name__ == "__main__":
    unittest.main()
