"""Check that no checkout uses the Cargo target of another one by default."""

import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
RULE = ROOT / "scripts/cargo-target.sh"
DEV_ENV = ROOT / "scripts/noctium-dev-env.sh"
use_checkout_target = runpy.run_path(str(ROOT / "scripts/cargo_target.py"))["use_checkout_target"]
DEFAULT = "NOCTIUM_DEFAULT_CARGO_TARGET"
SETTINGS = ("CARGO_TARGET_DIR", "CARGO_BUILD_BUILD_DIR", "NOCTIUM_CHECKOUT", DEFAULT)
CRATE = {
    "runtime/Cargo.toml": '[package]\nname = "noctium-runtime"\nversion = "0.0.0"\n'
    'edition = "2024"\n[lib]\ncrate-type = ["cdylib", "rlib"]\n[workspace]\n',
    "runtime/Cargo.lock": 'version = 4\n\n[[package]]\nname = "noctium-runtime"\n'
    'version = "0.0.0"\n',
    "runtime/src/lib.rs": 'pub const NAME: &str = "library {name}";\n'
    '#[test]\nfn unit() {{ println!("found unit {name}") }}\n',
    "runtime/src/bin/bundle.rs": "fn main() {{\n"
    '    println!("found {{}} and program {name}", noctium_runtime::NAME)\n}}\n',
    "runtime/tests/suite.rs": '#[test]\nfn integration() {{\n    println!("found test {name} with '
    '{{}} and {{}}", noctium_runtime::NAME, include_str!("../../receipt.txt"))\n}}\n',
    "receipt.txt": "receipt {name}",
}


def environment(**changes):
    return {**{key: os.environ[key] for key in os.environ if key not in SETTINGS}, **changes}


def write_crate(checkout, name):
    for path, text in CRATE.items():
        file = checkout / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text.format(name=name) if path.endswith((".rs", ".txt")) else text)


class Checkouts(unittest.TestCase):
    """A main checkout and one worktree of it, each with the environment helper."""

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.main = Path(temporary.name).resolve() / "main"
        self.worktree = self.main.with_name("a worktree")
        write_crate(self.main, "main")
        (self.main / "scripts").mkdir()
        for file in (RULE, DEV_ENV):
            shutil.copy(file, self.main / "scripts")
        self.git("init", "-q")
        self.git("add", "-A")
        self.git("commit", "-qm", "sources")
        self.git("worktree", "add", "-q", "--detach", str(self.worktree))

    def git(self, *arguments):
        identity = ("-c", "user.name=test", "-c", "user.email=test@example.invalid")
        settings = ("-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null")
        subprocess.run(["git", *identity, *settings, *arguments], cwd=self.main, check=True)

    def shell(self, script, program="bash", **changes):
        return subprocess.run(
            [program, "-c", f"set -eu\n{script}"],
            cwd=self.main,
            env=environment(MAIN=str(self.main), WORKTREE=str(self.worktree), **changes),
            capture_output=True,
            text=True,
            check=True,
        ).stdout

    def target(self, *sources, **changes):
        lines = [f'source "{path}/scripts/noctium-dev-env.sh"' for path in sources]
        return self.shell("\n".join([*lines, 'printf %s "$CARGO_TARGET_DIR"']), **changes)


class DefaultTests(Checkouts):
    def test_each_checkout_gets_its_own_target(self):
        for checkout in (self.main, self.worktree):
            own = str(checkout / "runtime/target")
            with self.subTest(checkout=checkout.name):
                self.assertEqual(self.target(checkout), own)
                # Naming the main checkout selects its toolchains, not its programs.
                self.assertEqual(self.target(checkout, NOCTIUM_CHECKOUT=str(self.main)), own)

    def test_the_next_checkout_in_one_shell_replaces_the_default(self):
        for order in ((self.main, self.worktree), (self.worktree, self.main)):
            self.assertEqual(self.target(*order), str(order[-1] / "runtime/target"))

    def test_a_target_that_the_caller_names_stays(self):
        for path in (self.main, self.worktree):
            self.assertEqual(self.target(path, CARGO_TARGET_DIR="named dir"), "named dir")
        self.assertEqual(
            self.shell(
                'source "$MAIN/scripts/noctium-dev-env.sh"\nexport CARGO_TARGET_DIR="named dir"\n'
                'source "$WORKTREE/scripts/noctium-dev-env.sh"\nprintf %s "$CARGO_TARGET_DIR"'
            ),
            "named dir",
        )

    @unittest.skipUnless(shutil.which("zsh"), "zsh is not installed")
    def test_zsh_applies_the_same_rule(self):
        for path in (self.main, self.worktree):
            script = f'source "{path}/scripts/noctium-dev-env.sh"\nprintf %s "$CARGO_TARGET_DIR"'
            self.assertEqual(self.shell(script, "zsh"), str(path / "runtime/target"))

    def test_python_applies_the_same_rule(self):
        for first in ({}, {"CARGO_TARGET_DIR": ""}, {"CARGO_TARGET_DIR": "named dir"}):
            env = dict(first)
            script = 'printf "%s\\n" "$CARGO_TARGET_DIR" "${NOCTIUM_DEFAULT_CARGO_TARGET:-}"'
            shell = first
            for checkout in (self.main, self.worktree):
                chosen = use_checkout_target(checkout, env)
                output = self.shell(f'source "{RULE}" "{checkout}"\n{script}', **shell)
                target, default = output.splitlines()
                with self.subTest(first=first, checkout=checkout.name):
                    self.assertEqual((str(chosen), env["CARGO_TARGET_DIR"]), (target, target))
                    self.assertEqual(env.get(DEFAULT, ""), default)
                shell = {"CARGO_TARGET_DIR": target, DEFAULT: default}


class CargoTests(Checkouts):
    """Build the two checkouts with Cargo, which compares file times and not contents."""

    def results(self, checkout):
        script = (
            f'source "{checkout}/scripts/noctium-dev-env.sh"\n'
            f'manifest="{checkout}/runtime/Cargo.toml"\n'
            'cargo build --offline --quiet --manifest-path "$manifest"\n'
            '"$CARGO_TARGET_DIR/debug/bundle"\n'
            'cargo test --offline --quiet --manifest-path "$manifest" -- --nocapture'
        )
        return re.findall(r"found (.*)", self.shell(script))

    def test_a_checkout_runs_only_its_own_sources(self):
        write_crate(self.worktree, "worktree")
        # The second build must not look newer or older than the first by accident.
        for file in [*self.main.rglob("*.*"), *self.worktree.rglob("*.*")]:
            if file.is_file():
                os.utime(file, (1_700_000_000, 1_700_000_000))
        for _ in range(2):
            for checkout, name in ((self.main, "main"), (self.worktree, "worktree")):
                self.assertEqual(
                    self.results(checkout),
                    [
                        f"library {name} and program {name}",
                        f"unit {name}",
                        f"test {name} with library {name} and receipt {name}",
                    ],
                )


class ScriptTests(unittest.TestCase):
    """The rule stays in one place."""

    # These use the target of the checkout that they run in.
    OWN = (
        "tests/collection-cpp.sh",
        "tests/composition-cpp.sh",
        "tests/public-address-control-smoke.sh",
        "tests/swift-snapshot-pages.sh",
    )
    # These name a target without choosing it for a build of another checkout.
    ALLOWED = {
        **dict.fromkeys(OWN, 1),
        "scripts/cargo-target.sh": 1,
        "scripts/cargo_target.py": 1,
        "scripts/release/release_manifest.py": 1,  # The commit that it unpacked.
        "scripts/proofs/replay-sdk-host-conformance.py": 1,  # Refuses these targets.
        "scripts/replay-native-220.py": 1,  # Looks for retained input files.
        "scripts/run-c-programs.py": 1,  # Its own checkout.
        "scripts/zkir/bootstrap-native.mjs": 3,  # The pinned ZKIR tool, one per revision.
    }

    def test_project_replay_uses_the_checkout_default_or_explicit_target(self):
        for file in ("project-native.py", "project-dishonest.py"):
            for target, expected in (("previous", ROOT / "runtime/target"), ("named dir", Path("named dir"))):
                with self.subTest(file=file, target=target), patch.dict(
                    os.environ, {DEFAULT: "previous", "CARGO_TARGET_DIR": target}
                ):
                    replay = runpy.run_path(str(ROOT / "tests" / file))
                    self.assertEqual(replay["HOST"], expected / "debug/noctium-replay")

    def test_no_script_chooses_a_target_by_itself(self):
        found = {
            str(path.relative_to(ROOT)): text.count("runtime/target")
            for path, text in self.scripts()
            if "runtime/target" in text
        }
        self.assertEqual(found, self.ALLOWED)

    def test_a_script_names_only_the_target_of_its_own_checkout(self):
        for name in self.OWN:
            with self.subTest(name=name):
                self.assertRegex(
                    (ROOT / name).read_text(),
                    r"\$\{CARGO_TARGET_DIR:-(\$PWD/)?runtime/target\}",
                )

    def scripts(self):
        listed = subprocess.check_output(
            ["git", "ls-files", "-z", "scripts", "sdk", "examples", "tests"], cwd=ROOT, text=True
        )
        for name in listed.split("\0"):
            path = Path(name)
            test = path.name.startswith("test_") or "sdk/web/tests" in name
            if path.suffix in {".sh", ".py", ".mjs"} and not test:
                yield ROOT / name, (ROOT / name).read_text()


if __name__ == "__main__":
    unittest.main()
