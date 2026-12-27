"""Exercise the bootstrap cache layout offline, without compiling upstream."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
RELEASE = {"name": "zkir", "version": "9.1.0", "commit": "c" * 40, "crates": {"midnight-zkir": "9.0.0"},
           "repository": "https://example.invalid/zkir"}


class BootstrapCache(unittest.TestCase):
    def setUp(self):
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        temporary = tempfile.TemporaryDirectory(dir=scratch)
        self.addCleanup(temporary.cleanup)
        self.base = Path(temporary.name)
        self.script = self.base / "worktree/scripts/zkir/bootstrap-native.mjs"
        self.script.parent.mkdir(parents=True)
        shutil.copyfile(ROOT / "scripts/zkir/bootstrap-native.mjs", self.script)
        (self.base / "worktree/.git").touch()
        self.release()
        self.env = dict(PATH=f"{self.base}{os.pathsep}{os.environ['PATH']}",
                        COMMON=str(self.base / "primary/.git"))
        self.tool("git", """
case "$*" in
  'rev-parse --path-format=absolute --git-common-dir') echo "$COMMON" ;;
  'rev-parse HEAD') if test -n "${LATE-}"; then (sleep 0.3; cat revision) & else cat revision; fi ;;
  'status --porcelain --untracked-files=no') exit 0 ;;
  *) exit 1 ;;
esac
""")
        self.tool("cargo", r"""
mkdir -p "$CARGO_TARGET_DIR/release" "$CARGO_BUILD_BUILD_DIR"
printf '%s\n' "$CARGO_TARGET_DIR" "$CARGO_BUILD_BUILD_DIR" > paths
printf '%s' "$CARGO_ENCODED_RUSTFLAGS" | tr '\037' '\n' > flags
bin="$CARGO_TARGET_DIR/release/zkir"
if ! test -f "$bin"; then
  printf '#!/bin/sh\n# %s\necho midnight-zkir 9.0.0\n' "$(cat revision)" > "$bin"
  chmod +x "$bin"
fi
""")

    def release(self, **changes):
        listed = {"releases": [{"name": "other", "version": "1.0.0"}, {**RELEASE, **changes}]}
        (self.base / "worktree/midnight-releases.json").write_text(json.dumps(listed))

    def tool(self, name, body):
        path = self.base / name
        path.write_text("#!/bin/sh\nset -eu\n" + body)
        path.chmod(0o700)

    def prepare(self, name, commit):
        source = self.base / name / "source"
        (source / ".git").mkdir(parents=True)
        (source / "revision").write_text(commit)
        (source / "Cargo.lock").touch()
        return source

    def run_script(self, *arguments, **env):
        return subprocess.run(["node", self.script, *arguments], cwd=self.base,
                              env={**self.env, **env}, capture_output=True, text=True)

    def bootstrap(self, name, commit=RELEASE["commit"], **env):
        source = self.prepare(name, commit)
        result = self.run_script(self.base / name, **env)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.manifest = json.loads(result.stdout)
        self.assertIn(commit, Path(self.manifest["binary"]).read_text())
        self.assertFalse((source / "target").exists())
        return (source / "paths").read_text().splitlines()

    def test_the_release_list_selects_the_source(self):
        self.bootstrap("a")
        expected = {"repository": RELEASE["repository"], "revision": RELEASE["commit"],
                    "requestedVersion": "9.1.0", "releaseLabel": "9.1.0",
                    "expectedCliVersion": "9.0.0", "version": "midnight-zkir 9.0.0"}
        self.assertEqual({key: self.manifest[key] for key in expected}, expected)
        written = json.loads((self.base / "a/build-manifest.json").read_text())
        self.assertEqual(written, self.manifest)

    def test_another_source_or_program_is_refused(self):
        self.prepare("source", "d" * 40)
        self.assertIn("not the pinned official revision",
                      self.run_script(self.base / "source").stderr)
        self.release(crates={"midnight-zkir": "9.0.1"})
        self.prepare("program", RELEASE["commit"])
        self.assertIn("Unexpected native compiler version: midnight-zkir 9.0.0",
                      self.run_script(self.base / "program").stderr)
        self.assertFalse((self.base / "program/build-manifest.json").exists())

    def test_output_that_arrives_after_the_exit_is_read(self):
        self.bootstrap("late", LATE="1")

    def test_the_program_holds_no_path_of_the_machine(self):
        for name, home, env in (("own", "/some where/cargo", {"CARGO_HOME": "/some where/cargo"}),
                                ("default", "/a home/.cargo", {"HOME": "/a home"})):
            with self.subTest(name):
                target, _ = self.bootstrap(name, **env)
                self.assertEqual((self.base / name / "source/flags").read_text().splitlines(),
                                 [f"--remap-path-prefix={target}=/target",
                                  f"--remap-path-prefix={home}=/cargo"])

    def test_one_output_directory_is_required(self):
        for arguments in ((), ("a", "b"), ("--version", "a"), ("--version",)):
            with self.subTest(arguments=arguments):
                self.assertIn("usage:", self.run_script(*arguments).stderr)

    def test_worktrees_share_one_cache_per_revision(self):
        for name, commit in [("a", "a" * 40), ("b", "b" * 40), ("c", "a" * 40)]:
            self.release(commit=commit)
            root = self.base / "primary/runtime/target/zkir" / commit
            self.assertEqual(self.bootstrap(name, commit), [str(root)] * 2)

    def test_the_default_target_of_a_checkout_does_not_split_the_cache(self):
        own = str(self.base / "worktree/runtime/target")
        for default, expected in ((own, self.base / "primary/runtime/target"), ("other", own)):
            paths = self.bootstrap(f"default-{default[-5:]}", CARGO_TARGET_DIR=own,
                                   NOCTIUM_DEFAULT_CARGO_TARGET=default)
            self.assertEqual(paths, [str(Path(expected) / "zkir" / RELEASE["commit"])] * 2)

    def test_overrides_keep_revisions_apart(self):
        checkout, pin = self.base / "custom", RELEASE["commit"]
        self.assertEqual(self.bootstrap("d", NOCTIUM_CHECKOUT=str(checkout)),
                         [str(checkout / "runtime/target/zkir" / pin)] * 2)
        paths = self.bootstrap("e", CARGO_TARGET_DIR="target root",
                               CARGO_BUILD_BUILD_DIR="build root")
        self.assertEqual(paths, [str(self.base / "e/source" / root / "zkir" / pin)
                                 for root in ("target root", "build root")])


if __name__ == "__main__":
    unittest.main()
