"""Exercise the bootstrap cache layout offline, without compiling upstream."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
PINS = {
    "3.2.0": "446c7fecc6bd41dab99ebe89ab404e9d077d11a9",
    "3.2.1": "7a51b3385bbf4bce3604df87a7c70867c9ab43c0",
}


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
        self.env = dict(PATH=f"{self.base}{os.pathsep}{os.environ['PATH']}",
                        COMMON=str(self.base / "primary/.git"))
        self.tool("git", """
case "$*" in
  'rev-parse --path-format=absolute --git-common-dir') echo "$COMMON" ;;
  'rev-parse HEAD') cat revision ;;
  'status --porcelain --untracked-files=no') exit 0 ;;
  *) exit 1 ;;
esac
""")
        self.tool("cargo", r"""
mkdir -p "$CARGO_TARGET_DIR/release" "$CARGO_BUILD_BUILD_DIR"
printf '%s\n' "$CARGO_TARGET_DIR" "$CARGO_BUILD_BUILD_DIR" > paths
bin="$CARGO_TARGET_DIR/release/zkir"
if ! test -f "$bin"; then
  printf '#!/bin/sh\n# %s\necho midnight-zkir 3.2.0\n' "$(cat revision)" > "$bin"
  chmod +x "$bin"
fi
""")

    def tool(self, name, body):
        path = self.base / name
        path.write_text("#!/bin/sh\nset -eu\n" + body)
        path.chmod(0o700)

    def bootstrap(self, name, version, **env):
        out = self.base / name
        source = out / "source"
        (source / ".git").mkdir(parents=True)
        (source / "revision").write_text(PINS[version])
        (source / "Cargo.lock").touch()
        result = subprocess.check_output(
            ["node", self.script, "--version", version, out], cwd=self.base,
            env={**self.env, **env}, text=True)
        self.assertIn(PINS[version], Path(json.loads(result)["binary"]).read_text())
        self.assertFalse((source / "target").exists())
        return (source / "paths").read_text().splitlines()

    def test_worktrees_share_one_cache_per_pin(self):
        for name, version in [("a", "3.2.0"), ("b", "3.2.1"), ("c", "3.2.0")]:
            root = self.base / "primary/runtime/target/zkir" / PINS[version]
            self.assertEqual(self.bootstrap(name, version), [str(root)] * 2)

    def test_overrides_keep_release_isolation(self):
        checkout = self.base / "custom"
        pin = PINS["3.2.1"]
        self.assertEqual(self.bootstrap("d", "3.2.1", NOCTIUM_CHECKOUT=str(checkout)),
                         [str(checkout / "runtime/target/zkir" / pin)] * 2)
        paths = self.bootstrap("e", "3.2.1", CARGO_TARGET_DIR="target root",
                               CARGO_BUILD_BUILD_DIR="build root")
        self.assertEqual(paths, [str(self.base / "e/source" / root / "zkir" / pin)
                                 for root in ("target root", "build root")])


if __name__ == "__main__":
    unittest.main()
