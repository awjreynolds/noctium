"""Exercise the real qualification wrappers with fast stand-ins for slow stages."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SDK = Path("sdk/typescript/test")


class QualificationStages(unittest.TestCase):
    def test_only_a_checked_archive_reaches_the_ledger(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def script(name, body):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("#!/usr/bin/env bash\nset -eu\n" + body + "\n")
                path.chmod(0o700)

            for name in ("qualify", "localnet", "prepare-localnet", "check-qualification-package"):
                path = SDK / (name + ".sh")
                (root / SDK).mkdir(parents=True, exist_ok=True)
                shutil.copy2(ROOT / path, root / path)
            script("scripts/noctium-dev-env.sh", 'export CARGO_TARGET_DIR="$PWD/target"')
            for name in ("lake", "npm", "cargo", "wasm-bindgen", "chrome"):
                script("bin/" + name, ":")
            for name in ("tsc", "esbuild"):
                script("sdk/typescript/node_modules/.bin/" + name, ":")
            script("bin/node", """
case "$1" in
  -p) echo 24 ;;
  sdk/typescript/pack.mjs)
    if [[ $FAIL != missing ]]; then echo package > "$2/client.tgz"; fi ;;
esac""")
            for name in ("tests/typescript-bindings.sh", "sdk/node/tests/proof-replay.sh",
                         "sdk/web/tests/proof-replay.sh"):
                script(name, ":")
            for name in ("installed", "journal"):
                script(SDK / (name + ".sh"), f'''
test "$(cat "$1")" = package
echo {name} >> trace
[[ $FAIL != {name} ]]''')
            script("scripts/proofs/replay-sdk-boundaries.sh", "echo boundary")
            script("scripts/proofs/replay-sdk-scalar.sh", '''
grep -qx boundary "$NOCTIUM_SDK_BOUNDARY_REPORT"
echo proofs >> trace
[[ $FAIL != proofs ]]''')
            script(SDK / "prepare-replay-build.sh", '''
test "$(cat "$2")" = package
echo checked > "$1/ready"''')
            script("bin/python3", '''
test "$2" = sdk/typescript/test/localnet.py
grep -qx checked "$3/ready"
echo ledger >> trace''')
            stages = ["installed", "journal", "proofs", "ledger"]
            for failure, count in (("missing", 0), ("installed", 1), ("journal", 2),
                                   ("proofs", 3), ("none", 4)):
                with self.subTest(failure=failure):
                    (root / "trace").write_text("")
                    env = dict(os.environ, PATH=f"{root}/bin:{os.environ['PATH']}", FAIL=failure,
                               NOCTIUM_REPLAY_FIXTURE=directory, NOCTIUM_REPLAY_PARAMETERS=directory,
                               CHROME=str(root / "bin/chrome"))
                    result = subprocess.run(["bash", SDK / "qualify.sh"], cwd=root, env=env,
                                            capture_output=True, text=True)
                    self.assertEqual(result.returncode == 0, failure == "none", result.stderr)
                    self.assertEqual((root / "trace").read_text().splitlines(), stages[:count])
                    self.assertFalse(list((root / "build/experiments").iterdir()))


if __name__ == "__main__":
    unittest.main()
