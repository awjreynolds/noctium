"""Check retained record selection without rebuilding the SDK or starting a ledger."""
from contextlib import redirect_stdout
from io import StringIO
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import replay_build

RECORDS = ("crash", "map-crash", "processor-crash", "named-crash")


class ReplayBuild(unittest.TestCase):
    def test_python_passes_the_selected_record_to_comparison(self):
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            (work / "protocols.json").write_text("{}")
            (work / "operation.json").write_bytes(b"{}")
            with (
                patch.dict(os.environ, CARGO_TARGET_DIR=directory),
                patch.object(replay_build, "build_identity", return_value={}),
                patch.object(replay_build, "capture_versions", return_value={}),
                patch.object(replay_build, "compare_build", return_value={}) as compare,
                redirect_stdout(StringIO()),
            ):
                selections = [([], "named-crash"), *((["--record", name], name) for name in RECORDS)]
                for args, record in selections:
                    with self.subTest(args=args):
                        compare.reset_mock()
                        replay_build.main([directory, *args])
                        compare.assert_called_once_with({}, {}, {}, b"{}", name=record)

    def test_shell_forwards_record_without_accepting_a_path(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            scripts = root / "scripts"
            docs = root / "docs/development"
            test = root / "sdk/typescript/test"
            for path in (scripts, docs, test):
                path.mkdir(parents=True)
            wrapper = test / "compare-replay-build.sh"
            shutil.copyfile(Path(__file__).with_name(wrapper.name), wrapper)
            (docs / "sdk-boundaries.json").touch()
            (scripts / "noctium-dev-env.sh").write_text(
                "NOCTIUM_REPLAY_FIXTURE=/fixture\nCHROME=/chrome\nlake() { :; }\n"
            )
            (test / "prepare-replay-build.sh").touch()
            (test / "replay_build.py").write_text(
                "import sys\nprint(' '.join(sys.argv[2:]))\n"
            )
            for args in ([], *(["--record", name] for name in RECORDS)):
                with self.subTest(args=args):
                    result = subprocess.run(["bash", wrapper, *args], capture_output=True, text=True, check=True)
                    self.assertEqual(result.stdout.strip(), " ".join(args))
            for name in RECORDS:
                with self.subTest(path=name):
                    result = subprocess.run(["bash", wrapper, "--record", f"../{name}"],
                                            capture_output=True, text=True)
                    self.assertEqual(result.returncode, 2)
                    self.assertIn("usage:", result.stderr)
