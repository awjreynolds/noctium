import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import textwrap
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check-lean.sh"
ARTIFACT_FIXTURE = "tests/UInt128LedgerReadBoundArtifacts.lean"
PROBE = "tests/UInt128BoundProbe.lean"
TARGET = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"


def executable(path, contents):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(textwrap.dedent(contents).lstrip(), encoding="utf-8")
    path.chmod(0o755)


class CheckLeanUInt128SequenceTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.bin_dir = self.root / "bin"
        self.log = self.root / "commands.jsonl"

        (self.root / "scripts").mkdir()
        shutil.copyfile(SCRIPT, self.root / "scripts/check-lean.sh")
        (self.root / "Noctium").mkdir()
        (self.root / "Noctium/Example.lean").write_text("", encoding="utf-8")
        (self.root / "tests").mkdir()
        for source in ("UInt128BoundProbe.lean", "UInt128LedgerReadBoundArtifacts.lean"):
            (self.root / "tests" / source).write_text("", encoding="utf-8")
        (self.root / "examples").mkdir()
        (self.root / "examples/PrivateClaim.lean").write_text("", encoding="utf-8")
        executable(self.root / "tests/component-disclosure-cli.sh", "#!/usr/bin/env bash\nexit 0\n")
        executable(
            self.root / "scripts/proofs/check-private-claim.sh",
            "#!/usr/bin/env bash\nexit 0\n",
        )
        (self.root / "scripts/check-unrun-lean.py").write_text(
            textwrap.dedent(
                """
                import json
                import os
                import sys

                with open(os.environ["RECORD_LOG"], "a", encoding="utf-8") as stream:
                    stream.write(json.dumps({"kind": "sweep", "args": sys.argv[1:]}) + "\\n")
                raise SystemExit(31 if os.environ.get("FAIL_SWEEP") else 0)
                """
            ),
            encoding="utf-8",
        )

        executable(
            self.bin_dir / "lake",
            """
            #!/usr/bin/env python3
            import json
            import os
            import sys

            args = sys.argv[1:]
            record = {
                "kind": "lake",
                "args": args,
                "artifact_dir": os.environ.get("NOCTIUM_UINT128_READ_BOUND_ARTIFACT_DIR"),
            }
            with open(os.environ["RECORD_LOG"], "a", encoding="utf-8") as stream:
                stream.write(json.dumps(record) + "\\n")
            failure = os.environ.get("FAIL_LAKE_MATCH")
            if failure and failure in " ".join(args):
                raise SystemExit(23)
            """,
        )
        executable(
            self.root / ".lake/build/bin/noctium",
            """
            #!/usr/bin/env python3
            import json
            import os
            import sys

            args = sys.argv[1:]
            with open(os.environ["RECORD_LOG"], "a", encoding="utf-8") as stream:
                stream.write(json.dumps({"kind": "noctium", "args": args}) + "\\n")
            failure = os.environ.get("FAIL_NOCTIUM_MATCH")
            if failure and failure in " ".join(args):
                raise SystemExit(29)
            """,
        )

    def run_script(self, **overrides):
        self.log.write_text("", encoding="utf-8")
        env = os.environ.copy()
        env["PATH"] = f"{self.bin_dir}{os.pathsep}{env['PATH']}"
        env["RECORD_LOG"] = str(self.log)
        env.pop("FAIL_LAKE_MATCH", None)
        env.pop("FAIL_NOCTIUM_MATCH", None)
        env.pop("FAIL_SWEEP", None)
        env.pop("NOCTIUM_R4_ALONE", None)
        env.update(overrides)
        result = subprocess.run(
            ["bash", str(self.root / "scripts/check-lean.sh")],
            cwd=self.root,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        records = [json.loads(line) for line in self.log.read_text(encoding="utf-8").splitlines()]
        return result, records

    def lake_calls(self, records, *args):
        return [
            index
            for index, record in enumerate(records)
            if record["kind"] == "lake" and record["args"] == list(args)
        ]

    def test_exclusive_refresh_sweeps_all_files_with_twelve_jobs(self):
        result, records = self.run_script(NOCTIUM_R4_ALONE="1", FAIL_SWEEP="1")
        self.assertEqual(result.returncode, 31)
        self.assertEqual([r["args"] for r in records if r["kind"] == "sweep"], [["--all", "--jobs", "12"]])

    def test_generated_check_runs_once_after_artifacts_and_preserves_sweep(self):
        result, records = self.run_script()
        self.assertEqual(result.returncode, 0, result.stderr)

        sweep = [record["args"] for record in records if record["kind"] == "sweep"]
        self.assertEqual(sweep, [["--all"]])

        olean = self.lake_calls(
            records,
            "env", "lean", "-o", ".lake/build/lib/lean/tests/UInt128BoundProbe.olean", PROBE,
        )
        verification_build = self.lake_calls(
            records, "build", "Noctium.Verification.UInt128ReadBound"
        )
        fixture = self.lake_calls(records, "env", "lean", ARTIFACT_FIXTURE)
        strict = [
            index for index, record in enumerate(records)
            if record["kind"] == "noctium" and "--output" in record["args"]
            and record["args"][-1].endswith("/strict")
        ]
        optimized = [
            index for index, record in enumerate(records)
            if record["kind"] == "noctium" and "--output" in record["args"]
            and record["args"][-1].endswith("/optimized")
        ]
        self.assertEqual(
            (len(verification_build), len(olean), len(strict), len(optimized), len(fixture)),
            (1, 1, 1, 1, 1),
        )
        self.assertLess(verification_build[0], olean[0])
        self.assertLess(olean[0], strict[0])
        self.assertLess(strict[0], optimized[0])
        self.assertLess(optimized[0], fixture[0])

        strict_args = records[strict[0]]["args"]
        optimized_args = records[optimized[0]]["args"]
        expected_compile_args = ["compile", PROBE, "--target", TARGET, "--emit", "ledger"]
        self.assertEqual(strict_args[:6], expected_compile_args)
        self.assertEqual(optimized_args[:6], expected_compile_args)
        self.assertEqual(
            optimized_args[optimized_args.index("--ledger-read-bound") + 1],
            "UInt128BoundProbe.readSupply",
        )
        artifact_dir = records[fixture[0]]["artifact_dir"]
        self.assertTrue(artifact_dir.startswith("build/experiments/uint128-ledger-read."))
        self.assertEqual(strict_args[strict_args.index("--output") + 1], f"{artifact_dir}/strict")
        self.assertEqual(
            optimized_args[optimized_args.index("--output") + 1],
            f"{artifact_dir}/optimized",
        )
        self.assertEqual(records[fixture[0]]["args"], ["env", "lean", ARTIFACT_FIXTURE])
        self.assertFalse((self.root / artifact_dir).exists())

    def test_a_failed_sweep_stops_the_script(self):
        result, records = self.run_script(FAIL_SWEEP="1")
        self.assertEqual(result.returncode, 31)
        self.assertEqual(records[-1]["kind"], "sweep")

    def test_generated_step_failures_stop_later_commands_and_clean_scratch(self):
        cases = [
            ("FAIL_LAKE_MATCH", "Noctium.Verification.UInt128ReadBound", ".olean"),
            ("FAIL_LAKE_MATCH", "UInt128BoundProbe.olean", "strict"),
            ("FAIL_NOCTIUM_MATCH", "/strict", "optimized"),
            ("FAIL_NOCTIUM_MATCH", "/optimized", ARTIFACT_FIXTURE),
            ("FAIL_LAKE_MATCH", ARTIFACT_FIXTURE, None),
        ]
        for variable, failure, forbidden in cases:
            with self.subTest(failure=failure):
                result, records = self.run_script(**{variable: failure})
                self.assertEqual(result.returncode, 23 if variable == "FAIL_LAKE_MATCH" else 29)
                self.assertTrue(records)
                self.assertNotIn(
                    ["exe", "noctium", "check"],
                    [record["args"][:3] for record in records if record["kind"] == "lake"],
                )
                if forbidden is not None:
                    self.assertFalse(any(forbidden in " ".join(record["args"]) for record in records))
                artifact_dirs = [
                    record["artifact_dir"]
                    for record in records
                    if record["kind"] == "lake" and record["artifact_dir"] is not None
                ]
                for record in records:
                    if record["kind"] != "noctium" or "--output" not in record["args"]:
                        continue
                    output = Path(record["args"][record["args"].index("--output") + 1])
                    if output.parts[:2] == ("build", "experiments"):
                        artifact_dirs.append(str(output.parent))
                for artifact_dir in artifact_dirs:
                    self.assertFalse((self.root / artifact_dir).exists())


if __name__ == "__main__":
    unittest.main()
