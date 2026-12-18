"""Reject unqualified work when invoking the live replay entry point directly."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

LOCALNET = Path(__file__).resolve().parents[1] / "sdk/typescript/test/localnet.py"


class LivePreflight(unittest.TestCase):
    def test_policy_and_coverage_fail_before_live_setup(self):
        for policy, error in (
            ("unknown-policy", "Unknown SDK qualification policy"),
            ("", "Unknown SDK qualification policy"),
            (None, "sdk-registry.json"),
        ):
            with self.subTest(policy=policy), tempfile.TemporaryDirectory() as directory:
                work = Path(directory).resolve()
                # Exclude replay tools, Docker and any inherited live configuration.
                env = {"PATH": str(work)}
                if policy is not None:
                    env["NOCTIUM_SDK_POLICY"] = policy
                result = subprocess.run(
                    [sys.executable, "-B", LOCALNET, work],
                    cwd=work, env=env, capture_output=True, text=True, timeout=15,
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")
                diagnostic = result.stderr.strip().split("\n")[-1]
                self.assertIn(error, diagnostic, result.stderr)
                self.assertEqual(list(work.iterdir()), [])


if __name__ == "__main__":
    unittest.main()
