import re
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EVERY_PULL_REQUEST = True


class ReleaseScriptsTests(unittest.TestCase):
    def test_each_import_of_a_shipped_script_is_shipped(self):
        build = (ROOT / "scripts/release/build-local.sh").read_text()
        copied, = re.findall(r'^cp (scripts/\{\S*project-\S+) "\$stage/scripts/"$', build, re.M)
        shipped = subprocess.run(["bash", "-c", f"echo {copied}"], text=True, capture_output=True, check=True).stdout.split()
        self.assertIn("scripts/project-report.ts", shipped)
        for name in shipped:
            self.assertTrue((ROOT / name).is_file(), name)
            for wanted in re.findall(r'(?:from |import\()"\./([^"]+)"', (ROOT / name).read_text()):
                if wanted != "project-checkout.ts":
                    with self.subTest(script=name, wanted=wanted):
                        self.assertIn(f"scripts/{wanted}", shipped)


if __name__ == "__main__":
    unittest.main()
