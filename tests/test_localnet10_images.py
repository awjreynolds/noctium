import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class LocalnetImages(unittest.TestCase):
    def test_workflow_pulls_every_stack_image(self):
        workflow = (ROOT / ".github/workflows/native-proofs.yml").read_text()
        listed = subprocess.check_output(
            ["node", "scripts/localnet10/stack.mjs", "images"], cwd=ROOT, text=True
        ).splitlines()
        self.assertEqual(len(set(listed)), 4)
        for image in listed:
            self.assertRegex(image, r"^[a-z0-9/-]+@sha256:[0-9a-f]{64}$")
        self.assertIn(
            "images=$(node scripts/localnet10/stack.mjs images)\n"
            f'          [[ $(wc -l <<<"$images") -eq {len(listed)} ]]\n'
            "          for image in $images; do",
            workflow,
        )


if __name__ == "__main__":
    unittest.main()
