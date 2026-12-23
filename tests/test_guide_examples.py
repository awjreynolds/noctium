#!/usr/bin/env python3
"""Compile the examples in docs/guide and compare the quoted rejections.

Build the compiler first with `lake build`. A `lean` block must pass `noctium
check` on both profiles. A `lean reject` block must fail, and its output must
start with the lines in the `text` block that follows. Each command in a
`console` block must fail with the quoted line.
"""

import re
import shlex
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GUIDE = ROOT / "docs/guide"
NOCTIUM = ROOT / ".lake/build/bin/noctium"
PROFILES = ("midnight-ledger-9.json", "midnight-ledger-9-zkir-3.2.1-target.json")
FENCE = re.compile(r"^```([^\n]*)\n(.*?)^```$", re.MULTILINE | re.DOTALL)


def blocks():
    """Yield the page name, line number, info string and body of each fence."""
    for page in sorted(GUIDE.glob("*.md")):
        text = page.read_text()
        for match in FENCE.finditer(text):
            line = text.count("\n", 0, match.start()) + 1
            yield page.name, line, match[1].strip(), match[2]


def noctium(*arguments):
    """Run the built compiler from the repository root."""
    return subprocess.run(
        [NOCTIUM, *arguments], cwd=ROOT, capture_output=True, text=True, check=False
    )


def check(source, profile):
    """Check source as Example.lean and return the exit status and output."""
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="guide-", dir=scratch) as work:
        path = Path(work, "Example.lean").relative_to(ROOT)
        (ROOT / path).write_text(source)
        result = noctium("check", str(path), "--target", f"profiles/{profile}")
    output = (result.stdout + result.stderr).replace(str(path), "Example.lean")
    module = f"build.experiments.«{path.parent.name}».Example"
    return result.returncode, output.replace(module, "Example")


class GuideExamples(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not NOCTIUM.is_file():
            raise RuntimeError("build the compiler with `lake build` first")
        cls.blocks = list(blocks())

    def test_every_lean_fence_has_a_known_kind(self):
        kinds = [info for _, _, info, _ in self.blocks if info.startswith("lean")]
        self.assertLessEqual(set(kinds), {"lean", "lean reject"})
        self.assertGreaterEqual(kinds.count("lean"), 9)
        self.assertGreaterEqual(kinds.count("lean reject"), 17)

    def test_accepted_examples_check_on_both_profiles(self):
        for page, line, info, body in self.blocks:
            if info != "lean":
                continue
            for profile in PROFILES:
                with self.subTest(page=page, line=line, profile=profile):
                    status, output = check(body, profile)
                    self.assertEqual(status, 0, output)
                    self.assertRegex(output, r"\Achecked [1-9]\d* circuit\(s\), ")

    def test_rejected_examples_print_the_quoted_text(self):
        for index, (page, line, info, body) in enumerate(self.blocks):
            if info != "lean reject":
                continue
            with self.subTest(page=page, line=line):
                following = self.blocks[index + 1 : index + 2]
                self.assertEqual([block[2] for block in following], ["text"])
                expected = following[0][3].splitlines()
                self.assertTrue(expected)
                status, output = check(body, PROFILES[0])
                self.assertEqual(status, 1, output)
                self.assertEqual(output.splitlines()[: len(expected)], expected)

    def test_command_errors_print_the_quoted_text(self):
        cases = [
            case
            for _, _, info, body in self.blocks
            if info == "console"
            for case in re.findall(r"^\$ noctium (.*)\n(.*)$", body, re.MULTILINE)
        ]
        self.assertGreaterEqual(len(cases), 8)
        for command, expected in cases:
            with self.subTest(command=command):
                result = noctium(*shlex.split(command))
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertEqual(result.stderr.splitlines(), [expected])


if __name__ == "__main__":
    unittest.main()
