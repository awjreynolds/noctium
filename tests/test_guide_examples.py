#!/usr/bin/env python3
"""Compile the examples in docs/guide and compare the quoted rejections.

Build the compiler first with `lake build`. A `lean` block must pass `noctium
check`. A `lean reject` block must fail, and its output must
start with the lines in the `text` block that follows. The lines of a `console`
block run in order in one scratch folder. Each `noctium` line must fail with the
quoted text, and each other line must succeed. On the first proof page, both
files are written where the page says and every `sh` block runs as written.
"""

import os
import re
import subprocess
import tempfile
import unittest
from contextlib import contextmanager
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GUIDE = ROOT / "docs/guide"
NOCTIUM = ROOT / ".lake/build/bin/noctium"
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


def check(source):
    """Check source as Example.lean and return the exit status and output."""
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="guide-", dir=scratch) as work:
        path = Path(work, "Example.lean").relative_to(ROOT)
        (ROOT / path).write_text(source)
        result = noctium("check", str(path))
    output = (result.stdout + result.stderr).replace(str(path), "Example.lean")
    module = f"build.experiments.«{path.parent.name}».Example"
    return result.returncode, output.replace(module, "Example")


@contextmanager
def linked_repository(prefix, *left_out):
    """Yield a scratch folder with links to the repository, without the named items."""
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=prefix, dir=scratch) as work:
        for item in ROOT.iterdir():
            if item.name not in {".git", "build", *left_out}:
                Path(work, item.name).symlink_to(item)
        yield Path(work)


def shell(commands, work):
    """Run shell lines in the scratch folder with the built compiler as `noctium`."""
    environment = {key: value for key, value in os.environ.items() if key != "LEAN_PATH"}
    environment["PATH"] = f"{NOCTIUM.parent}:{environment['PATH']}"
    return subprocess.run(
        ["bash", "-euo", "pipefail", "-c", commands],
        cwd=work,
        env=environment,
        capture_output=True,
        text=True,
        check=False,
    )


def prove(contract, proof, commands):
    """Run the first proof page in a copy of the repository without other examples."""
    with linked_repository("proof-", "examples", "proofs") as work:
        for path, source in (
            ("examples/SharedPrice.lean", contract),
            ("proofs/SharedPriceProof.lean", proof),
        ):
            (work / path).parent.mkdir()
            (work / path).write_text(source)
        return shell(commands, work)


def transcript(body):
    """Return each command of a console block with the lines quoted below it."""
    before, *entries = re.split(r"^\$ ", body, flags=re.MULTILINE)
    if before or not entries:
        raise ValueError("a console block must start with a command")
    return [(lines[0], lines[1:]) for lines in map(str.splitlines, entries)]


class GuideExamples(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not NOCTIUM.is_file():
            raise RuntimeError("build the compiler with `lake build` first")
        cls.blocks = list(blocks())

    def test_every_lean_fence_has_a_known_kind(self):
        kinds = [info for _, _, info, _ in self.blocks if info.startswith("lean")]
        self.assertLessEqual(set(kinds), {"lean", "lean reject", "lean proof"})
        self.assertGreaterEqual(kinds.count("lean"), 9)
        self.assertGreaterEqual(kinds.count("lean reject"), 17)

    def test_accepted_examples_check(self):
        for page, line, info, body in self.blocks:
            if info != "lean":
                continue
            with self.subTest(page=page, line=line):
                status, output = check(body)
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
                status, output = check(body)
                self.assertEqual(status, 1, output)
                self.assertEqual(output.splitlines()[: len(expected)], expected)

    def test_first_proof_page_runs_as_written(self):
        page = [block[2:] for block in self.blocks if block[0] == "first-proof.md"]
        [contract] = [body for info, body in page if info == "lean"]
        [proof] = [body for info, body in page if info == "lean proof"]
        commands = "".join(body for info, body in page if info == "sh")
        result = prove(contract, proof, commands)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        # A rebuild repeats warnings from the compiler's own sources. Those are not the page's.
        output = (result.stdout + result.stderr).splitlines()
        self.assertEqual(
            [line for line in output if "warning" in line and "SharedPrice" in line], []
        )
        self.assertIn(
            "\nChecked source functional proof SharedPriceProof.functional\n", result.stdout
        )

        # The page says that removing the rule breaks an example and `effects_result`.
        rule = "    require eq(current, seen)\n"
        self.assertEqual(contract.count(rule), 1)
        broken = prove(contract.replace(rule, ""), proof, commands)
        self.assertNotEqual(broken.returncode, 0)
        self.assertRegex(broken.stdout, r"SharedPriceProof\.lean:\d+:\d+: error")
        self.assertNotIn("Checked source functional proof", broken.stdout)
        lines = proof.splitlines()
        errors = re.findall(r"SharedPriceProof\.lean:(\d+):\d+: error", broken.stdout)
        failed = [
            next(line for line in lines[int(at) - 1 :: -1] if re.match("example|theorem", line))
            for at in errors
        ]
        self.assertEqual(len(failed), 2, broken.stdout)
        self.assertIn("inputs 4 8", failed[0])
        self.assertTrue(failed[1].startswith("theorem effects_result"), failed[1])

    def check_console_line(self, command, quoted, result):
        if command.startswith("noctium "):
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertEqual(result.stderr.splitlines(), quoted)
        else:
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, f"setup line failed: {command}\n{output}")
            self.assertEqual(output.splitlines(), quoted)

    def test_command_errors_print_the_quoted_text(self):
        consoles = [
            (page, line, transcript(body))
            for page, line, info, body in self.blocks
            if info == "console"
        ]
        commands = [command for _, _, lines in consoles for command, _ in lines]
        self.assertGreaterEqual(sum(name.startswith("noctium ") for name in commands), 8)
        for page, line, lines in consoles:
            with linked_repository("console-") as work:
                for command, quoted in lines:
                    result = shell(command, work)
                    with self.subTest(page=page, line=line, command=command):
                        self.check_console_line(command, quoted, result)
                    if result.returncode and not command.startswith("noctium "):
                        break


if __name__ == "__main__":
    unittest.main()
