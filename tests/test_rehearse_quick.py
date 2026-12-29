"""Check that the rehearsal reads every pull request job and calls nothing green that did not run."""
import contextlib
import io
import json
import os
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest
from argparse import Namespace
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
QUICK = runpy.run_path(str(ROOT / "scripts/rehearse-quick.py"))
FILES = ["Noctium/IR.lean", "docs/guide/first.md", "AGENTS.md"]
JOB = "on: pull_request\njobs:\n  a:\n    runs-on: x\n    steps:\n"


class Reading(unittest.TestCase):
    def workflow(self, text):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (root / QUICK["WORKFLOWS"]).mkdir(parents=True)
        (root / QUICK["WORKFLOWS"] / "a.yml").write_text(text)
        return root

    def test_every_run_of_a_pull_request_job_is_a_step(self):
        steps = QUICK["pull_request_steps"](ROOT, FILES)
        documents = json.loads(subprocess.check_output(
            ["ruby", "-ryaml", "-rjson", "-e", QUICK["QUERY"], *(str(path) for path in sorted(
                (ROOT / QUICK["WORKFLOWS"]).glob("*.yml")))]))
        expected = sum("run" in step for document in documents.values() if "pull_request" in document["true"]
                       for job in document["jobs"].values()
                       if not job.get("if", "").startswith(("github.event_name == 'workflow_d", "github.ref == 'refs/heads/main'"))
                       or "||" in job["if"] for step in job["steps"])
        self.assertEqual(len(steps), expected)
        self.assertEqual({step.job.split(":")[0] for step in steps},
                         {"ci.yml", "evidence-pins.yml", "factory-checks.yml", "links.yml", "midnight-versions.yml",
                          "pages.yml", "rust-function-length.yml"})
        commands = QUICK["commands"](steps, ROOT)
        for name in QUICK["SLOW"]:
            self.assertTrue(any(name in command.text for command in commands), name)
        for step in steps:
            text = QUICK["adapted"](step, Path("/tmp"))[0].text
            self.assertNotRegex(text, r"git fetch|pipx install|toolchain install|component add|curl ")
            subprocess.run(["bash", "-n", "-c", text], check=True)

    def test_a_filter_decides_as_on_the_hosted_computer(self):
        jobs = {step.job.split(":")[0] for step in QUICK["pull_request_steps"](ROOT, ["docs/glossary/a.md"])}
        self.assertEqual(jobs, {"evidence-pins.yml", "links.yml", "midnight-versions.yml", "rust-function-length.yml"})
        for name, form, same in (("a/b.md", "**/*.md", True), ("b.md", "**/*.md", True), ("a/b/c", "a/*", False),
                                 ("a/b/c", "a/**", True), ("axb", "a.b", False)):
            self.assertEqual(QUICK["matches"](name, form), same, (name, form))

    def test_what_it_cannot_read_stops_it(self):
        step = "      - run: echo\n"
        for text, reason in ((JOB + step + "        if: failure()\n", "condition"),
                             (JOB + step + "        continue-on-error: true\n", "continue-on-error"),
                             (JOB.replace("    runs-on: x\n", "    strategy: {}\n") + step, "strategy"),
                             (JOB.replace("on: pull_request", "on: {pull_request: {types: [opened]}}") + step, "types")):
            with self.subTest(reason), self.assertRaisesRegex(ValueError, reason):
                QUICK["pull_request_steps"](self.workflow(text), ["a"])

    def test_a_list_of_files_and_an_installation_are_followed(self):
        text = JOB + ("      - run: |\n          set -- --base x\n          python3 -B a.py \"$@\"\n"
                      "          python3 -B -m unittest tests/test_{impact,families}.py \\\n            tests/test_site.py\n"
                      "      - run: |\n          npm ci --prefix x\n          for a in b; do\n            echo\n          done\n")
        found = QUICK["commands"](QUICK["pull_request_steps"](self.workflow(text), ["a"]), ROOT)
        self.assertEqual([command.label for command in found], [
            'a.py "$@"', "tests/test_impact.py", "tests/test_families.py", "tests/test_site.py", "npm ci --prefix x",
            "for a in b; do echo done"])
        self.assertTrue(found[0].text.startswith("set -- --base x\n"))
        self.assertEqual([command.after for command in found], [()] * 5 + [("npm ci --prefix x",)])

    def test_a_dropped_command_is_named_unless_its_file_is_gone(self):
        before = JOB + "      - run: |\n          python3 scripts/check-branding.py\n          python3 scripts/none.py\n          echo b\n"
        commands = [QUICK["commands"](QUICK["pull_request_steps"](self.workflow(text), ["a"]), ROOT)
                    for text in (before, JOB + "      - run: echo a\n")]
        self.assertEqual(QUICK["dropped"](*commands, ROOT), ["scripts/check-branding.py", "echo b"])
        self.assertEqual(QUICK["dropped"](commands[0], commands[0], ROOT), [])

    def test_a_slow_command_runs_for_a_file_behind_its_scripts(self):
        commands = {command.label: command for command in QUICK["commands"](QUICK["pull_request_steps"](ROOT, FILES), ROOT)}
        native = next(command for label, command in commands.items() if "test_run_native_checks" in label)
        for changed, runs in (("docs/compatibility/runtime-suites.json", True), ("scripts/native_preflight.py", True),
                              ("docs/glossary/a.md", False)):
            self.assertEqual(QUICK["reached"](native, [changed], ROOT), runs, changed)
        rules = commands["tests/test_code_rules.py"]
        self.assertTrue(QUICK["reached"](rules, ["scripts/code_rules/lean.py"], ROOT))
        self.assertTrue(QUICK["reached"](commands["scripts/check-branding.py"], [], ROOT))


class Outcome(unittest.TestCase):
    """Run small workflows in a repository of their own."""

    def rehearse(self, steps, *, base=None, full=True, dropped=(), staged=None, hook=False):
        folder = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        root = folder / "source"
        place = root / QUICK["WORKFLOWS"] / "a.yml"
        place.parent.mkdir(parents=True)

        def git(*args):
            subprocess.run(["git", "-c", "user.name=a", "-c", "user.email=a@example.invalid", *args], cwd=root,
                           check=True, capture_output=True)

        git("init", "-q")
        (root / ".gitignore").write_text("build/\n")
        for text in (base or steps, steps):
            place.write_text(JOB + "".join(f"      - run: {step}\n" for step in text))
            git("add", ".")
            git("commit", "-q", "--allow-empty", "-m", "a")
        if staged:
            (root / "a.txt").write_text(staged)
            git("add", ".")
            (root / "a.txt").write_text("not staged")
        scope, output = QUICK["main"].__globals__, io.StringIO()
        start = subprocess.check_output(["git", "rev-parse", "HEAD^"], cwd=root, text=True).strip()
        outer = {"GIT_DIR": str(root / ".git"), "GIT_INDEX_FILE": str(root / ".git/index")} if hook else {}
        with patch.dict(os.environ, outer), patch.dict(scope, ROOT=root, main_base=lambda _: start), contextlib.redirect_stdout(output):
            code = QUICK["rehearse"](Namespace(full=full, logs=folder / "logs", dropped=[*dropped]))
        return code, output.getvalue()

    def test_only_a_full_pass_is_green(self):
        code, output = self.rehearse(["echo a"])
        self.assertEqual((code, "SHORT CHECKS GREEN" in output), (0, True))
        code, output = self.rehearse(["echo a"], full=False)
        self.assertEqual((code, "GREEN" in output, "not a READY" in output), (0, False, True))

    def test_a_failure_is_red_and_the_other_steps_still_run(self):
        for full in (True, False):
            code, output = self.rehearse(["echo one && false", "echo two"], full=full)
            self.assertEqual(code, 1)
            self.assertIn("1 PASS, 1 FAIL, 0 NOT RUN", output)
            self.assertIn("SHORT CHECKS NOT GREEN", output)
            self.assertIn("    one", output)

    def test_a_missing_tool_is_not_green_and_stops_its_job(self):
        with patch.dict(QUICK["Runner"].__init__.__globals__, TOOLS=(("a tool", "get-tool", "false"),)):
            for full in (True, False):
                code, output = self.rehearse(["get-tool", "echo a"], full=full)
                self.assertEqual(code, 2)
                self.assertIn("get-tool (needs a tool)", output)
                self.assertIn("0 PASS, 0 FAIL, 2 NOT RUN" if full else "1 PASS, 0 FAIL, 1 NOT RUN", output)
                self.assertNotIn("CHECKS GREEN", output)
        with patch.object(shutil, "which", return_value=None):
            code, output = self.rehearse(["echo a"])
        self.assertEqual((code, "0 PASS, 0 FAIL, 1 NOT RUN" in output), (2, True))

    def test_a_dropped_step_is_red_until_it_is_named(self):
        code, output = self.rehearse(["echo a"], base=["echo a", "echo b"])
        self.assertEqual((code, "DROPPED echo b" in output), (1, True))
        self.assertEqual(self.rehearse(["echo a"], base=["echo a", "echo b"], dropped=["echo b"])[0], 0)

    def test_the_staged_content_is_checked(self):
        code, output = self.rehearse(["grep -qx good a.txt"], staged="good")
        self.assertEqual((code, "no commit yet" in output), (0, True))
        for hook in (False, True):
            code, output = self.rehearse(["git diff --check HEAD^1 HEAD"], staged="a\n\n", full=False, hook=hook)
            self.assertEqual((code, "new blank line at EOF" in output), (1, True))
            self.assertEqual(self.rehearse(["grep -qx good a.txt"], staged="good", full=False, hook=hook)[0], 0)

    def test_only_the_staged_files_wake_a_slow_command(self):
        with patch.dict(QUICK["main"].__globals__, SLOW={"slow"}):
            for staged in (None, "a"):
                output = self.rehearse(["echo slow .github/workflows/a.yml", "echo slow a.txt", "echo b"], full=False,
                                       base=["echo b"], staged=staged)[1]
                self.assertIn("PASS 0.0s echo slow a.txt" if staged else "PASS 0.0s echo slow .github", output)
                self.assertIn(f"LATER 1 slow commands wait for --full:\n    echo slow {'.github' if staged else 'a.txt'}",
                              output)

    def test_linux_runs_the_full_set_and_returns_its_failure(self):
        launcher = ROOT / "scripts/rehearse-quick-linux.sh"
        with tempfile.TemporaryDirectory() as folder, patch.object(subprocess, "call", return_value=7) as call:
            self.assertEqual(QUICK["main"](["--linux", folder]), 7)
            call.assert_called_once_with(["bash", launcher, Path(folder).resolve()])
        script = launcher.read_text()
        self.assertIn("python3 -B scripts/rehearse-quick.py --full /logs", script)
        self.assertIn("--network none", script)
        subprocess.run(["bash", "-n", launcher], check=True)


if __name__ == "__main__":
    unittest.main()
