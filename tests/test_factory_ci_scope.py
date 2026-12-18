import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check-factory-ci-scope.py"
spec = importlib.util.spec_from_file_location("factory_ci_scope", SCRIPT)
scope = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scope)

FACTORY_BASE = "9fe3acffa071dfbe2dcef3c90406098a469abe90"
FACTORY_HEAD = "f90616dc1a7d20ba254611dc48aeddad0e9fd1ce"
COMPILER_BASE = "8d1c097e5a187ce0b3f1f96257b20731e24b69d2"
COMPILER_HEAD = "2efae38f1b37b381dc7e39c292baf356cd416750"


def command(args, cwd):
    return subprocess.run(args, cwd=cwd, capture_output=True, text=True, check=False)


def write(root, path, text):
    destination = root / path
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(text, encoding="utf-8")


class FactoryCiScopeTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.repo = Path(self.temporary.name)
        for args in (["init", "-q"], ["config", "user.email", "test@example.com"],
                     ["config", "user.name", "Test"]):
            self.assertEqual(command(["git", *args], self.repo).returncode, 0)
        write(self.repo, "AGENTS.md", "# Agents\n")
        write(self.repo, "docs/agents/orchestrator.md", "# Orchestrator\n")
        write(self.repo, "src/code.py", "print('base')\n")
        self.base = self.commit("base")

    def tearDown(self):
        self.temporary.cleanup()

    def commit(self, message):
        self.assertEqual(command(["git", "add", "-A"], self.repo).returncode, 0)
        result = command(["git", "commit", "-qm", message], self.repo)
        self.assertEqual(result.returncode, 0, result.stderr)
        return command(["git", "rev-parse", "HEAD"], self.repo).stdout.strip()

    def classify(self, base, head):
        result = command([sys.executable, str(SCRIPT), "--base", base, "--head", head], self.repo)
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads(result.stdout)

    def test_exact_factory_markdown_without_skills(self):
        write(self.repo, "AGENTS.md", "# New agents\n")
        write(self.repo, "docs/agents/implementer.md", "# New Implementer\n")
        result = self.classify(self.base, self.commit("factory docs"))
        self.assertEqual(result["classification"], "factory-only")
        self.assertEqual(result["paths"], ["AGENTS.md", "docs/agents/implementer.md"])

    def test_executable_settings_and_mixed_changes_are_full_ci(self):
        for kind in ("executable", "settings", "mixed"):
            with self.subTest(kind=kind):
                command(["git", "reset", "--hard", self.base], self.repo)
                if kind == "executable":
                    os.chmod(self.repo / "AGENTS.md", 0o755)
                elif kind == "settings":
                    write(self.repo, ".claude/settings.json", "{}\n")
                else:
                    write(self.repo, "AGENTS.md", "# Changed\n")
                    write(self.repo, "src/code.py", "print('changed')\n")
                result = self.classify(self.base, self.commit(kind))
                self.assertEqual(result["classification"], "full-ci")
                if kind == "mixed":
                    self.assertEqual(result["paths"], ["AGENTS.md", "src/code.py"])

    def test_renamed_markdown_and_external_skill_link_are_full_ci(self):
        old = self.repo / "docs/agents/orchestrator.md"
        new = self.repo / "docs/agents/decision-brief.md"
        old.rename(new)
        renamed = self.classify(self.base, self.commit("rename"))
        self.assertEqual(renamed["classification"], "full-ci")
        self.assertIn("R100", renamed["reason"])

        self.assertEqual(command(["git", "reset", "--hard", self.base], self.repo).returncode, 0)
        link = self.repo / ".claude/skills/implementer"
        link.parent.mkdir(parents=True)
        link.symlink_to("/tmp/outside")
        external = self.classify(self.base, self.commit("external link"))
        self.assertEqual(external["classification"], "full-ci")
        self.assertIn("path outside exact factory allowlist", external["reason"])

    def test_reintroducing_repository_skills_is_full_ci(self):
        write(self.repo, ".agents/skills/implementer/SKILL.md", "# Implementer\n")
        result = self.classify(self.base, self.commit("add skill"))
        self.assertEqual(result["classification"], "full-ci")
        self.assertIn("path outside exact factory allowlist", result["reason"])

    def test_truncated_git_output_and_incomplete_refs_are_full_ci(self):
        raw = (b":000000 100644 " + b"0" * 40 + b" " + b"a" * 40
               + b" A\0AGENTS.md")
        def truncated_git(*args):
            if args[0] == "cat-file":
                return b"commit\n"
            if args[0] == "ls-tree":
                return b""
            return raw
        with mock.patch.object(scope, "git", side_effect=truncated_git):
            result = scope.classify(self.base, self.base)
            self.assertEqual(result[0], "full-ci")
            self.assertIn("truncated", result[1])

        # A missing final record still ends on a valid NUL boundary.
        base_tree = (b"100644 blob " + b"a" * 40 + b"\tAGENTS.md\0"
                     + b"100644 blob " + b"b" * 40 + b"\tCONTRIBUTING.md\0")
        head_tree = (b"100644 blob " + b"c" * 40 + b"\tAGENTS.md\0"
                     + b"100644 blob " + b"d" * 40 + b"\tCONTRIBUTING.md\0")
        partial_diff = (b":100644 100644 " + b"a" * 40 + b" " + b"c" * 40
                        + b" M\0AGENTS.md\0")
        head = "1" * 40
        def partial_git(*args):
            if args[0] == "cat-file":
                return b"commit\n"
            if args[0] == "ls-tree":
                return base_tree if args[-1] == self.base else head_tree
            return partial_diff
        with mock.patch.object(scope, "git", side_effect=partial_git):
            result = scope.classify(self.base, head)
            self.assertEqual(result[0], "full-ci")
            self.assertIn("does not cover", result[1])
        self.assertEqual(self.classify(self.base, self.base)["classification"], "full-ci")
        missing = command([sys.executable, str(SCRIPT), "--base", self.base], self.repo)
        self.assertEqual(json.loads(missing.stdout)["classification"], "full-ci")

    def test_retained_factory_and_compiler_prs(self):
        revisions = (FACTORY_BASE, FACTORY_HEAD, COMPILER_BASE, COMPILER_HEAD)
        if any(command(["git", "cat-file", "-e", revision + "^{commit}"], ROOT).returncode
               for revision in revisions):
            self.skipTest("retained PR commits are unavailable in this checkout")
        factory = json.loads(command([sys.executable, str(SCRIPT), "--base", FACTORY_BASE,
                                      "--head", FACTORY_HEAD], ROOT).stdout)
        compiler = json.loads(command([sys.executable, str(SCRIPT), "--base", COMPILER_BASE,
                                       "--head", COMPILER_HEAD], ROOT).stdout)
        self.assertEqual(factory["classification"], "full-ci")
        self.assertIn("path outside exact factory allowlist", factory["reason"])
        self.assertEqual(len(factory["paths"]), 21)
        self.assertEqual(compiler["classification"], "full-ci")
        self.assertEqual(compiler["paths"], ["scripts/query-capability.py", "tests/test_query_capability.py"])


if __name__ == "__main__":
    unittest.main()
