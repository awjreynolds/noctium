import json
import os
import runpy
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock


SCRIPT = Path(__file__).resolve().parents[1] / "scripts/inventory-noctium-worktrees.py"
HELPERS = runpy.run_path(str(SCRIPT))
parse_worktree_list = HELPERS["parse_worktree_list"]
parse_status = HELPERS["parse_status"]
inspect_paths = HELPERS["inspect_paths"]
inventory = HELPERS["inventory"]


def git(args, cwd=None, check=True):
    env = os.environ.copy()
    env["GIT_OPTIONAL_LOCKS"] = "0"
    result = subprocess.run(
        ["git", *map(os.fspath, args)], cwd=cwd, env=env,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False,
    )
    if check and result.returncode:
        raise AssertionError(os.fsdecode(result.stderr))
    return result


def file_snapshot(root):
    """Capture every file and symlink under the owned test sandbox."""
    records = []
    for directory, dirnames, filenames in os.walk(root, followlinks=False):
        dirnames.sort()
        filenames.sort()
        for name in list(dirnames):
            path = Path(directory) / name
            if path.is_symlink():
                records.append((str(path.relative_to(root)), "symlink", os.readlink(path)))
                dirnames.remove(name)
        for name in filenames:
            path = Path(directory) / name
            mode = stat.S_IMODE(path.lstat().st_mode)
            if path.is_symlink():
                records.append((str(path.relative_to(root)), "symlink", os.readlink(path)))
            else:
                records.append((str(path.relative_to(root)), mode, path.read_bytes()))
    return tuple(sorted(records))


class InventoryNoctiumWorktreesTests(unittest.TestCase):
    def setUp(self):
        isolated = mock.patch.dict(os.environ, GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
        isolated.start()
        self.addCleanup(isolated.stop)
        self.temporary = tempfile.TemporaryDirectory(prefix="noctium worktree inventory ")
        self.addCleanup(self.temporary.cleanup)
        self.sandbox = Path(self.temporary.name)
        self.repo = self.sandbox / "repository with spaces"
        self.repo.mkdir()
        git(["init", "--initial-branch=codex/1234-main", str(self.repo)])
        git(["config", "user.name", "Inventory Test"], cwd=self.repo)
        git(["config", "user.email", "inventory-test@example.invalid"], cwd=self.repo)
        (self.repo / "tracked file.txt").write_text("initial\n")
        git(["add", "tracked file.txt"], cwd=self.repo)
        git(["commit", "-m", "initial fixture"], cwd=self.repo)
        self.linked_paths = []
        self.addCleanup(self.remove_linked_worktrees)

    def add_worktree(self, path, *git_args):
        self.linked_paths.append(path)
        git(["worktree", "add", *git_args, str(path), "HEAD"], cwd=self.repo)
        return path

    def remove_linked_worktrees(self):
        for path in reversed(self.linked_paths):
            git(["worktree", "unlock", str(path)], cwd=self.repo, check=False)
            git(["worktree", "remove", "--force", str(path)], cwd=self.repo, check=False)

    def add_inventory_worktrees(self):
        linked = self.add_worktree(
            self.sandbox / "linked worktree with spaces", "-b", "codex/2345-linked-spaces",
        )
        detached = self.add_worktree(self.sandbox / "detached worktree with trailing whitespace \n", "--detach")
        locked = self.add_worktree(
            self.sandbox / "locked worktree", "-b", "codex/3456-locked",
        )
        git(["worktree", "lock", "--reason", "owned test lock", str(locked)], cwd=self.repo)
        (linked / "tracked file.txt").write_text("changed\n")
        (linked / "new untracked file.txt").write_text("untracked\n")
        return linked, detached, locked

    def snapshot_git_and_contents(self):
        registrations = git(["worktree", "list", "--porcelain", "-z"], cwd=self.repo).stdout
        branches = git(
            ["for-each-ref", "--format=%(refname) %(objectname)", "refs/heads/"], cwd=self.repo,
        ).stdout
        return registrations, branches, file_snapshot(self.sandbox)

    def test_cli_reports_sorted_registration_and_inspection_without_changes(self):
        linked, detached, locked = self.add_inventory_worktrees()
        unknown = self.sandbox / "not a registered worktree"
        before = self.snapshot_git_and_contents()

        result = subprocess.run(
            [
                sys.executable, str(SCRIPT), "--repo", str(self.repo),
                "--inspect", str(linked), "--inspect", str(detached),
                "--inspect", str(locked), "--inspect", str(unknown),
            ],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False,
        )

        self.assertEqual(result.returncode, 0, os.fsdecode(result.stderr))
        report = json.loads(result.stdout)
        rows = report["worktrees"]
        branches = [row["branch"] or "" for row in rows]
        self.assertEqual(branches, sorted(branches))
        by_branch = {row["branch"]: row for row in rows}
        self.assertEqual(by_branch["codex/1234-main"]["issue_number"], 1234)
        self.assertIn("attached", by_branch["codex/2345-linked-spaces"]["status"])
        self.assertIn("detached", next(row for row in rows if row["detached"])["status"])
        self.assertIn("locked", by_branch["codex/3456-locked"]["status"])
        self.assertEqual(by_branch["codex/3456-locked"]["lock_reason"], "owned test lock")

        inspections = {Path(item["path"]).resolve(): item for item in report["inspections"]}
        linked_report = inspections[linked.resolve()]
        self.assertEqual(linked_report["state"], "dirty")
        self.assertIn("tracked file.txt", [change["path"] for change in linked_report["changes"]])
        self.assertEqual(linked_report["untracked"], ["new untracked file.txt"])
        self.assertEqual(inspections[detached.resolve()]["state"], "clean")
        self.assertEqual(inspections[locked.resolve()]["state"], "clean")
        self.assertEqual(inspections[unknown.resolve()]["state"], "unknown")
        self.assertEqual(before, self.snapshot_git_and_contents())

    def test_stale_registration_never_uses_a_different_checkout(self):
        nested = self.add_worktree(self.repo / "recreated worktree", "--detach")
        nested.rename(self.sandbox / "retired nested worktree")
        nested.mkdir()
        (nested / "untracked in parent.txt").write_text("parent contents\n")

        unrelated = self.add_worktree(self.sandbox / "replaced worktree", "--detach")
        unrelated.rename(self.sandbox / "retired unrelated worktree")
        git(["init", str(unrelated)])
        before = self.snapshot_git_and_contents()

        report = inventory(self.repo, [nested, unrelated])

        rows = {Path(row["path"]).resolve(): row for row in report["worktrees"]}
        inspections = {Path(item["path"]).resolve(): item for item in report["inspections"]}
        self.assertIn("prunable", rows[nested.resolve()]["status"])
        self.assertEqual(inspections[nested.resolve()], {
            "path": rows[nested.resolve()]["path"], "state": "unknown",
            "reason": "Git top-level does not match registered path",
        })
        self.assertEqual(inspections[unrelated.resolve()], {
            "path": rows[unrelated.resolve()]["path"], "state": "unknown",
            "reason": "Git common directory does not match inventory repository",
        })
        self.assertEqual(before, self.snapshot_git_and_contents())

    def test_inspection_disables_fsmonitor_and_refuses_external_filters(self):
        git(["config", "core.fsmonitor", str(self.sandbox / "unused-monitor")], cwd=self.repo)
        run_git = mock.Mock(wraps=HELPERS["run_git"])
        with mock.patch.dict(inventory.__globals__, {"run_git": run_git}):
            report = inventory(self.repo, [self.repo])
            self.assertEqual(report["inspections"][0]["state"], "clean")
            status_calls = [call.args[0] for call in run_git.call_args_list if "status" in call.args[0]]
            self.assertEqual(len(status_calls), 1)
            self.assertIn("core.fsmonitor=false", status_calls[0])
            self.assertIn("--ignore-submodules=dirty", status_calls[0])

            for option in ("clean", "process"):
                with self.subTest(option=option):
                    key = f"filter.inventory-test.{option}"
                    git(["config", key, "unused-test-filter"], cwd=self.repo)
                    run_git.reset_mock()
                    report = inventory(self.repo, [self.repo])
                    self.assertEqual(report["inspections"][0]["state"], "unknown")
                    self.assertIn("filters", report["inspections"][0]["reason"])
                    self.assertFalse(any("status" in call.args[0] for call in run_git.call_args_list))
                    git(["config", "--unset", key], cwd=self.repo)

    def test_prunable_malformed_and_unknown_records_are_reported(self):
        stream = (
            b"worktree /tmp/stale worktree\0"
            b"HEAD " + b"a" * 40 + b"\0"
            b"branch refs/heads/codex/77-stale\0"
            b"locked stale lock reason\0prunable missing directory\0\0"
            b"worktree /tmp/future\0"
            b"HEAD " + b"b" * 40 + b"\0"
            b"branch refs/heads/topic\0future-field value\0\0"
            b"HEAD " + b"c" * 40 + b"\0\0"
        )
        rows = parse_worktree_list(stream)
        stale = next(row for row in rows if row["branch"] == "codex/77-stale")
        self.assertEqual(stale["issue_number"], 77)
        self.assertEqual(stale["lock_reason"], "stale lock reason")
        self.assertEqual(stale["prunable_reason"], "missing directory")
        self.assertEqual(stale["status"], ["attached", "locked", "prunable"])
        future = next(row for row in rows if row["path"] == "/tmp/future")
        self.assertIn("unknown", future["status"])
        malformed = next(row for row in rows if row["path"] is None)
        self.assertIn("unknown", malformed["status"])
        with self.assertRaisesRegex(ValueError, "NUL terminator"):
            parse_worktree_list(b"worktree /tmp/truncated")

    def test_porcelain_parser_keeps_spaces_and_rejects_malformed_records(self):
        changes = parse_status(b" M tracked file.txt\0?? new untracked file.txt\0")
        self.assertEqual(changes, [
            {"status": " M", "path": "tracked file.txt"},
            {"status": "??", "path": "new untracked file.txt"},
        ])
        with self.assertRaisesRegex(ValueError, "malformed"):
            parse_status(b"bad\0")

    def test_inspection_distinguishes_inaccessible_from_unregistered(self):
        missing = self.sandbox / "missing registered path"
        rows = [{"path": str(missing)}]
        reports = inspect_paths(rows, [missing, self.sandbox / "unknown path"], str(self.repo))
        states = {Path(report["path"]): report["state"] for report in reports}
        self.assertEqual(states[missing], "inaccessible")
        self.assertEqual(states[self.sandbox / "unknown path"], "unknown")


if __name__ == "__main__":
    unittest.main()
