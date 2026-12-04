import json
import os
import runpy
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


SCRIPT = Path(__file__).resolve().parents[1] / "scripts/inventory-noctium-worktrees.py"
HELPERS = runpy.run_path(str(SCRIPT))
parse_worktree_list = HELPERS["parse_worktree_list"]
parse_status = HELPERS["parse_status"]
inspect_paths = HELPERS["inspect_paths"]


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
        detached = self.add_worktree(self.sandbox / "detached worktree", "--detach")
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
