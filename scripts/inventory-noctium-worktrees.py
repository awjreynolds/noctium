#!/usr/bin/env python3
"""Read and report registered Noctium Git worktrees without changing them.

The JSON report sorts worktrees by branch and path. ``status`` lists the
registration states (``attached``, ``detached``, ``locked``, ``prunable``,
``bare`` or ``unknown``). Repeat ``--inspect PATH`` to read the Git status of
selected registered worktrees. Relative inspection paths are relative to the
repository root. Inspection reports clean, dirty, inaccessible or unknown
paths. It disables optional locks and fsmonitor, and skips status when an
external clean or process filter is configured. Status includes submodule
commit changes and skips inspection of submodule contents.
"""

import argparse
import json
import os
import re
import stat
import subprocess
import sys
from pathlib import Path


ISSUE_BRANCH = re.compile(r"^codex/([1-9][0-9]*)(?:[-/].*)?$")
STATUS_ORDER = ("attached", "detached", "locked", "prunable", "bare", "unknown")


class GitCommandError(RuntimeError):
    """A read-only Git command failed."""


def git_environment():
    env = os.environ.copy()
    env["GIT_OPTIONAL_LOCKS"] = "0"
    return env


def run_git(args, cwd=None):
    return subprocess.run(
        ["git", *args],
        cwd=cwd,
        env=git_environment(),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )


def error_text(completed):
    detail = os.fsdecode(completed.stderr).strip()
    return detail or f"git exited with status {completed.returncode}"


def repository_path(start, option):
    completed = run_git(["-C", os.fspath(start), "rev-parse", "--path-format=absolute", option])
    if completed.returncode:
        raise GitCommandError(error_text(completed))
    output = completed.stdout[:-1] if completed.stdout.endswith(b"\n") else completed.stdout
    return os.path.abspath(os.fsdecode(output))


def normalized_path(path, root):
    value = os.fspath(path)
    if not os.path.isabs(value):
        value = os.path.join(root, value)
    return os.path.normcase(os.path.realpath(value))


def parse_worktree_list(data):
    """Parse ``git worktree list --porcelain -z`` output into report rows.

    Malformed or future record fields stay visible as an ``unknown`` state.
    A stream without its NUL terminator is rejected because field boundaries
    cannot be trusted.
    """
    if not isinstance(data, bytes):
        raise TypeError("worktree output must be bytes")
    if not data:
        return []
    if not data.endswith(b"\0"):
        raise ValueError("worktree output is missing its NUL terminator")

    records = []
    current = []
    for token in data[:-1].split(b"\0"):
        if token:
            current.append(token)
        elif current:
            records.append(current)
            current = []
    if current:
        records.append(current)

    rows = []
    for fields in records:
        row = {
            "path": None,
            "head": None,
            "branch": None,
            "issue_number": None,
            "detached": False,
            "locked": False,
            "lock_reason": None,
            "prunable": False,
            "prunable_reason": None,
            "bare": False,
            "problems": [],
        }
        seen = set()
        for field in fields:
            if field.startswith(b"worktree "):
                name, value = "worktree", field[len(b"worktree "):]
                if name in seen:
                    row["problems"].append("duplicate worktree path")
                else:
                    row["path"] = os.fsdecode(value) if value else None
                    if not value:
                        row["problems"].append("empty worktree path")
            elif field.startswith(b"HEAD "):
                name, value = "HEAD", field[len(b"HEAD "):]
                if name in seen:
                    row["problems"].append("duplicate HEAD")
                else:
                    row["head"] = os.fsdecode(value) if value else None
                    if not value:
                        row["problems"].append("empty HEAD")
            elif field.startswith(b"branch "):
                name, value = "branch", field[len(b"branch "):]
                if name in seen:
                    row["problems"].append("duplicate branch")
                else:
                    branch_ref = os.fsdecode(value)
                    if branch_ref.startswith("refs/heads/") and len(branch_ref) > len("refs/heads/"):
                        row["branch"] = branch_ref[len("refs/heads/"):]
                    else:
                        row["branch"] = branch_ref or None
                        row["problems"].append("invalid branch ref")
            elif field == b"detached":
                name = "detached"
                row["detached"] = True
            elif field == b"bare":
                name = "bare"
                row["bare"] = True
            elif field == b"locked" or field.startswith(b"locked "):
                name = "locked"
                row["locked"] = True
                reason = field[len(b"locked"):].lstrip()
                row["lock_reason"] = os.fsdecode(reason) if reason else None
            elif field == b"prunable" or field.startswith(b"prunable "):
                name = "prunable"
                row["prunable"] = True
                reason = field[len(b"prunable"):].lstrip()
                row["prunable_reason"] = os.fsdecode(reason) if reason else None
            else:
                name = None
                row["problems"].append(f"unrecognized field: {os.fsdecode(field)}")

            if name in seen and name not in ("worktree", "HEAD", "branch"):
                row["problems"].append(f"duplicate {name} flag")
            if name is not None:
                seen.add(name)

        if row["path"] is None:
            row["problems"].append("missing worktree path")
        if row["head"] is None:
            row["problems"].append("missing HEAD")
        if row["branch"] is None and not row["detached"] and not row["bare"]:
            row["problems"].append("missing branch or detached flag")

        if row["branch"]:
            match = ISSUE_BRANCH.fullmatch(row["branch"])
            if match:
                row["issue_number"] = int(match.group(1))

        statuses = []
        if row["branch"] and not row["detached"]:
            statuses.append("attached")
        for flag in ("detached", "locked", "prunable", "bare"):
            if row[flag]:
                statuses.append(flag)
        if row["problems"]:
            statuses.append("unknown")
        row["status"] = [state for state in STATUS_ORDER if state in statuses]
        if not row["status"]:
            row["status"] = ["unknown"]
            row["problems"].append("worktree has no recognized status")
        rows.append(row)

    return sorted(rows, key=lambda row: (row["branch"] or "", row["path"] or ""))


def parse_status(data):
    """Parse ``git status --porcelain=v1 -z`` into changed paths."""
    if not isinstance(data, bytes):
        raise TypeError("status output must be bytes")
    if not data:
        return []
    if not data.endswith(b"\0"):
        raise ValueError("status output is missing its NUL terminator")

    tokens = data[:-1].split(b"\0")
    changes = []
    index = 0
    while index < len(tokens):
        token = tokens[index]
        if len(token) < 4 or token[2:3] != b" ":
            raise ValueError("malformed porcelain status record")
        code = token[:2]
        path = token[3:]
        if not path:
            raise ValueError("empty path in porcelain status record")
        change = {"status": os.fsdecode(code), "path": os.fsdecode(path)}
        index += 1
        if any(flag in code for flag in (b"R", b"C")):
            if index >= len(tokens) or not tokens[index]:
                raise ValueError("rename or copy status is missing its source path")
            change["source_path"] = os.fsdecode(tokens[index])
            index += 1
        changes.append(change)
    return changes


def has_external_filters(checkout):
    completed = run_git([
        *checkout, "config", "--null", "--get-regexp", r"^filter\..*\.(clean|process)$",
    ])
    if completed.returncode == 1 and not completed.stdout and not completed.stderr:
        return False
    if completed.returncode or not completed.stdout.endswith(b"\0"):
        raise GitCommandError(error_text(completed))

    effective = {}
    for entry in completed.stdout[:-1].split(b"\0"):
        key, separator, value = entry.partition(b"\n")
        if not separator:
            raise GitCommandError("filter configuration has no value")
        effective[key] = value
    return any(effective.values())


def inspect_registered_path(row, requested_path, common_directory):
    """Read a registered path's status and classify inaccessible failures."""
    path = row.get("path")
    if not path:
        return {"path": requested_path, "state": "unknown", "reason": "registration has no path"}
    try:
        path_stat = os.stat(path)
    except OSError as error:
        return {"path": path, "state": "inaccessible", "reason": str(error)}
    if not stat.S_ISDIR(path_stat.st_mode):
        return {"path": path, "state": "inaccessible", "reason": "registered path is not a directory"}

    checkout = ["-C", path, "--git-dir", ".git", "--work-tree", "."]
    try:
        worktree_root = repository_path(path, "--show-toplevel")
        if os.path.normcase(worktree_root) != os.path.normcase(os.path.abspath(path)):
            raise GitCommandError("Git top-level does not match registered path")
        worktree_common_directory = repository_path(path, "--git-common-dir")
        if os.path.normcase(os.path.realpath(worktree_common_directory)) != common_directory:
            raise GitCommandError("Git common directory does not match inventory repository")
        if has_external_filters(checkout):
            raise GitCommandError("Git clean or process filters could run during status")
    except GitCommandError as error:
        return {"path": path, "state": "unknown", "reason": str(error)}

    completed = run_git([
        *checkout, "-c", "core.fsmonitor=false", "status", "--porcelain=v1", "-z",
        "--untracked-files=all", "--ignore-submodules=dirty",
    ])
    if completed.returncode:
        return {"path": path, "state": "unknown", "reason": error_text(completed)}
    try:
        changes = parse_status(completed.stdout)
    except (TypeError, ValueError) as error:
        return {"path": path, "state": "unknown", "reason": str(error)}

    untracked = [change["path"] for change in changes if change["status"] == "??"]
    report = {
        "path": path,
        "state": "dirty" if changes else "clean",
        "changes": changes,
        "untracked": untracked,
    }
    return report


def inspect_paths(rows, selected_paths, root):
    by_path = {
        normalized_path(row["path"], root): row
        for row in rows if row.get("path")
    }
    reports = []
    seen = set()
    common_directory = None
    for selected in selected_paths:
        key = normalized_path(selected, root)
        if key in seen:
            continue
        seen.add(key)
        row = by_path.get(key)
        if row is None:
            value = os.fspath(selected)
            path = value if os.path.isabs(value) else os.path.join(root, value)
            reports.append({
                "path": os.path.abspath(path),
                "state": "unknown",
                "reason": "path is not registered",
            })
        else:
            if common_directory is None:
                repository_common_directory = repository_path(root, "--git-common-dir")
                common_directory = os.path.normcase(os.path.realpath(repository_common_directory))
            reports.append(inspect_registered_path(row, row["path"], common_directory))
    return sorted(reports, key=lambda report: report["path"])


def inventory(start, selected_paths=()):
    root = repository_path(start, "--show-toplevel")
    completed = run_git(["-C", root, "worktree", "list", "--porcelain", "-z"])
    if completed.returncode:
        raise GitCommandError(error_text(completed))
    rows = parse_worktree_list(completed.stdout)
    return {
        "repository": root,
        "worktrees": rows,
        "inspections": inspect_paths(rows, selected_paths, root),
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd(), help="repository or worktree to inspect")
    parser.add_argument(
        "--inspect", action="append", default=[], metavar="PATH",
        help="read status for a registered worktree path; repeat to inspect more paths",
    )
    args = parser.parse_args(argv)
    try:
        report = inventory(args.repo, args.inspect)
    except (GitCommandError, OSError, TypeError, ValueError) as error:
        json.dump({"status": "unknown", "error": str(error)}, sys.stdout, ensure_ascii=True, indent=2)
        sys.stdout.write("\n")
        return 2
    json.dump(report, sys.stdout, ensure_ascii=True, indent=2)
    sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
