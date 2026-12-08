#!/usr/bin/env python3
"""Shadow-classify a complete Git diff without changing CI.

From the checkout root:
  python3 scripts/check-factory-ci-scope.py --base BASE_SHA --head HEAD_SHA

Use full 40-character commit IDs. To inspect the same raw input manually:
  git diff --raw -z --find-renames --abbrev=40 BASE_SHA HEAD_SHA --

The result is a local preflight only. The existing CI workflow retains every gate.
"""

import argparse
import json
import re
import subprocess


FACTORY_MARKDOWN = frozenset({
    "AGENTS.md",
    "CONTRIBUTING.md",
    "docs/agents/orchestrator.md",
    "docs/agents/decision-brief.md",
    "docs/agents/implementer.md",
    "docs/agents/issue-tracker.md",
    "docs/agents/pr-verifier-fixer.md",
    "docs/agents/security-review.md",
    "docs/agents/versions.md",
    ".agents/skills/orchestrator-loop/SKILL.md",
    ".agents/skills/orchestrator/SKILL.md",
    ".agents/skills/factory-setup/SKILL.md",
    ".agents/skills/factory-improvement/SKILL.md",
    ".agents/skills/implementer-loop/SKILL.md",
    ".agents/skills/implementer/SKILL.md",
    ".agents/skills/verify-fix-merge/SKILL.md",
})
SKILLS = (
    "orchestrator-loop", "orchestrator", "factory-setup",
    "implementer-loop", "implementer", "verify-fix-merge", "factory-improvement",
)
SKILL_LINKS = {f".claude/skills/{name}": f"../../.agents/skills/{name}" for name in SKILLS}
SHA = re.compile(r"[0-9a-fA-F]{40}\Z")
RAW_HEADER = re.compile(rb":([0-7]{6}) ([0-7]{6}) ([0-9a-f]{40}) ([0-9a-f]{40}) ([A-Z][0-9]*)\Z")


class IncompleteInput(ValueError):
    pass


def git(*args):
    try:
        result = subprocess.run(["git", *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    except OSError as error:
        raise IncompleteInput(f"git unavailable: {error}") from error
    if result.returncode:
        raise IncompleteInput(f"git {args[0]} failed: {result.stderr.decode('utf-8', 'replace').strip()}")
    return result.stdout


def records(data):
    if data and not data.endswith(b"\0"):
        raise IncompleteInput("truncated NUL-delimited Git output")
    return data[:-1].split(b"\0") if data else []


def path_name(raw):
    try:
        path = raw.decode("utf-8")
    except UnicodeDecodeError as error:
        raise IncompleteInput("Git path is not UTF-8") from error
    if not path or "\t" in path or "\n" in path or "\r" in path:
        raise IncompleteInput("invalid Git path")
    return path


def tree(revision):
    result = {}
    for record in records(git("ls-tree", "-rz", "--full-tree", revision)):
        try:
            metadata, raw_path = record.split(b"\t", 1)
            mode, kind, oid = metadata.split(b" ")
            path = path_name(raw_path)
        except ValueError as error:
            raise IncompleteInput("malformed Git tree entry") from error
        if path in result:
            raise IncompleteInput("duplicate Git tree path")
        result[path] = (mode.decode("ascii"), kind.decode("ascii"), oid.decode("ascii"))
    return result


def diff_entries(base, head):
    fields = records(git("diff", "--raw", "-z", "--find-renames", "--abbrev=40",
                         "--no-ext-diff", "--no-textconv", base, head, "--"))
    entries = []
    index = 0
    while index < len(fields):
        match = RAW_HEADER.fullmatch(fields[index])
        if match is None or index + 1 >= len(fields):
            raise IncompleteInput("malformed or truncated Git diff")
        old_mode, new_mode, old_oid, new_oid, status = match.groups()
        path = path_name(fields[index + 1])
        index += 2
        new_path = None
        if status.startswith((b"R", b"C")):
            if index >= len(fields):
                raise IncompleteInput("truncated renamed Git path")
            new_path = path_name(fields[index])
            index += 1
        entries.append((path, new_path, old_mode.decode("ascii"), new_mode.decode("ascii"),
                        old_oid.decode("ascii"), new_oid.decode("ascii"), status.decode("ascii")))
    return entries


def matches_tree(tree_entry, mode, oid):
    if mode == "000000":
        return tree_entry is None and oid == "0" * 40
    return tree_entry is not None and tree_entry[0] == mode and tree_entry[2] == oid


def classify(base, head):
    if not base or not head or not SHA.fullmatch(base) or not SHA.fullmatch(head):
        return "full-ci", "base and head must be full 40-character commit IDs", []
    try:
        if git("cat-file", "-t", base).strip() != b"commit" or git("cat-file", "-t", head).strip() != b"commit":
            raise IncompleteInput("base and head must name commits")
        base_tree, head_tree = tree(base), tree(head)
        changes = diff_entries(base, head)
        if not changes:
            raise IncompleteInput("empty diff")
        diff_paths = [name for entry in changes for name in entry[:2] if name is not None]
        paths = sorted(set(diff_paths))
        if len(paths) != len(diff_paths):
            raise IncompleteInput("duplicate Git diff path")
        changed_tree_paths = {path for path in base_tree.keys() | head_tree.keys()
                              if base_tree.get(path) != head_tree.get(path)}
        if set(paths) != changed_tree_paths:
            raise IncompleteInput("Git diff does not cover all changed tree paths")
        for path, new_path, old_mode, new_mode, old_oid, new_oid, status in changes:
            if status not in ("A", "M"):
                return "full-ci", f"unsupported change status {status}: {path}", paths
            if not matches_tree(base_tree.get(path), old_mode, old_oid):
                raise IncompleteInput(f"base tree mode or object differs: {path}")
            if not matches_tree(head_tree.get(path), new_mode, new_oid):
                raise IncompleteInput(f"head tree mode or object differs: {path}")
            if path in FACTORY_MARKDOWN:
                if old_mode not in ("000000", "100644") or new_mode != "100644":
                    return "full-ci", f"executable or non-Markdown mode: {path}", paths
            elif path in SKILL_LINKS:
                if old_mode not in ("000000", "120000") or new_mode != "120000":
                    return "full-ci", f"skill link mode changed: {path}", paths
            else:
                return "full-ci", f"path outside exact factory allowlist: {path}", paths
        for path, expected in SKILL_LINKS.items():
            entry = head_tree.get(path)
            if entry is None or entry[0:2] != ("120000", "blob"):
                return "full-ci", f"unverified skill link: {path}", paths
            target_file = f".agents/skills/{path.rsplit('/', 1)[1]}/SKILL.md"
            target = head_tree.get(target_file)
            if target is None or target[0:2] != ("100644", "blob"):
                return "full-ci", f"unverified skill target: {target_file}", paths
            if git("cat-file", "blob", entry[2]) != expected.encode("utf-8"):
                return "full-ci", f"unverified skill link: {path}", paths
        return "factory-only", "all changed paths and in-repo skill links verified", sorted(paths)
    except (IncompleteInput, UnicodeError) as error:
        return "full-ci", str(error), []


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", help="full base commit ID")
    parser.add_argument("--head", help="full head commit ID")
    args = parser.parse_args()
    classification, reason, paths = classify(args.base, args.head)
    print(json.dumps({"classification": classification, "reason": reason, "paths": paths}, sort_keys=True))


if __name__ == "__main__":
    main()
