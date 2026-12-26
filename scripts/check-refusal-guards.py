#!/usr/bin/env python3
"""Refuse a Lean message guard that accepts any message.

`#guard_msgs (substring := true)` compares messages with the doc comment before it. Without a
`/-- ... -/` comment, or with an empty one, the expected text is empty. Every message contains the
empty text, so the test passes even when the compiler accepts the source.
"""

from __future__ import annotations

from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
GUARD = re.compile(r"^[ \t]*#guard_msgs\b(?P<options>(?:\s*\([^)]*\))*)\s+in\b", re.MULTILINE)
SUBSTRING = re.compile(r"\(\s*substring\s*:=\s*true\s*\)")
SEVERITY = re.compile(r"^(?:error|warning|info|trace)(?:\([\w.]+\))?:")


def expected_text(before: str) -> str | None:
    """Return the doc comment that ends the given source, or None."""
    before = before.rstrip()
    start = before.rfind("/-")
    if not before.endswith("-/") or not before.startswith("/--", start):
        return None
    return before[start + 3:-2].strip()


def weak_guards(source: str) -> list[tuple[int, str]]:
    """List the line and the fault of each substring guard that accepts any message."""
    found = []
    for guard in GUARD.finditer(source):
        if not SUBSTRING.search(guard["options"]):
            continue
        line = source.count("\n", 0, source.index("#guard_msgs", guard.start())) + 1
        text = expected_text(source[:guard.start()])
        if text is None:
            found.append((line, "has no doc comment `/-- ... -/` directly before it"))
        elif not SEVERITY.sub("", text).strip():
            found.append((line, "has a doc comment without a message"))
    return found


def main() -> None:
    listed = subprocess.run(["git", "ls-files", "-z", "*.lean"], cwd=ROOT, text=True, check=True,
                            capture_output=True).stdout.split("\0")
    files = [name for name in listed if name and (ROOT / name).is_file()]
    if not files:
        sys.exit("found no Lean files")
    faults = [f"{name}:{line}: #guard_msgs (substring := true) {fault}" for name in files
              for line, fault in weak_guards((ROOT / name).read_text())]
    if faults:
        sys.exit("\n".join([*faults, "Such a guard accepts any message and no message."]))
    print(f"every substring guard in {len(files)} Lean files names its message")


if __name__ == "__main__":
    main()
