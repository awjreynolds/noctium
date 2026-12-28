"""Refuse a hand-written source file that is too large to load in one read."""

from __future__ import annotations

from collections.abc import Iterator, Mapping
from pathlib import Path

from code_rules.hits import Hit
from code_rules.sources import CODE, generated_binding

RULE = "oversized-file"
LIMIT = 50_000


def size_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each hand-written source file over the limit. Its count is its size in bytes."""
    for name in files:
        path = root / name
        if not name.endswith(CODE) or generated_binding(path):
            continue
        size = path.stat().st_size
        if size > LIMIT:
            yield Hit(RULE, name, 1, f"{size:,} bytes, the limit is {LIMIT:,}", size)


def grown_files(
    before: Mapping[str, Mapping[str, int]], now: Mapping[str, Mapping[str, int]]
) -> list[str]:
    """Describe each file whose listed size rose since the merge base."""
    return [
        f"{path}: listed at {rules[RULE]:,} bytes, {before[path][RULE]:,} at the merge base."
        for path, rules in sorted(now.items())
        if RULE in rules and rules[RULE] > before.get(path, {}).get(RULE, rules[RULE])
    ]
