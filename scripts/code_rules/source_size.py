"""Refuse a hand-written source file that is too large to load in one read."""

from __future__ import annotations

from collections.abc import Iterator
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
