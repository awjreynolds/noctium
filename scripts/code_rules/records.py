"""Refuse a record that calls a run with a simulator, mock or stand-in live."""

from __future__ import annotations

from collections.abc import Iterator
import json
from pathlib import Path
import re

from code_rules.hits import Hit

STAND_IN = re.compile(r"simulat|\bmock|\bstand-?in|\bfake|\bstub", re.IGNORECASE)
DEVICE = re.compile(r"\biOS(?: [\d.]+)? simulator|swift-ios-simulator", re.IGNORECASE)
NETWORK_KEYS = ("network", "networkId", "chain")


def objects(value: object) -> Iterator[dict]:
    """Yield every JSON object, outer objects first."""
    if isinstance(value, dict):
        yield value
        value = list(value.values())
    if isinstance(value, list):
        for child in value:
            yield from objects(child)


def words(value: object) -> Iterator[str]:
    """Yield every key and string value below a JSON value."""
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for key, child in value.items():
            yield key
            yield from words(child)
    elif isinstance(value, list):
        for child in value:
            yield from words(child)


def claims_live(record: dict) -> bool:
    """Tell whether an object says that its run used a real network."""
    named = any(isinstance(record.get(key), str) for key in NETWORK_KEYS)
    return record.get("live") is True or named


def record_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each live record that also names a stand-in."""
    for path in files:
        text = (root / path).read_text()
        if not STAND_IN.search(text):
            continue
        for record in objects(json.loads(text)):
            named = [word for word in words(record) if STAND_IN.search(DEVICE.sub("", word))]
            if claims_live(record) and named:
                yield Hit("stand-in", path, 1, f"a live record names {named[0][:80]!r}")


def finality_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Refuse a finalized head paired with the transaction's inclusion height."""
    mixed = re.compile(
        r'"finalizedHeight"\s*:\s*(\w+)\.height\b[^{}]*?"finalizedHash"\s*:\s*\1\.finalized_hash\b'
    )
    for name in files:
        text = (root / name).read_text()
        for match in mixed.finditer(text):
            yield Hit("finality-height", name, text.count("\n", 0, match.start()) + 1, match[0])
