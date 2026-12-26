#!/usr/bin/env python3
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from collections.abc import Iterator
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = Path("scripts/live-record-runs.json")
TRANSACTION = re.compile(
    r"(?i)(transactions?|transactionids?|extrinsics?|extrinsichash(es)?|extrinsicblake2b256"
    r"|intentids?|tx|txhash(es)?|txid)$"
)
TRANSACTIONS = re.compile(r"(?i)(transactionids|extrinsichashes|intentids|txhashes)$")
LIVE = re.compile(
    r"(?i)^(genesis|nodeimage|finalized)$|extrinsic|heights?$"
    r"|(block|finalized|inclusion|observed)(hash(es)?|head)$"
)
ADDRESS = re.compile(r"(?i)(address|contract)$")
VALUE = re.compile(r"(?<![0-9a-fA-F])[0-9a-fA-F]{64}(?![0-9a-fA-F])")
KINDS = ("run", "address")


def is_transaction(keys: tuple[str, ...]) -> bool:
    *_, parent, last = ("", "", *keys)
    return (
        TRANSACTION.search(last) is not None
        or TRANSACTIONS.search(parent) is not None
        or (last == "hash" and TRANSACTION.search(parent) is not None)
    )


def is_live(item: object, key: str = "") -> bool:
    if isinstance(item, dict):
        return any(is_live(value, name) for name, value in item.items())
    if isinstance(item, list):
        return any(is_live(value, key) for value in item)
    return LIVE.search(key) is not None and type(item) in (int, str)


def mentions(
    item: object, above: tuple[str, ...], below: tuple[str, ...] = ()
) -> Iterator[tuple[tuple[str, ...], str]]:
    if isinstance(item, dict):
        for key, value in item.items():
            yield from mentions(value, above, (*below, key))
    elif isinstance(item, list):
        for value in item:
            yield from mentions(value, above, below)
    elif isinstance(item, str) and is_transaction((*above, *below)):
        for value in VALUE.findall(item):
            yield below, value.lower()


def repeats(item: object, keys: tuple[str, ...] = (), place: tuple[str, ...] = ()) -> set[str]:
    if isinstance(item, dict):
        parts = [(key, value, (*keys, key)) for key, value in item.items()]
        receipts = [part for part in parts if isinstance(part[1], dict)]
    elif isinstance(item, list):
        parts = receipts = [(str(number), value, keys) for number, value in enumerate(item)]
    else:
        return set()
    holders: dict[tuple[tuple[str, ...], str], list[str]] = {}
    for name, value, above in receipts:
        for mention in set(mentions(value, above)):
            holders.setdefault(mention, []).append(name)
    found = {
        "/".join((*place, f"{first}={second}"))
        for names in holders.values()
        for first, second in combinations(names, 2)
    }
    for name, value, above in parts:
        found |= repeats(value, above, (*place, name))
    return found


class Record:
    def __init__(self, name: str, raw: bytes) -> None:
        self.name = name
        self.text = raw.decode()
        self.digest = hashlib.sha256(raw).hexdigest()
        self.values: set[str] = set()
        self.transactions: set[str] = set()
        self.addresses: set[str] = set()
        value = json.loads(raw)
        self.read(value, ())
        self.repeats = repeats(value)
        self.live = is_live(value)

    def read(self, item: object, keys: tuple[str, ...]) -> None:
        if isinstance(item, dict):
            for key, value in item.items():
                self.read(key, ())
                self.read(value, (*keys, key))
        elif isinstance(item, list):
            for value in item:
                self.read(value, keys)
        elif isinstance(item, str):
            for found in VALUE.findall(item):
                self.add(found.lower(), keys)

    def add(self, value: str, keys: tuple[str, ...]) -> None:
        self.values.add(value)
        if is_transaction(keys):
            self.transactions.add(value)
        elif keys and ADDRESS.search(keys[-1]):
            self.addresses.add(value)

    def names(self, other: Record) -> bool:
        return other.name in self.text or other.digest in self.text


def tracked(root: Path) -> list[Record]:
    listed = subprocess.run(
        ["git", "ls-files", "-z", "--", "*.json"],
        cwd=root,
        capture_output=True,
        text=True,
        check=True,
    ).stdout.split("\0")
    return [
        Record(name, (root / name).read_bytes())
        for name in listed
        if name and Path(name) != ALLOWED and (root / name).is_file()
    ]


def shared(records: list[Record]) -> dict[tuple[str, str], str]:
    holders: dict[str, list[Record]] = {}
    for record in records:
        for value in record.values:
            holders.setdefault(value, []).append(record)
    found: dict[tuple[str, str], str] = {}
    for value, group in holders.items():
        for first, second in combinations(sorted(group, key=lambda item: item.name), 2):
            pair = (first.name, second.name)
            if value in first.transactions | second.transactions:
                found[pair] = "run"
            elif first.transactions and second.transactions:
                if value in first.addresses & second.addresses:
                    found.setdefault(pair, "address")
    return found


def allowed_pairs(entries: list[dict]) -> dict[tuple[str, str], str]:
    pairs: dict[tuple[str, str], str] = {}
    for entry in entries:
        first, second = entry["records"]
        pair = (first, second)
        if first >= second or pair in pairs:
            raise SystemExit(f"{ALLOWED}: {first} and {second} are out of order or listed twice")
        if entry["shares"] not in KINDS or not entry["reason"].strip():
            raise SystemExit(f"{ALLOWED}: {first} and {second} need a kind and a reason")
        pairs[pair] = entry["shares"]
    return pairs


def allowed_repeats(entries: list[dict]) -> dict[str, set[str]]:
    places: dict[str, set[str]] = {}
    for entry in entries:
        if not entry["reason"].strip() or not entry["places"]:
            raise SystemExit(f"{ALLOWED}: {entry['records']} need places and a reason")
        for name in entry["records"]:
            if name in places:
                raise SystemExit(f"{ALLOWED}: the repeats of {name} are listed twice")
            places[name] = set(entry["places"])
    return places


def pair_faults(
    records: list[Record], allowed: dict[tuple[str, str], str]
) -> dict[tuple[str, ...], str]:
    by_name = {record.name: record for record in records}
    found = shared(records)
    result: dict[tuple[str, ...], str] = {}
    for pair, kind in found.items():
        first, second = (by_name[name] for name in pair)
        text = f"{first.name} and {second.name}"
        what = "transaction" if kind == "run" else "contract address"
        if pair not in allowed:
            result[pair] = f"{text} hold the same {what}"
        elif allowed[pair] != kind:
            result[pair] = f"{text} are listed for a shared {allowed[pair]}, found {kind}"
        elif kind == "run" and not (first.names(second) or second.names(first)):
            result[pair] = f"{text} share a run, and neither names the other"
    for pair in allowed.keys() - found.keys():
        result[pair] = f"{pair[0]} and {pair[1]} are listed and share nothing"
    return result


def repeat_faults(records: list[Record], allowed: dict[str, set[str]]) -> list[str]:
    result = []
    found = {record.name: record.repeats for record in records if record.repeats}
    for name in sorted(found.keys() | allowed.keys()):
        here, listed = found.get(name, set()), allowed.get(name, set())
        result += [f"{name} holds one transaction twice at {p}" for p in sorted(here - listed)]
        result += [f"{name} repeats nothing at the listed {p}" for p in sorted(listed - here)]
    return result


def hidden_faults(records: list[Record], allowed: dict[str, str]) -> list[str]:
    found = {record.name for record in records if record.live and not record.transactions}
    named = {name for name, reason in allowed.items() if reason.strip()}
    return [
        *(f"{name} is a live record without a known transaction" for name in sorted(found - named)),
        *(f"{name} is listed without a need" for name in sorted(allowed.keys() - found)),
    ]


def faults(records: list[Record], listed: dict, *, before_chrome: bool = False) -> list[str]:
    pairs = pair_faults(records, allowed_pairs(listed["pairs"]))
    result = repeat_faults(records, allowed_repeats(listed["repeats"]))
    result += hidden_faults(records, listed["withoutTransaction"])
    if before_chrome:
        digests = {record.name: record.digest for record in records}
        waiting = listed["beforeChrome"]
        for name, digest in sorted(waiting.items()):
            if digests.get(name) != digest:
                result.append(f"{name} is not the old Chrome record")
        for pair in combinations(sorted(waiting), 2):
            if pairs.pop(pair, None) is None:
                result.append(f"{pair[0]} and {pair[1]} no longer wait for a Chrome run")
    return [*result, *(text for _, text in sorted(pairs.items()))]


def main() -> None:
    parser = argparse.ArgumentParser(description="Refuse two live records that share one run.")
    parser.add_argument(
        "--before-chrome",
        action="store_true",
        help="expect the old Chrome records, and only them, to share a run",
    )
    before_chrome = parser.parse_args().before_chrome
    records = tracked(ROOT)
    runs = [record for record in records if record.transactions]
    if not runs:
        sys.exit("found no record with a transaction")
    listed = json.loads((ROOT / ALLOWED).read_text())
    if found := faults(records, listed, before_chrome=before_chrome):
        sys.exit("\n".join(found))
    waiting = f", {len(listed['beforeChrome'])} records wait for Chrome" if before_chrome else ""
    print(f"{len(runs)} records with a transaction, no unlisted shared run{waiting}")


if __name__ == "__main__":
    main()
