#!/usr/bin/env python3
"""Compare the pinned linked escrow sequence with fresh source and decoded traces."""

import argparse
from hashlib import sha256
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
FIXTURE = ROOT / "tests/fixtures/escrow-linked-reduced-sequence.json"
PIN = "9585b4b3a3bb94ed58ab0b9ee84bf638c3613668b722225532fc4bf3fd4975ed"
FIELDS = ("accepted", "used", "locked", "credited", "payee")
MAX_REPORT = 16 * 1024


class Failure(Exception):
    def __init__(self, classification, boundary, **details):
        self.report = {"status": "failed", "classification": classification,
                       "boundary": boundary, **details}


def read(path, boundary):
    try:
        if path.is_file():
            with path.open("rb") as stream:
                raw = stream.read(MAX_REPORT + 1)
            if len(raw) <= MAX_REPORT:
                return raw
    except OSError:
        pass
    raise Failure("infrastructure", boundary)


def unique_keys(pairs):
    record = dict(pairs)
    if len(record) != len(pairs):
        raise ValueError("duplicate JSON key")
    return record


def decode(raw, boundary):
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_keys)
    except (ValueError, RecursionError):
        raise Failure("infrastructure", boundary) from None


def read_expected(path):
    raw = read(path, "fixture")
    if sha256(raw).hexdigest() != PIN:
        raise Failure("policy-change", "fixture")
    record = decode(raw, "fixture")
    try:
        registry = record["initial"]["registry"]
        vault = record["initial"]["vault"]
        unchanged = {"accepted": False, "used": registry["used"],
                     **{field: vault[field] for field in FIELDS[2:]}}
        expected = record["steps"]
        if (record["version"] == 1 and len(expected) == 3 and expected[0] == unchanged
                and record["inputs"]["orderedChildCommitments"] == [52, 51, 51]):
            return expected
    except (LookupError, TypeError):
        pass
    raise Failure("infrastructure", "fixture")


def compare(expected, actual, boundary):
    if type(actual) is not list:
        raise Failure("infrastructure", boundary, field="traceLength")
    for index, (row, observed) in enumerate(zip(expected, actual), 1):
        if type(observed) is not dict or observed.keys() != set(FIELDS):
            raise Failure("infrastructure", boundary, step=index, field="schema")
        for field in FIELDS:
            value = observed[field]
            if type(value) is not type(row[field]) or (type(value) is int and value < 0):
                raise Failure("infrastructure", boundary, step=index, field=field)
            if value != row[field]:
                raise Failure("observation", boundary, step=index, field=field,
                              expectedPrefix=expected[:index])
    if len(actual) != len(expected):
        raise Failure("infrastructure", boundary, step=min(len(expected), len(actual)) + 1,
                      field="traceLength")


def compare_reports(expected, reports):
    differences = []
    for boundary, path in reports:
        try:
            compare(expected, decode(read(path, boundary), boundary), boundary)
        except Failure as error:
            differences.append(error)
    if differences:
        raise min(differences, key=lambda error: error.report.get("step", 0))


def retry_control(expected, reduced):
    differences = []
    for rows in (expected, reduced):
        altered = [*rows[:-1], rows[-1] | {"accepted": True}]
        try:
            compare(rows, altered, "altered-policy")
        except Failure as error:
            report = error.report
            if (report["classification"], report.get("step"), report.get("field")) != (
                    "observation", len(rows), "accepted"):
                raise
            differences.append(report)
        else:
            raise Failure("missing-counterexample", "altered-policy")
    full, shorter = differences
    return {"case": "accept-retry", "firstStep": full["step"], "field": full["field"],
            "reducedFirstStep": shorter["step"], "reducedExpectedPrefix": shorter["expectedPrefix"]}


def review(fixture, full, reduced):
    expected = read_expected(fixture)
    compare_reports(expected, full)
    # The first refusal preserves the initial state. Check a fresh replay
    # starting there with only the original second and third calls.
    reduced_expected = expected[1:]
    compare_reports(reduced_expected, reduced)
    return {"status": "passed", "fixtureSha256": PIN, "checkedSteps": len(expected),
            "checkedReducedSteps": len(reduced_expected),
            "retryControl": retry_control(expected, reduced_expected),
            "scope": "public linked escrow projection"}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--fixture", type=Path, default=FIXTURE)
    for name in ("source", "decoded", "reduced-source", "reduced-decoded"):
        parser.add_argument(f"--{name}-trace", type=Path, required=True)
    args = parser.parse_args()
    try:
        report = review(
            args.fixture,
            (("source", args.source_trace), ("decoded", args.decoded_trace)),
            (("reduced-source", args.reduced_source_trace), ("reduced-decoded", args.reduced_decoded_trace)),
        )
    except Failure as error:
        report = error.report
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
