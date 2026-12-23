#!/usr/bin/env python3
"""Validate the records of one exercise session and report completion with its denominator.

The checker reads one JSON file made from docs/guide/exercises/results-template.json. It
checks form and consistency. It cannot tell whether a session took place.
"""

import argparse
from datetime import date
from pathlib import Path
import re
import runpy
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXERCISES = runpy.run_path(str(HERE / "exercise.py"))["EXERCISES"]
CORPUS = runpy.run_path(str(ROOT / "tests/proof-corpus/corpus.py"))
strict_json, require = CORPUS["strict_json"], CORPUS["require"]
DIAGNOSIS = {"claim-property", "registry-property"}


def count(value):
    return type(value) is int and value >= 0


def positive(value):
    return type(value) in (int, float) and value > 0


def text(value):
    return isinstance(value, str) and 0 < len(value.strip()) <= 2000


def flag(value):
    return type(value) is bool


def iso_date(value):
    try:
        return date.fromisoformat(value) <= date.today()
    except (TypeError, ValueError):
        return False


def optional(valid):
    return lambda value: value is None or valid(value)


def digests(value):
    return isinstance(value, dict) and all(
        isinstance(item, str) and re.fullmatch(r"[0-9a-f]{64}", item) for item in value.values()
    )


def findings(value):
    return isinstance(value, list) and all(
        isinstance(item, dict)
        and item.keys() == {"command", "diagnostic", "problem"}
        and all(map(text, item.values()))
        for item in value
    )


SESSION = {
    "schemaVersion": (lambda value: type(value) is int and value == 1, "1"),
    "date": (iso_date, "the session date as YYYY-MM-DD, not in the future"),
    "commit": (
        lambda value: isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value),
        "the full commit of the checkout",
    ),
    "attemptsStarted": (count, "the number of attempts which started"),
    "attempts": (lambda value: isinstance(value, list) and value, "at least one attempt"),
}
ATTEMPT = {
    "exercise": (lambda value: isinstance(value, str) and value in EXERCISES, "an exercise name"),
    "participant": (
        lambda value: isinstance(value, str) and re.fullmatch(r"[A-Z][0-9]?", value),
        "a letter such as A, never a name",
    ),
    "peopleOnAttempt": (lambda value: count(value) and value > 0, "the number of people"),
    "outsideCompilerTeam": (flag, "true or false"),
    "leanExperience": (
        lambda value: value in ("none", "some", "regular"),
        "none, some or regular",
    ),
    "outcome": (lambda value: value in ("completed", "stopped"), "completed or stopped"),
    "stopReason": (optional(text), "text, or null for a completed attempt"),
    "organiserHints": (count, "the number of hints given"),
    "engineeringMinutes": (positive, "minutes of work, without breaks"),
    "coldCheckSeconds": (optional(positive), "seconds, or null if no check ran"),
    "incrementalCheckSeconds": (optional(positive), "seconds, or null if no check ran"),
    "coldReplayPassed": (optional(flag), "true, false, or null if there was no replay"),
    "diagnosis": (optional(text), "the false clause and why, or null"),
    "artifactSha256": (optional(digests), "file names with SHA-256 digests, or null"),
    "diagnosticsSeen": (count, "the number of different error messages met"),
    "unusableDiagnostics": (findings, "a list with command, diagnostic and problem"),
}


def check_fields(value, fields, where):
    require(isinstance(value, dict), f"{where}: expected an object")
    require(value.keys() == fields.keys(), f"{where}: expected exactly {', '.join(fields)}")
    for name, (valid, wanted) in fields.items():
        require(valid(value[name]), f"{where}.{name}: expected {wanted}")


def expected_artifacts(exercise):
    entries = {"Voucher": "redeem", "Booth": "sell", "Quota": "take"}
    return {
        f"{contract}.{entries[contract]}.{kind}"
        for contract in EXERCISES[exercise].get("contracts", [])
        for kind in ("zkir", "impact.json")
    }


def check_completed(attempt, where):
    require(attempt["stopReason"] is None, f"{where}.stopReason: a completed attempt has none")
    for name in ("coldCheckSeconds", "incrementalCheckSeconds", "coldReplayPassed"):
        require(attempt[name] is not None, f"{where}.{name}: a completed attempt needs this")
    require(
        attempt["coldReplayPassed"], f"{where}: a failed cold replay is not a completed attempt"
    )
    artifacts = attempt["artifactSha256"] or {}
    expected = expected_artifacts(attempt["exercise"])
    require(
        artifacts.keys() == expected,
        f"{where}.artifactSha256: expected {', '.join(sorted(expected)) or 'null'}",
    )
    if attempt["exercise"] in DIAGNOSIS:
        require(attempt["diagnosis"], f"{where}.diagnosis: this exercise needs one")


def check_attempt(attempt, where):
    check_fields(attempt, ATTEMPT, where)
    require(
        len(attempt["unusableDiagnostics"]) <= attempt["diagnosticsSeen"],
        f"{where}: more unusable diagnostics than diagnostics seen",
    )
    if attempt["outcome"] == "completed":
        check_completed(attempt, where)
    else:
        require(attempt["stopReason"], f"{where}.stopReason: say why the attempt stopped")


def validate(session):
    check_fields(session, SESSION, "session")
    for index, attempt in enumerate(session["attempts"]):
        check_attempt(attempt, f"attempts[{index}]")
    require(
        session["attemptsStarted"] == len(session["attempts"]),
        "attemptsStarted: record every attempt, including those which stopped",
    )
    pairs = [(row["exercise"], row["participant"]) for row in session["attempts"]]
    require(len(set(pairs)) == len(pairs), "one participant has two records for one exercise")


def summary(session):
    for exercise in EXERCISES:
        rows = [row for row in session["attempts"] if row["exercise"] == exercise]
        if not rows:
            continue
        outside = [row for row in rows if row["outsideCompilerTeam"]]
        done = [row for row in rows if row["outcome"] == "completed"]
        unaided = [row for row in done if row in outside and row["organiserHints"] == 0]
        seen = sum(row["diagnosticsSeen"] for row in rows)
        unusable = sum(len(row["unusableDiagnostics"]) for row in rows)
        print(
            f"{exercise}: completed {len(done)} of {len(rows)}, "
            f"outside the compiler team and without hints {len(unaided)} of {len(outside)}, "
            f"unusable diagnostics {unusable} of {seen}"
        )
    print("The records are well formed. This checker does not confirm that the session took place.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("session", type=Path)
    try:
        session = strict_json(parser.parse_args().session.read_bytes(), "session")
        validate(session)
    except (OSError, ValueError) as error:
        sys.exit(f"results: {error}")
    summary(session)


if __name__ == "__main__":
    main()
