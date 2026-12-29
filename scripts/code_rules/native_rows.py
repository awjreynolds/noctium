"""Check the revision of each changed native result independently of its neighbours."""

from collections.abc import Iterator
from functools import cache
import hashlib
import json
from pathlib import Path
import re

from code_rules.hits import Hit
from code_rules.tools import output
from code_rules.withdrawn_rows import correction_matches, domain_withdrawal, host_split, published_row
from code_rules.withdrawn_rows import load as load_withdrawals
from code_rules.withdrawn_rows import problems as withdrawal_problems
from native_220_receipts import digest_content
from paused_hosts import paused

TABLE = "docs/compatibility/native-220.json"
RECIPES = "docs/compatibility/native-220-recipes.json"
RECORDS = {f"docs/compatibility/native-{name}.json"
           for name in ("observations", "collections", "language", "sums", "values")}
WITHDRAWALS = "scripts/code_rules/withdrawn-rows.json"


def native_row_hits(root: Path, base: str, corrections=None) -> Iterator[Hit]:
    """A changed accepted row needs the reviewed wording, checks and inputs of its own run."""
    manifest_path = root / WITHDRAWALS
    withdrawals = load_withdrawals(root, base) if manifest_path.is_file() else {
        "baseRevision": base, "acceptedBaseRevisions": [], "rows": {}
    }

    @cache
    def read(revision, name):
        if revision is None:
            return json.loads((root / name).read_bytes())
        return json.loads(output(["git", "show", f"{revision}:{name}"], root, (0,)))

    @cache
    def rows(revision):
        return {row["id"]: row for row in read(revision, TABLE)["rows"]}

    for reason in withdrawal_problems(base, rows(base), rows(None), withdrawals):
        yield Hit("relabelled-record", TABLE, 1, reason)

    def subject(revision, key, record, *, replay=False):
        row = rows(revision).get(key, {})
        command = row["check"] if "check" in row else read(revision, RECIPES)["commands"].get(key)
        seen = read(revision, record)["observations"].get(key, {})
        if replay and row.get("status") == "needs evidence":
            planned = read(revision, RECIPES).get("replayChecks", {}).get(key)
            if planned is not None:
                seen = {**seen, "checks": planned}
        if replay and "checks" in seen:
            seen = {**seen, "checks": [name for name in seen["checks"] if not paused(name)]}
        return ({k: v for k, v in row.items() if k not in ("status", "result", "check")}, command,
                {k: v for k, v in seen.items() if k not in ("subjectSha256", "passed")})

    @cache
    def ancestor(revision):
        return re.fullmatch("[0-9a-f]{40}", revision) and output(
            ["git", "merge-base", revision, "HEAD"], root, (0,)).strip() == revision

    @cache
    def digest(name, test):
        path = root / name
        if not path.resolve().is_relative_to(root.resolve()):
            return object()
        if test:
            return digest_content(path)
        return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None

    def problem(key, row):
        previous = rows(base).get(key, {})
        old = previous.get("result") or {}
        result = row.get("result") or {}
        record = result.get("record")
        if record not in RECORDS:
            return "missing result record"
        current = read(None, record)
        seen = current["observations"].get(key, {})
        observed = read(base, record)["observations"].get(key, {})
        if key in withdrawals.get("corrections", {}):
            if not correction_matches(withdrawals, base, previous, observed, read(base, RECIPES),
                                      row, seen, read(None, RECIPES)):
                return "open correction differs from its old or new text, result or checks"
            if corrections is not None:
                corrections.setdefault(record, set()).add(key)
            return None
        unchanged = seen in (observed, {**observed, "passed": False})
        if unchanged:
            before, now = subject(base, key, record)[1], subject(None, key, record)[1]
            if (host_split(base, previous, row) and now == before
                    or domain_withdrawal(withdrawals, base, previous, row, before, now)):
                return None
        if (key in withdrawals["rows"] and row["status"] == withdrawals["rows"][key]["withdrawnStatus"]
                and published_row(row) == {**previous, "status": row["status"]}
                and subject(None, key, record)[1:] == subject(base, key, record)[1:]
                and unchanged):
            return None
        if published_row(row) == previous and unchanged and (
                subject(None, key, record)[1:] == subject(base, key, record)[1:]):
            return None
        if seen.get("passed") is not (row["status"] == "accepted"):
            return "observation disagrees with status"
        if row["status"] == "needs evidence" and result == old and row["status"] != previous.get("status"):
            return "credit loss has no withdrawal entry"
        revision = result.get("revision")
        if not revision or revision == old.get("revision") or revision != current.get("revision"):
            return "missing or stale run revision"
        if not ancestor(revision) or subject(revision, key, record, replay=True) != subject(None, key, record):
            return "text, command or checks differ from the run"
        if any(result.get(field) != seen.get(field) for field in ("positive", "negative")):
            return "outcome differs from observation"
        for field in ("files", "testFiles"):
            files = result.get(field)
            if not files or not isinstance(files, dict):
                return f"missing {field}"
            for name, expected in files.items():
                if (field == "files" and not expected) or digest(name, field == "testFiles") != expected:
                    return f"stale {field} digest for {name}"
        return None

    for key, row in rows(None).items():
        if reason := problem(key, row):
            yield Hit("relabelled-record", TABLE, 1, f"{key}: {reason}")
