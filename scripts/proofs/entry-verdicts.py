"""Write a table of the verdicts of the whole-call check on the example entries."""

from collections import Counter
import json
from pathlib import Path
import sys


def read(directory: Path) -> list[dict]:
    """Read one JSON line for each entry, with the source file that declares it."""
    return [
        {"source": path.name.replace(":", "/"), **json.loads(line)}
        for path in sorted(directory.iterdir())
        for line in path.read_text().splitlines()
    ]


def explain(row: dict) -> str:
    """Name the first refused form, or say that only the failing part is known."""
    if row["check"]:
        return ""
    return row["reasons"][0] if row["reasons"] else f"unexplained, stops at: {row['stopsAt']}"


def table(rows: list[dict]) -> str:
    """Return the verdicts, then the entries that each reason blocks, alone or with others."""
    lines = [
        "| Source | Contract | Entry | Check | First refused form | Reasons | Check stops at |",
        "| --- | --- | --- | --- | --- | --- | --- |",
    ]
    for row in rows:
        cells = (row["source"], row["contract"], row["entry"], str(row["check"]).lower(),
                 explain(row), str(len(row["reasons"])), row["stopsAt"] or "")
        lines.append("| " + " | ".join(cells) + " |")
    present, first, alone = Counter(), Counter(), Counter()
    for row in rows:
        reasons = [] if row["check"] else row["reasons"] or [explain(row)]
        present.update(reasons)
        first.update(reasons[:1])
        if len(reasons) == 1:
            alone.update(reasons)
    accepted = sum(row["check"] for row in rows)
    lines += ["", f"{len(rows)} entries: {accepted} true, {len(rows) - accepted} false.", "",
              "| Reason | Entries that have it | It is the first | It is the only one |",
              "| --- | --- | --- | --- |"]
    lines += [f"| {reason} | {count} | {first[reason]} | {alone[reason]} |"
              for reason, count in present.most_common()]
    kinds = Counter(
        next(iter(found)) for row in rows
        if len(found := {reason.split()[0] for reason in row["reasons"]}) == 1
    )
    lines += ["", "| Kind of form | Entries with reasons of this kind only |", "| --- | --- |"]
    lines += [f"| {kind} | {count} |" for kind, count in kinds.most_common()]
    return "\n".join(lines)


if __name__ == "__main__":
    print(table(read(Path(sys.argv[1]))))
