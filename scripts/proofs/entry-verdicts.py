"""List the example contracts, or write a table of what the whole-call check says of them."""

from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
CONTRACT = re.compile(r"^[^\S\n]*noctium_contract\s", re.MULTILINE)


def tracked(root: Path) -> list[str]:
    """Return the Lean files below examples/ that Git tracks."""
    listed = subprocess.run(["git", "ls-files", "-z", "--", "examples/*.lean"], cwd=root,
                            capture_output=True, check=True, text=True).stdout
    return [name for name in listed.split("\0") if name]


def contracts(root: Path, names: list[str]) -> list[str]:
    """Return the files that declare a contract. A listed file must exist."""
    absent = [name for name in names if not (root / name).is_file()]
    if absent:
        raise ValueError(f"tracked examples are missing: {', '.join(absent)}")
    found = [name for name in names if CONTRACT.search((root / name).read_text())]
    if not found:
        raise ValueError(f"none of {len(names)} tracked examples declares a contract")
    return found


def read(directory: Path, names: list[str]) -> list[dict]:
    """Read one JSON line for each entry. The verdicts of a source carry its position."""
    return [
        {"source": name, **json.loads(line)}
        for index, name in enumerate(names)
        for line in (directory / str(index)).read_text().splitlines()
    ]


def explain(row: dict) -> str:
    """Name the first detected reason, or say that only the failing part is known."""
    if row["check"]:
        return ""
    return row["reasons"][0] if row["reasons"] else f"unexplained, stops at: {row['stopsAt']}"


def table(rows: list[dict]) -> str:
    """Return the verdicts, then the entries that each detected reason belongs to."""
    lines = [
        "| Source | Contract | Entry | Check | First detected reason | Reasons | Check stops at |",
        "| --- | --- | --- | --- | --- | --- | --- |",
    ]
    for row in rows:
        cells = (row["source"], row["contract"], row["entry"], str(row["check"]).lower(),
                 explain(row), str(len(row["reasons"])), row["stopsAt"] or "")
        lines.append("| " + " | ".join(cells) + " |")
    refused = [row for row in rows if not row["check"]]
    unexplained = sum(not row["reasons"] for row in refused)
    present, first, sole, kinds = Counter(), Counter(), Counter(), Counter()
    for row in refused:
        reasons = row["reasons"]
        present.update(reasons)
        first.update(reasons[:1])
        if len(reasons) == 1:
            sole.update(reasons)
        found = {reason.split()[0] for reason in reasons}
        if len(found) == 1:
            kinds.update(found)
    lines += ["", f"{len(rows)} entries: {len(rows) - len(refused)} true, {len(refused)} false, "
              f"{unexplained} of them unexplained.", "",
              "| Reason | Entries that have it | First detected reason | Sole detected reason |",
              "| --- | --- | --- | --- |"]
    lines += [f"| {reason} | {count} | {first[reason]} | {sole[reason]} |"
              for reason, count in present.most_common()]
    lines += ["", "| Kind of form | Entries with detected reasons of this kind only |",
              "| --- | --- |"]
    lines += [f"| {kind} | {count} |" for kind, count in kinds.most_common()]
    return "\n".join(lines)


def main(arguments: list[str]) -> None:
    """Run `sources`, or `table VERDICTS SOURCES`."""
    try:
        match arguments:
            case ["sources"]:
                print("\0".join(contracts(ROOT, tracked(ROOT))), end="\0")
            case ["table", verdicts, sources]:
                names = Path(sources).read_text().split("\0")[:-1]
                print(table(read(Path(verdicts), names)))
            case _:
                raise ValueError("usage: entry-verdicts.py sources | table VERDICTS SOURCES")
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"entry-verdicts.py: {error}")


if __name__ == "__main__":
    main(sys.argv[1:])
