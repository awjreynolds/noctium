"""Divide the planted faults over machines, and join the records of all parts into the answer of one run."""

import hashlib
import json
from pathlib import Path
import platform
import re

CAUGHT, NO_EFFECT, MISSED = "caught", "no effect", "missed"
FIELDS = {"part", "of", "names", "subject", "faults", "suites", "finished"}
MANIFEST = "library.json"
COMPILED = ("Noctium", "contracts")
CHECKING = ("tests", "proofs")


class Refused(ValueError):
    """The parts do not add up to one run."""


def parse_part(text):
    """Read I/N and return both numbers."""
    match = re.fullmatch(r"([1-9]\d*)/([1-9]\d*)", text)
    if not match or int(match[1]) > int(match[2]):
        raise Refused(f"part {text!r} is not I/N with I from 1 to N")
    return int(match[1]), int(match[2])


def divide(keys, count):
    """Deal the faults in turn. Neighbours in the catalogue cost about the same, so the parts do too."""
    if len(set(keys)) != len(keys):
        raise Refused("a fault is selected twice")
    if count > len(keys):
        raise Refused(f"{count} parts for {len(keys)} faults")
    return [keys[first::count] for first in range(count)]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def digest_of(files):
    rows = (f"{path.as_posix()} {digest(path)}\n" for path in sorted(set(files)) if path.is_file())
    return hashlib.sha256("".join(rows).encode()).hexdigest()


def lean_files(folders):
    return [path for folder in folders for path in Path(folder).rglob("*.lean")]


def library_sources():
    """Return one digest of all that decides the compiled library."""
    return digest_of([Path("lean-toolchain"), *lean_files(COMPILED)])


def subject():
    """Return one digest of all sources, tests and fault tables that decide the answers."""
    scripts = [*Path("scripts").glob("*mutation*"), *Path("scripts").glob("*.py")]
    return digest_of([Path("lean-toolchain"), *lean_files(COMPILED + CHECKING), *scripts])


def machine():
    return f"{platform.system()} {platform.machine()}"


def compiled(base):
    return {path.relative_to(base).as_posix(): digest(path) for path in sorted(base.rglob("*.olean"))}


def write_library(base):
    """Bind a library that was built just now to its sources."""
    record = {"sources": library_sources(), "machine": machine(), "modules": compiled(base)}
    (base / MANIFEST).write_text(json.dumps(record, indent=1) + "\n")


def check_library(base, needed):
    """Refuse a library from other sources or another machine, or with a changed or missing module."""
    path = base / MANIFEST
    if not path.is_file():
        raise Refused(f"{base} was not made by --prepare")
    record = json.loads(path.read_text())
    if record["sources"] != library_sources() or record["machine"] != machine():
        raise Refused(f"{base} was made from other sources or on another kind of machine")
    if record["modules"] != compiled(base):
        raise Refused(f"{base} was changed after --prepare")
    if absent := [str(module) for module in needed if f"{module}.olean" not in record["modules"]]:
        raise Refused(f"{base} lacks {', '.join(absent)}")


class Record:
    """What one part did. The file is complete after every fault, so a stopped part shows how far it came."""

    def __init__(self, path, part, count, names):
        if path.exists():
            raise Refused(f"{path} exists already")
        self.path = path
        self.content = {"part": part, "of": count, "names": names, "subject": subject(),
                        "faults": {}, "suites": [], "finished": False}
        self.write()

    def write(self):
        fresh = self.path.with_suffix(".new")
        fresh.write_text(json.dumps(self.content, indent=1, ensure_ascii=False) + "\n")
        fresh.replace(self.path)

    def fault(self, key, result, answer):
        self.content["faults"][key] = {"result": result, "answer": answer}
        self.write()

    def suite(self, name):
        self.content["suites"].append(name)
        self.write()

    def finish(self):
        self.content["finished"] = True
        self.write()


def read_record(path):
    """Read one record and refuse it when a field is missing, unknown or of another kind."""
    try:
        record = json.loads(path.read_text())
        shape = (record.keys() == FIELDS and type(record["part"]) is int and type(record["of"]) is int
                 and type(record["finished"]) is bool
                 and type(record["suites"]) is list and all(type(suite) is str for suite in record["suites"])
                 and all(row.keys() == {"result", "answer"} and type(row["answer"]) is str
                         for row in record["faults"].values()))
    except (ValueError, AttributeError, TypeError, KeyError) as error:
        raise Refused(f"{path.name} is no record: {error}") from error
    if not shape:
        raise Refused(f"{path.name} is no record")
    return record


def record_problems(record, expected, names, silent, suite_for, sources):
    """Compare one record with the faults that its part has to run."""
    label = f"part {record['part']}"
    problems = []
    if record["names"] != names:
        problems.append(f"{label} ran another selection")
    if record["subject"] != sources:
        problems.append(f"{label} ran other sources")
    if not record["finished"]:
        problems.append(f"{label} stopped before its end")
    if absent := [key for key in expected if key not in record["faults"]]:
        problems.append(f"{label} did not run: {' '.join(absent)}")
    if foreign := [key for key in record["faults"] if key not in expected]:
        problems.append(f"{label} ran faults of another part: {' '.join(foreign)}")
    if record["finished"] and record["suites"] != sorted({suite_for[key] for key in expected}):
        problems.append(f"{label} did not run its suites without a fault")
    for key, row in record["faults"].items():
        allowed = (NO_EFFECT if key in silent else CAUGHT, MISSED)
        if row["result"] not in allowed or not row["answer"].startswith(f"{key} "):
            problems.append(f"{label} gives no answer for {key}")
    return problems


def join(directory, parts, names, silent, suite_for):
    """Return the row of every fault, and all that keeps the parts from being one run."""
    count = len(parts)
    problems, found, sources = [], {}, subject()
    for path in sorted(path for path in directory.rglob("*") if not path.is_dir()):
        try:
            record = read_record(path)
        except Refused as error:
            problems.append(str(error))
            continue
        number = record["part"]
        if record["of"] != count or not 1 <= number <= count:
            problems.append(f"{path.name} is part {number} of {record['of']}, not of {count}")
        elif number in found:
            problems.append(f"part {number} is there twice")
        else:
            found[number] = record
            problems += record_problems(record, parts[number - 1], names, silent, suite_for, sources)
    for number, expected in enumerate(parts, 1):
        if number not in found:
            problems.append(f"part {number} is missing. Not run: {' '.join(expected)}")
    rows = {key: row for record in found.values() for key, row in record["faults"].items()}
    return rows, problems
