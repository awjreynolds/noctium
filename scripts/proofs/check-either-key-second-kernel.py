#!/usr/bin/env python3
"""Check the final EitherKey theorem in nanoda, a kernel that is not Lean's own.

  LEAN_PATH=OLEANS check-either-key-second-kernel.py [--record]

leanexport writes EitherKeyProof.rules and every declaration that it needs. nanoda_bin of the same
toolchain checks that file in a new process. Then four changed copies must be refused. The digest
of the export must equal docs/development/either-key-second-kernel.json. --record writes that file.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[2]
RECORD = ROOT / "docs/development/either-key-second-kernel.json"
THEOREM = "EitherKeyProof.rules"
STATEMENT = ("app", ("app", "EitherKeyRules.Rules", "EitherKey"), "EitherKeyBytes.circuit")
PRINTED = f"theorem {THEOREM} : EitherKeyRules.Rules EitherKey EitherKeyBytes.circuit := _\n"
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
SECONDS, MEMORY, EXPORT = 180, 16 * 1000**3, 256 * 1024**2
MISMATCH = re.compile(r"panicked at src/tc\.rs:\d+:\d+:\nassertion failed: self\.def_eq\(u, v\)")
UNPERMITTED = 'export file declares unpermitted axiom "{}"'
PASSED = re.compile(r"^Checked (\d+) declarations with no errors$", re.MULTILINE)
DECLARED = re.compile(r'^\{"(?:axiom|def|opaque|quot|thm|inductive)":')
NAMED = re.compile(r'"in":\d+')


class Export:
    """The declarations of one export by name, and its lines."""

    def __init__(self, path):
        self.lines = path.read_text().splitlines()
        self.names = {0: ""}
        self.places, self.axioms = {}, []
        for place, line in enumerate(self.lines):
            if DECLARED.match(line):
                [(kind, body)] = json.loads(line).items()
                for item in [body] if kind != "inductive" else body["types"]:
                    self.places[self.names[item["name"]]] = place
                if kind == "axiom":
                    self.axioms.append(self.names[body["name"]])
            elif NAMED.search(line) and "in" in (row := json.loads(line)):
                part = row.get("str") or row["num"]
                last = str(part["str"] if "str" in part else part["i"])
                before = self.names[part["pre"]]
                self.names[row["in"]] = f"{before}.{last}" if before else last
        self.expressions = 1 + max(int(found[1]) for found in map(
            re.compile(r'"ie":(\d+)').search, self.lines) if found)

    def declaration(self, name):
        [(kind, body)] = json.loads(self.lines[self.places[name]]).items()
        return kind, body

    def row(self, index):
        [line] = filter(re.compile(rf'"ie":{index}\b').search, self.lines)
        return json.loads(line)

    def expression(self, index):
        row = self.row(index)
        if "app" in row:
            return ("app", self.expression(row["app"]["fn"]), self.expression(row["app"]["arg"]))
        if "const" in row and not row["const"]["us"]:
            return self.names[row["const"]["name"]]
        return row

    def changed(self, place, *rows):
        return [*self.lines[:place], *(json.dumps(row, separators=(",", ":")) for row in rows), *self.lines[place + 1:]]


def inspect(export):
    """Refuse another statement, a theorem without a proof and any further axiom."""
    kind, body = export.declaration(THEOREM)
    if kind != "thm" or body["levelParams"]:
        raise ValueError(f"{THEOREM} is no closed theorem")
    if (found := export.expression(body["type"])) != STATEMENT:
        raise ValueError(f"wrong statement: {found}")
    if sorted(export.axioms) != sorted(AXIOMS):
        raise ValueError(f"unexpected axioms: {export.axioms}")


def controls(export):
    """Name four changed exports and the refusal that each one must get."""
    kind, body = export.declaration(THEOREM)
    place = export.places[THEOREM]
    first = export.expressions
    other = next(key for key, name in export.names.items() if name == "EitherKeyBytes.part0")
    part = next(row["ie"] for row in map(json.loads, filter(
        re.compile(r'"const":').search, export.lines)) if row["const"]["name"] == other)
    outer = export.row(body["type"])["app"]
    yield "the statement names other bytes", MISMATCH, export.changed(
        place, {"app": {"fn": outer["fn"], "arg": part}, "ie": first}, {kind: body | {"type": first}})
    yield "the theorem is an axiom", UNPERMITTED.format(THEOREM), export.changed(place, {"axiom": {
        "name": body["name"], "levelParams": [], "type": body["type"], "isUnsafe": False}})
    top = max(export.names) + 1
    yield "one more axiom", UNPERMITTED.format("added"), export.changed(
        place, {"in": top, "str": {"pre": 0, "str": "added"}},
        {"axiom": {"name": top, "levelParams": [], "type": body["type"], "isUnsafe": False}},
        {kind: body})
    _, good = export.declaration("EitherKeyBytes.part29")
    kind, bad = export.declaration("EitherKeyBytes.part30")
    yield "one part holds the bytes before it", MISMATCH, export.changed(
        export.places["EitherKeyBytes.part30"], {kind: bad | {"value": good["value"]}})


def bounded(command):
    """Run a command within the limits. Return its code, output, seconds and peak bytes."""
    started, peak, stopped = time.monotonic(), 0, None
    with TemporaryDirectory() as directory, open(Path(directory) / "log", "w+") as log:
        child = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT)
        while child.poll() is None:
            seen = subprocess.run(["ps", "-o", "rss=", "-p", str(child.pid)], capture_output=True,
                                  text=True, check=False).stdout.strip()
            peak = max(peak, int(seen or 0) * 1024)
            if peak > MEMORY or time.monotonic() - started > SECONDS:
                stopped = "memory" if peak > MEMORY else "time"
                child.kill()
                child.wait()
            time.sleep(0.1)
        log.seek(0)
        return stopped or child.returncode, log.read(), time.monotonic() - started, peak


def replay(checker, directory, path):
    config = directory / "nanoda.json"
    config.write_text(json.dumps({
        "export_file_path": str(path), "permitted_axioms": AXIOMS,
        "unpermitted_axiom_hard_error": True, "nat_extension": True, "string_extension": True,
        "print_success_message": True,
        "pp_declars": [THEOREM], "pp_to_stdout": True, "pp_options": {"proofs": False}}))
    return bounded([checker, config])


def refused(code, output, reason):
    """nanoda stops on a failed comparison of types. A limit or any other stop is no refusal."""
    expected, found = (101, reason.search(output)) if reason is MISMATCH else (1, reason in output)
    return code == expected and bool(found) and not PASSED.search(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="write the record of this export")
    record = parser.parse_args().record
    tools = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
    checker = tools / "bin/nanoda_bin"
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=scratch, prefix="second-kernel.") as name:
        directory = Path(name)
        path = directory / "rules.ndjson"
        with path.open("wb") as output:
            subprocess.run([tools / "bin/leanexport", "proofs.EitherKeyProof", "--", THEOREM],
                           stdout=output, check=True, timeout=SECONDS)
        if path.stat().st_size > EXPORT:
            raise SystemExit(f"the export has {path.stat().st_size} bytes")
        export = Export(path)
        inspect(export)
        code, output, seconds, peak = replay(checker, directory, path)
        if code != 0 or PRINTED not in output or not (counted := PASSED.search(output)):
            raise SystemExit(f"nanoda did not accept the proof: {code}\n{output[-2000:]}")
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        print(f"nanoda accepts {THEOREM}: {counted[1]} declarations, {path.stat().st_size} bytes, "
              f"{seconds:.0f} s, {peak / 1000**3:.1f} GB", flush=True)
        for title, reason, lines in controls(export):
            path.write_text("\n".join(lines) + "\n")
            code, output, seconds, _ = replay(checker, directory, path)
            if not refused(code, output, reason):
                raise SystemExit(f"{title}: no refusal: {code}\n{output[-2000:]}")
            print(f"refused in {seconds:.0f} s: {title}", flush=True)
    found = {"theorem": THEOREM, "exportSha256": digest, "declarations": int(counted[1]),
             "axioms": " ".join(sorted(AXIOMS))}
    if record:
        commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        RECORD.write_text(json.dumps({"commit": commit} | found, indent=2) + "\n")
    elif found.items() - json.loads(RECORD.read_text()).items():
        raise SystemExit(f"accepted, but another export than the recorded one: {found}")


if __name__ == "__main__":
    sys.exit(main())
