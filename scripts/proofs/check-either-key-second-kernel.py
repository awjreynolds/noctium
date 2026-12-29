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
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[2]
RECORD = ROOT / "docs/development/either-key-second-kernel.json"


def named(text):
    return tuple(text.split("."))


THEOREM = "EitherKeyProof.rules"
RULES, CONTRACT, CIRCUIT = (("const", named(name)) for name in (
    "EitherKeyRules.Rules", "EitherKey", "EitherKeyBytes.circuit"))
STATEMENT = ("app", ("app", RULES, CONTRACT), CIRCUIT)
PRINTED = f"theorem {THEOREM} : EitherKeyRules.Rules EitherKey EitherKeyBytes.circuit := _\n"
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
SECONDS, MEMORY, EXPORT = 180, 16 * 1000**3, 256 * 1024**2
MISMATCH = re.compile(
    r"\nthread 'main' \(\d+\) panicked at src/tc\.rs:955:71:\nassertion failed: "
    r"self\.def_eq\(u, v\)\nnote: run with `RUST_BACKTRACE=1` environment variable to display a "
    r"backtrace\n")


def unpermitted(axiom):
    return re.compile(re.escape(f'Error: export file declares unpermitted axiom "{axiom}"\n\n'
                                "run with `-h` or `--help` for help\n"))


PASSED = re.compile(r"^Checked (\d+) declarations with no errors$", re.MULTILINE)
DECLARED = re.compile(r'^\{"(?:axiom|def|opaque|quot|thm|inductive)":')
NAMED = re.compile(r'"in":\d+')


class Export:
    """The declarations of one export by their name components, and its lines."""

    def __init__(self, path):
        self.lines = path.read_text().splitlines()
        self.names = {0: ()}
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
                last = part["str"] if "str" in part else part["i"]
                self.names[row["in"]] = (*self.names[part["pre"]], last)
        self.expressions = 1 + max(int(found[1]) for found in map(
            re.compile(r'"ie":(\d+)').search, self.lines) if found)

    def declaration(self, name):
        [(kind, body)] = json.loads(self.lines[self.places[named(name)]]).items()
        return kind, body

    def row(self, index):
        [line] = filter(re.compile(rf'"ie":{index}\b').search, self.lines)
        return json.loads(line)

    def expression(self, index):
        row = self.row(index)
        if "app" in row:
            return ("app", self.expression(row["app"]["fn"]), self.expression(row["app"]["arg"]))
        if "const" in row and not row["const"]["us"]:
            return ("const", self.names[row["const"]["name"]])
        return row

    def changed(self, place, *rows):
        rows = [json.dumps(row, separators=(",", ":")) for row in rows]
        return [*self.lines[:place], *rows, *self.lines[place + 1:]]


def inspect(export):
    """Refuse another statement, a theorem without a proof and any further axiom."""
    kind, body = export.declaration(THEOREM)
    if kind != "thm" or body["levelParams"] or not isinstance(body.get("value"), int):
        raise ValueError(f"{THEOREM} is no closed theorem with a proof")
    if (found := export.expression(body["type"])) != STATEMENT:
        raise ValueError(f"wrong statement: {found}")
    if len(export.axioms) != len(AXIOMS) or set(export.axioms) != set(map(named, AXIOMS)):
        raise ValueError(f"unexpected axioms: {export.axioms}")


def controls(export):
    """Name four changed exports and the refusal that each one must get."""
    kind, body = export.declaration(THEOREM)
    place = export.places[named(THEOREM)]
    first = export.expressions
    other = next(key for key, name in export.names.items() if name == named("EitherKeyBytes.part0"))
    part = next(row["ie"] for row in map(json.loads, filter(
        re.compile(r'"const":').search, export.lines)) if row["const"]["name"] == other)
    outer = export.row(body["type"])["app"]
    yield "the statement names other bytes", MISMATCH, export.changed(
        place, {"app": {"fn": outer["fn"], "arg": part}, "ie": first},
        {kind: body | {"type": first}})
    yield "the theorem is an axiom", unpermitted(THEOREM), export.changed(place, {"axiom": {
        "name": body["name"], "levelParams": [], "type": body["type"], "isUnsafe": False}})
    top = max(export.names) + 1
    yield "one more axiom", unpermitted("added"), export.changed(
        place, {"in": top, "str": {"pre": 0, "str": "added"}},
        {"axiom": {"name": top, "levelParams": [], "type": body["type"], "isUnsafe": False}},
        {kind: body})
    _, good = export.declaration("EitherKeyBytes.part29")
    kind, bad = export.declaration("EitherKeyBytes.part30")
    yield "one part holds the bytes before it", MISMATCH, export.changed(
        export.places[named("EitherKeyBytes.part30")], {kind: bad | {"value": good["value"]}})


def resident(process):
    """The resident bytes of a live process, or None without a reading."""
    seen = subprocess.run(["ps", "-o", "rss=", "-p", str(process)], capture_output=True, text=True,
                          check=False)
    return int(seen.stdout) * 1024 if not seen.returncode and seen.stdout.strip() else None


def bounded(command):
    """Run a command. Return its exit code or the broken limit, its output, seconds and peak bytes.

    The exit record decides about the time and the peak. The live readings only stop a run early.
    """
    started, stopped, unread = time.monotonic(), None, 0
    with TemporaryDirectory() as directory, open(Path(directory) / "log", "w+") as log:
        child = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT,
                                 env=os.environ | {"RUST_BACKTRACE": "0"})
        while not (ended := os.wait4(child.pid, 0 if stopped else os.WNOHANG))[0]:
            live = resident(child.pid)
            unread = 0 if live is not None else unread + 1
            if time.monotonic() - started > SECONDS:
                stopped = "time"
            elif unread > 1:
                stopped = "unmeasured"
            elif live is not None and live > MEMORY:
                stopped = "memory"
            if stopped:
                os.kill(child.pid, signal.SIGKILL)
            else:
                time.sleep(0.1)
        seconds = time.monotonic() - started
        child.returncode = os.waitstatus_to_exitcode(ended[1])
        peak = ended[2].ru_maxrss * (1 if sys.platform == "darwin" else 1024)
        if not stopped and (seconds > SECONDS or not 0 < peak <= MEMORY):
            stopped = "time" if seconds > SECONDS else "memory" if peak else "unmeasured"
        log.seek(0)
        return stopped or child.returncode, log.read(), seconds, peak


def replay(checker, directory, path):
    config = directory / "nanoda.json"
    config.write_text(json.dumps({
        "export_file_path": str(path), "permitted_axioms": AXIOMS,
        "unpermitted_axiom_hard_error": True, "nat_extension": True, "string_extension": True,
        "print_success_message": True,
        "pp_declars": [THEOREM], "pp_to_stdout": True, "pp_options": {"proofs": False}}))
    return bounded([checker, config])


def refused(code, output, reason):
    """The whole output is the pinned message of nanoda. Any other stop is no refusal."""
    return code == (101 if reason is MISMATCH else 1) and bool(reason.fullmatch(output))


def accepted(checker, directory, path):
    """Inspect one export, then replay it. Return the export and what the record holds."""
    export = Export(path)
    inspect(export)
    code, output, seconds, peak = replay(checker, directory, path)
    if code != 0 or PRINTED not in output or not (counted := PASSED.search(output)):
        raise SystemExit(f"nanoda did not accept the proof: {code}\n{output[-2000:]}")
    with path.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    print(f"nanoda accepts {THEOREM}: {counted[1]} declarations, {path.stat().st_size} bytes, "
          f"{seconds:.0f} s, peak {peak / 1000**3:.2f} GB", flush=True)
    return export, {"theorem": THEOREM, "exportSha256": digest, "declarations": int(counted[1]),
                    "axioms": " ".join(sorted(AXIOMS))}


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
        export, found = accepted(checker, directory, path)
        for title, reason, lines in controls(export):
            path.write_text("\n".join(lines) + "\n")
            code, output, seconds, peak = replay(checker, directory, path)
            if not refused(code, output, reason):
                raise SystemExit(f"{title}: no refusal: {code}\n{output[-2000:]}")
            print(f"refused in {seconds:.0f} s, peak {peak / 1000**3:.2f} GB: {title}", flush=True)
    if record:
        commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        RECORD.write_text(json.dumps({"commit": commit} | found, indent=2) + "\n")
    elif found.items() - json.loads(RECORD.read_text()).items():
        raise SystemExit(f"accepted, but another export than the recorded one: {found}")


if __name__ == "__main__":
    sys.exit(main())
