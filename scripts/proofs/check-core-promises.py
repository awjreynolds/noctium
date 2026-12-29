import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[2]
REVIEW = ROOT / "docs/review/core"
sys.path.insert(0, str(ROOT / "scripts"))
from code_rules.promises import check
import lean_imports


def check_selection(name, pin, rows, line):
    offsets = [int(key) for key in pin["lines"]]
    if not offsets or offsets != sorted(set(offsets)) or min(offsets) <= 0:
        raise ValueError(name)
    if line + max(offsets) >= len(rows):
        raise ValueError(name)
    actual = {str(offset): rows[line + offset].strip() for offset in offsets}
    if pin["lines"] != actual:
        raise ValueError(f"{name} differs at {pin['source']}")


def check_text_pins(project):
    pins = json.loads((REVIEW / "lines.json").read_text())
    if len(pins) != 9:
        raise ValueError("expected nine text pins")
    for name, pin in pins.items():
        if set(pin) != {"source", "lines"} or name != pin["source"].split("#")[-1] + "Text":
            raise ValueError(name)
        file, line = check(project, project, pin["source"], True)
        check_selection(name, pin, (project / file).read_text().splitlines(), line)


def check_config(config, challenge):
    names = []
    for namespace, body in re.findall(r"^namespace (\S+)\n(.*?)^end \1$", challenge, re.M | re.S):
        names.extend(f"{namespace}.{name}" for name in re.findall(r"^theorem (\w+)", body, re.M))
    if len(set(names)) != 19 or config != {
        "challenge_module": "CoreChallenge",
        "solution_module": "Noctium.CoreSolution",
        "theorem_names": names,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    }:
        raise ValueError("unexpected comparator configuration or challenge inventory")


def imported_sources(root, review):
    """Return every project file that the challenge or the solution imports, directly or not."""
    waiting = {"Challenge.lean.in", "Solution.lean"}
    folder, found = review, set()
    while waiting:
        modules = {module for names in lean_imports.read(folder, sorted(waiting)).values() for module in names}
        waiting = {module.replace(".", "/") + ".lean" for module in modules
                   if module.split(".")[0] == "Noctium"} - found
        found |= waiting
        folder = root
    return found


def check_sources(root, review, trusted):
    """Refuse a list of sources that lacks an import or a pinned text, or names a Lean file without use."""
    pins = json.loads((review / "lines.json").read_text()).values()
    needed = imported_sources(root, review) | {pin["source"].split("#")[0] for pin in pins}
    listed = {name for name in trusted if name.startswith(("Noctium/", "runtime/"))}
    if missing := sorted(needed - listed):
        raise ValueError(f"core sources lack these imports or texts: {missing}")
    if unused := sorted(listed - needed):
        raise ValueError(f"core sources list files without use: {unused}")


def prepare(project):
    trusted = json.loads((REVIEW / "sources.json").read_text())
    check_sources(ROOT, REVIEW, trusted)
    changed = []
    for name, digest in trusted.items():
        source = ROOT / name
        data = source.read_bytes() if source.is_file() else b""
        if hashlib.sha256(data).hexdigest() != digest:
            changed.append(name)
            continue
        target = project / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    if changed:
        raise ValueError(f"review changed imports or core sources: {changed}")
    with (project / "lakefile.lean").open("a") as lake:
        lake.write("\nlean_lib CoreChallenge\n")
    check_text_pins(project)
    template = (REVIEW / "Challenge.lean.in").read_text()
    (project / "CoreChallenge.lean").write_text(template.replace("{{proof}}", "by sorry"))
    shutil.copyfile(REVIEW / "Solution.lean", project / "Noctium/CoreSolution.lean")
    config = json.loads((REVIEW / "comparator.json").read_text())
    check_config(config, (project / "CoreChallenge.lean").read_text())
    shutil.copyfile(REVIEW / "comparator.json", project / "comparator.json")


def definitions(project, output):
    config = json.loads((project / "comparator.json").read_text())
    command = ["lake", "env", "leanexport", config["challenge_module"], "--", *config["theorem_names"]]
    names = {0: ""}
    used = set()
    with subprocess.Popen(command, cwd=project, stdout=subprocess.PIPE) as run:
        for line in run.stdout:
            row = json.loads(line)
            if "in" in row:
                part = row.get("str", row.get("num"))
                parent = names[part["pre"]]
                suffix = part.get("str", part.get("i"))
                names[row["in"]] = f"{parent}.{suffix}" if parent else str(suffix)
            for kind in ("def", "opaque", "thm", "axiom", "quot"):
                if kind in row:
                    used.add((names[row[kind]["name"]], kind))
            for kind, entries in row.get("inductive", {}).items():
                used.update((names[item["name"]], kind) for item in entries)
        if run.wait():
            raise subprocess.CalledProcessError(run.returncode, command)
    if not set(config["theorem_names"]).issubset(name for name, kind in used if kind == "thm"):
        raise ValueError("incomplete challenge export")
    output.write_text("".join(f"{name}\t{kind}\n" for name, kind in sorted(used)))
    print(f"{len(used)} challenge declarations in {output}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local", action="store_true", help="unsandboxed diagnostic on trusted local sources")
    parser.add_argument("--definitions", type=Path, help="write the local challenge closure as TSV")
    args = parser.parse_args()
    if args.definitions and not args.local:
        parser.error("the separate export reads local oleans and requires --local")
    start = time.monotonic()
    (ROOT / ".lake").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".lake") as scratch:
        project = Path(scratch)
        prepare(project)
        command = ["lake", "comparator", "--paranoid"]
        if args.local:
            command.append("--inadvisably-no-sandbox")
            if sys.platform == "darwin" and (ROOT / ".lake/build").exists():
                (project / ".lake").mkdir()
                subprocess.run(["cp", "-cR", ROOT / ".lake/build", project / ".lake"], check=True)
        subprocess.run(command, cwd=project, check=True)
        if args.definitions:
            definitions(project, args.definitions)
    print(f"Original 24: 3 general properties, 9 body copies, 3 single cases, 9 text pins. "
          f"Comparator: 19 Lean statements (6 properties, 9 body copies, 4 single cases), {time.monotonic()-start:.1f}s")


if __name__ == "__main__":
    main()
