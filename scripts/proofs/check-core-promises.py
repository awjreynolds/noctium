import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[2]
REVIEW = ROOT / "docs/review/core"
sys.path.insert(0, str(ROOT / "scripts"))
from code_rules.promises import check


def selected_lines(project):
    result = ["namespace CoreLines"]
    for citation, offsets in json.loads((REVIEW / "lines.json").read_text()).items():
        file, line = check(project, project, citation, True)
        rows = (project / file).read_text().splitlines()
        if not offsets or offsets != sorted(set(offsets)) or min(offsets) <= 0:
            raise ValueError(citation)
        values = [rows[line + offset].strip() for offset in offsets]
        result.append(f"def {citation.split('#')[1]} : List String := " +
                      json.dumps(values, ensure_ascii=False))
    return "\n".join([*result, "end CoreLines", ""])


def prepare(project):
    trusted = json.loads((REVIEW / "sources.json").read_text())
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
    (project / "Noctium/CoreLines.lean").write_text(selected_lines(project))
    shutil.copyfile(REVIEW / "Challenge.lean.in", project / "CoreChallenge.lean")
    shutil.copyfile(REVIEW / "Solution.lean", project / "Noctium/CoreSolution.lean")
    config = json.loads((REVIEW / "comparator.json").read_text())
    if config["permitted_axioms"] != ["propext", "Classical.choice", "Quot.sound"]:
        raise ValueError("unexpected axiom policy")
    if len(config["theorem_names"]) != 24 or len(set(config["theorem_names"])) != 24:
        raise ValueError("expected 24 distinct targets")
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
    print(f"24 targets (15 Lean equations or implications, 9 source selections), {time.monotonic()-start:.1f}s")


if __name__ == "__main__":
    main()
