from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
from graphlib import TopologicalSorter

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
runner = runpy.run_path(str(ROOT / "scripts/check-unrun-lean.py"))


def wires(value):
    if isinstance(value, str) and value.startswith("%"):
        yield value
    elif isinstance(value, list):
        for item in value:
            yield from wires(item)
    elif isinstance(value, dict):
        for key, item in value.items():
            if key not in {"output", "outputs"}:
                yield from wires(item)


def required(program, inputs):
    origins = {arg["name"]: {inputs[arg["name"]]} for arg in program["inputs"]}
    used = set()
    widths = {}
    for row in program["instructions"]:
        op = row["op"]
        if op == "private_input":
            wire = row["output"]
            if wire.startswith("%input_"):
                origins[wire] = {inputs[wire]}
            continue
        names = set().union(*(origins.get(wire, set()) for wire in wires(row)))
        outputs = row.get("outputs", []) + ([row["output"]] if "output" in row else [])
        for wire in outputs:
            origins[wire] = names
        if op == "constrain_bits":
            wire = row["val"]
            if wire.startswith("%input_") and row["bits"] >= widths.setdefault(wire, row["bits"]):
                continue
        if op in {"assert", "constrain_bits", "inv", "constrain_eq"}:
            used.update(names)
    return used


def check(source, lean, scratch):
    directory = Path(tempfile.mkdtemp(dir=scratch))
    text = Path(source).read_text()
    result = subprocess.run([*lean, "-D", "Elab.async=false", "--stdin", source],
                            input="import tests.disclosure.PublicCompleteness " + text + "\n#public_completeness\n",
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            env={**os.environ, "PUBLIC_RELATIONS": str(directory)})
    failures = json.loads(Path("tests/lean-expected-failures.json").read_text())
    expected = failures.get(source, {}).get("errors", [])
    errors = [line for line in result.stdout.splitlines() if "error:" in line]
    accepted = result.returncode == int(bool(expected)) and len(errors) == len(expected) and all(
        reason in line for reason, line in zip(expected, errors, strict=True))
    if not accepted or "checked contract declarations" not in result.stdout:
        raise ValueError(f"{source}: exit {result.returncode}\n{result.stdout[-2000:]}")
    refused = [line for line in result.stdout.splitlines() if line.startswith("no relation ")]
    allowed = []
    if source == "tests/ReservedReadNames.lean":
        reason = "source names beginning '_noctium_' are reserved by the native transcript producer"
        allowed = [f"no relation Reserved{part}Name.reserved.zkir: {reason}"
                   for part in ("Time", "RecordValue", "RecordKey", "RecordElement")]
    if sorted(refused) != sorted(allowed):
        raise ValueError(f"{source}: expected {allowed}, got {refused}")
    total = 0
    for line in result.stdout.splitlines():
        if not line.startswith("relation "):
            continue
        file, inputs, listed = json.loads(line.removeprefix("relation "))
        actual = json.loads((directory / file).read_text())
        missing = required(actual, dict(inputs)) - set(listed)
        if missing:
            raise ValueError(f"{source} {file}: missing ZKIR dependencies {sorted(missing)}")
        total += 1
    if not total and source.startswith("tests/disclosure/observations/"):
        raise ValueError(f"no emitted entries for {source}")
    return total


def prepare(scratch, sources):
    files = {f for f in runner["repository_files"](ROOT) if f.endswith(".lean")}
    graph = runner["imports"](ROOT, files)
    needed = {path for source in sources for path in graph[source].values()}
    needed.update(["tests/disclosure/PublicCompleteness.lean", "tests/exercises/start/Terms.lean"])
    jobs = runner["jobs_for"](sorted(needed), graph)
    modules = runner["imported_modules"](set(sources) | {file for _, file in jobs})
    lean = runner["lean_command"](scratch, modules)
    runner["emit_token"](sources + list(needed), scratch)
    for module, file in TopologicalSorter(jobs).static_order():
        if file == "tests/exercises/start/Terms.lean":
            module = "Terms"
        status, output, _ = runner["compile_file"](lean, module, file, scratch)
        if status:
            raise ValueError(f"{file}: {output[-1000:]}")
    return lean


def main():
    files = subprocess.check_output(["git", "ls-files", "*.lean"], text=True).splitlines()
    sources = [f for f in files if re.search(r"^\s*noctium_contract\s", Path(f).read_text(), re.M)]
    Path("build/experiments").mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir="build/experiments") as folder:
        scratch = Path(folder).resolve()
        lean = prepare(scratch, sources)
        with ThreadPoolExecutor(4) as pool:
            count = sum(pool.map(lambda source: check(source, lean, scratch), sources))
        print(f"checked {len(sources)} tracked sources and {count} emitted relations")


if __name__ == "__main__":
    main()
