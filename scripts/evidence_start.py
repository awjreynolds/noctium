"""Start every refresh step dry: programs, tools, inputs, writes, order, review stops and pins, without the work."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

import evidence_pins
from evidence_overlap import RECORD_PINS, SANDBOX, SHARED, Overlap, commands
from evidence_resources import OWN_CARGO_TARGET
import pending_evidence
import proving_parameters

FOLDERS = {"$P": "scripts/proofs", "$T": "sdk/typescript/test", "$D": "docs/development"}
CALL = re.compile(r"\bproof ([\w-]+)|(?:python3 -B|bash|node) \"?((?:\$[PTD]|scripts|tests|sdk)/[\w./-]+\.(?:py|sh|mjs))")
COPY = re.compile(r'^\s*cp (.+?)(?: ;;)?$', re.M)
PRODUCT = re.compile(r"\$work/\.\./(R[\w-]+)\.current(?:/([\w./@-]+))?")
FIXTURE = re.compile(r"NOCTIUM_REPLAY_FIXTURE|NOCTIUM_TYPED_WITNESS_BUNDLE")
PROGRAMS = ("bash", "python3", "git", "node", "npm", "cargo", "rustup", "lake", "lean", "ast-grep", "ruby", "uv",
            "patch", "shasum", "docker")
LOOK = '''source scripts/noctium-dev-env.sh
for name in "$@"; do command -v "$name" >/dev/null || echo "$name is not on PATH"; done
cargo +1.100.0 --version >/dev/null 2>&1 || echo "Rust 1.100.0 is not installed"'''
OWN_CHECKS = {
    "R6-i0": ["sdk/typescript/test/scalar_review.py"],
    "R6-i": ["scripts/proofs/check-sdk-source-pins.py"],
    "R6-j": ["scripts/proofs/check-export-pins.py"],
    "R9b": ["scripts/native_preflight.py", "--sources"],
    "R12-list": ["scripts/run-native-checks.py", "--list"],
}
STOPS = {"R6-i0", "R6-i"}


def place(name):
    folder, _, rest = name.strip('"').partition("/")
    return f"{FOLDERS[folder]}/{rest}" if folder in FOLDERS else name.strip('"')


def programs(root, body):
    """Name each missing or broken program that the commands of one step start."""
    for proof, path in CALL.findall(body):
        name = f"scripts/proofs/{proof}.py" if proof else place(path)
        file = root / name
        if not file.is_file():
            yield f"starts {name}, which does not exist"
        elif file.suffix == ".py":
            try:
                compile(file.read_bytes(), name, "exec")
            except SyntaxError as error:
                yield f"{name}: {error}"
        else:
            check = ["bash", "-n", file] if file.suffix == ".sh" else ["node", "--check", file]
            if (run := subprocess.run(check, capture_output=True, text=True)).returncode:
                yield f"{name}: {run.stderr.strip().splitlines()[-1]}"


def written(body, owners):
    """Return the tracked files that the commands of one step name as targets of a copy or a record."""
    found = set()
    for words in COPY.findall(body):
        *sources, target = re.findall(r'"[^"]*"|\S+', words)
        target = place(target)
        if target.startswith(("$", "build/")):
            continue
        if target.endswith("/"):
            found |= {target + Path(source.strip('"')).name for source in sources if not source.startswith("-")}
        else:
            found.add(target)
    if "publish()" not in body:
        names = re.findall(r"^\s*publish ([\w-]+)", body, re.M) + re.findall(r"^\s*stage ([\w-]+) ", body, re.M)
        found |= {f"docs/development/{name}.json" for name in names}
    for owner in re.findall(r"record_pins write ([\w-]+)", body) + re.findall(r'^\s*pinned="?([\w-]+)', body, re.M):
        found |= {f"{RECORD_PINS}/{owner}.json", *owners.get(owner, ())}
    return found


def writes(node, body, owners):
    for name in sorted(written(body, owners) - set(node["outputs"]) - set(node.get("prepare", ()))):
        yield f"writes {name}, which is not among its declared outputs"


def order(name, body, graph, before):
    uses = PRODUCT.findall(body) + ([("R5", "prepared/fixture")] if FIXTURE.search(body) else [])
    for parent, path in uses:
        if parent not in graph:
            yield f"reads a product of {parent}, which is not a step"
        elif parent not in before:
            yield f"reads {parent}.current, but {parent} is not among the steps before it"
        elif path and not any(path == product or path.startswith(product + "/") or product.startswith(path + "/")
                              for product in graph[parent].get("products", ())):
            yield f"reads {path} of {parent}, which does not declare that product"


def inputs(node, session):
    """Return the faults of the named inputs and the stops for the inputs that are absent."""
    faults, stops = [], []
    for name in node.get("requires", []) + node.get("review_inputs", []):
        value = os.environ.get(name)
        if not value:
            missing = faults if session and name in node.get("requires", []) else stops
            missing.append(f"needs {name}")
        elif name.endswith("_SHA256"):
            file = Path(os.environ.get(name.removesuffix("_SHA256"), ""))
            if not re.fullmatch("[0-9a-f]{64}", value):
                faults.append(f"{name} is not a digest")
            elif file.is_file() and file.is_absolute():
                with file.open("rb") as stream:
                    if hashlib.file_digest(stream, "sha256").hexdigest() != value:
                        faults.append(f"{file} does not have the digest {name}")
        elif value.startswith("/") and not Path(value).exists():
            faults.append(f"{name} names {value}, which does not exist")
    return faults, stops


def probe(root, name, tools, overlap, folder):
    """Try the writes that a step needs under the sandbox that the refresh gives it."""
    if not overlap.shares(name) or name in OWN_CARGO_TARGET:
        return
    profile = folder / f"{name}.sb"
    profile.write_text(overlap.profile(name, root))
    for tag in sorted(set(tools[name]) & SHARED.keys()):
        target = root / SHARED[tag]
        target.mkdir(parents=True, exist_ok=True)
        file = target / f".dry-{name}"
        run = subprocess.run([SANDBOX, "-f", profile, "/usr/bin/touch", file], capture_output=True, text=True)
        file.unlink(missing_ok=True)
        if run.returncode:
            yield (f"runs {tag} in {sorted(tools[name][tag])[0]}, but its sandbox refuses writes to {SHARED[tag]}. "
                   f'Declare "{tag}" in its overlap')


def own_check(root, name, script):
    run = subprocess.run([sys.executable, "-B", *script], cwd=root, capture_output=True, text=True,
                         env=os.environ | {"PYTHONDONTWRITEBYTECODE": "1"})
    if run.returncode:
        lines = (run.stderr.strip() or run.stdout.strip()).splitlines()
        shown = lines[-1:] if name in STOPS else lines[-20:]
        yield from (f"{script[0]}: {line}" for line in shown or [f"exit {run.returncode}"])


def machine(root):
    """Name each tool, package folder, parameter file and image that is missing for the whole refresh."""
    yield from subprocess.run(["bash", "-c", LOOK, "tools", *PROGRAMS], cwd=root, capture_output=True, text=True,
                              check=True).stdout.splitlines()
    if not (root / "sdk/typescript/node_modules").is_dir():
        yield "run npm ci --prefix sdk/typescript --ignore-scripts"
    if missing := proving_parameters.wrong_files(root / "build/verified-params"):
        yield f"build/verified-params: missing or changed {', '.join(missing[:4])} and {len(missing[4:])} more"
    text = (root / "scripts/localnet10/stack.mjs").read_text()
    for image in re.findall(r"'([a-z0-9/-]+@sha256:[0-9a-f]{64})'", text):
        if shutil.which("docker") and subprocess.run(["docker", "image", "inspect", image],
                                                     capture_output=True).returncode:
            yield f"image {image} is not on this machine"
    free = shutil.disk_usage(root).free / 1024 ** 3
    if free < 60:
        yield f"{free:.0f} GiB free, the scheduler starts nothing below 60"


def pin_states(root):
    """Return the faults and the known stops of each step from the pin check and the open list."""
    faults, stops = {}, {}
    waiting = pending_evidence.pending(pending_evidence.read(root / pending_evidence.LIST)["pending"])
    for pin in evidence_pins.scan(root)[0]:
        if pin.record in waiting:
            stops.setdefault(pin.step, []).append(f"open pin {pin.holder}#{pin.path}")
        else:
            faults.setdefault(pin.step, []).append(str(pin))
    return faults, stops


def attempt(check, *args):
    try:
        check(*args)
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as error:
        return [str(error)]
    return []


def start(root, graph, driver, structure, tools, helpers, owners):
    """Check every step and return its faults and its expected stops."""
    bodies, overlap = commands(driver), Overlap(graph, lambda name: set(graph))
    session = bool(os.environ.get("NOCTIUM_REFRESH_SESSION"))
    faults = {"refresh": [fault for check in structure for fault in attempt(*check)] + list(machine(root))}
    stops = {}
    folder = root / "build/experiments/evidence-start"
    folder.mkdir(parents=True, exist_ok=True)
    try:
        with ThreadPoolExecutor(4) as pool:
            pins = pool.submit(pin_states, root)
            own = {name: pool.submit(lambda n=name, s=script: list(own_check(root, n, s)))
                   for name, script in OWN_CHECKS.items() if name in graph}

            def step(name):
                node, body = graph[name], bodies.get(name, "")
                wrong, waits = inputs(node, session)
                found = [*programs(root, body), *writes(node, body, owners),
                         *order(name, body, graph, overlap.before(name)), *wrong,
                         *probe(root, name, tools, overlap, folder)]
                return name, found, waits

            for name, found, waits in pool.map(step, graph):
                faults[name], stops[name] = found, waits
                if graph[name].get("not_run"):
                    stops[name].append(f"not run by decision: {graph[name]['not_run']}")
            for name, result in own.items():
                (stops if name in STOPS else faults)[name] += result.result()
            stale, known = pins.result()
    finally:
        shutil.rmtree(folder)
    for name, lines in stale.items():
        faults.setdefault(name, []).extend(lines)
    for name, lines in known.items():
        stops.setdefault(name, []).extend(lines)
    helper = [f"{helpers / name} is missing" for name in ("heavy.py", "ledger.py") if not (helpers / name).is_file()]
    faults["refresh"] += helper
    return faults, stops


def report(graph, faults, stops):
    print("step\tstate\treason")
    for name in dict.fromkeys(("refresh", *graph, *faults, *stops)):
        for line in faults.get(name, ()):
            print(name, "FAULT", line, sep="\t")
        if lines := stops.get(name):
            print(name, "STOP", f"{lines[0]}" + (f" and {len(lines) - 1} more" if len(lines) > 1 else ""), sep="\t")
        if not faults.get(name) and not stops.get(name):
            print(name, "READY", "", sep="\t")
    count = sum(map(len, faults.values()))
    print(f"{count} faults, {sum(bool(x) for x in stops.values())} steps stop for a known review, input or decision.")
    return int(bool(count))
