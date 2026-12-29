import ast
import json
from pathlib import Path
import re
import subprocess
import sys

from compiler_identity import SOURCES
from paused_hosts import active

LIVE_PIN = "scripts/record-pins/live-receipts.json"
INDEXER_REFERENCE = "tests/standard-helper-event-localnet-evidence.json"
OTHER_TESTS = {
    "runtime/src/proof/maintenance_proposal/tests/replacement.rs": {
        "tests/native-second-authority-rotation-state-fixture.json"},
    "runtime/src/client/tests/recorded_composition.rs": {
        "docs/development/independent-composition-receipt.json"},
    "runtime/src/proof/ir_maintenance/tests/sequence.rs": {
        "tests/native-second-authority-rotation-state-fixture.json",
        "tests/native-verifier-key-replacement-localnet-evidence.json"}}


def program(recipe):
    return "native_client" if "client" in recipe else recipe.get("program", "--lib")


def program_files(root, target):
    runtime = root / "runtime"
    folders = ["src", "include", "tests/common", "tests/fixtures"]
    files = {p for p in runtime.glob("*") if p.is_file()}
    if target != "--lib":
        folder = "examples" if target == "native_client" else "tests"
        files.add(runtime / folder / f"{target}.rs")
        folders.append(f"{folder}/{target}")
        if target == "typed_witness_localnet":
            files.add(runtime / "tests/guarded_witness/impact.rs")
        if target == "deployment_audit":
            folders.append("examples/claim_deployment")
    for folder in folders:
        files.update(p for p in (runtime / folder).rglob("*") if p.is_file())
    found = {str(p.relative_to(root)) for p in files}
    if target == "deployment_audit":
        found.update(("scripts/compiler_identity.py", "scripts/cargo_target.py"))
        for name in SOURCES:
            source = root / name
            if source.is_dir():
                found.update(str(p.relative_to(root)) for p in source.rglob("*") if p.is_file())
            else:
                found.add(name)
    for path in files:
        if path.suffix != ".rs":
            continue
        text = path.read_text()
        for literal in re.findall(r'"((?:\.\./)*(?:docs|tests|scripts|profiles|sdk|examples)/[^"\n ]+)"', text):
            pattern = re.sub(r"\{[^}]*\}", "*", re.sub(r"^(?:\.\./)+", "", literal))
            if pattern not in OTHER_TESTS.get(str(path.relative_to(root)), ()):
                found.update(str(p.relative_to(root)) for p in root.glob(pattern) if p.is_file())
        for name in re.findall(r'include(?:_bytes|_str)?!\(\s*"([^"]+)"', text):
            found.add(str((path.parent / name).resolve().relative_to(root.resolve())))
    return found


def run_files(root, recipe, programs):
    target = program(recipe)
    if target not in programs:
        programs[target] = program_files(root, target)
    reads = set(programs[target])
    if recipe.get("indexer"):
        reads.add(INDEXER_REFERENCE)
    for operation in recipe["entries"].values():
        reads.add(operation.split("#")[0])
    return reads


def require_listed(reads, listed):
    if missing := set(reads) - listed:
        raise ValueError(f"unlisted live inputs: {sorted(missing)}")


def check_order(root, graph, order):
    owners = {p: k for k, node in graph.items() for p in node["outputs"]}
    recipes = json.loads((root / "docs/compatibility/native-live-recipes.json").read_bytes())
    outputs = [name for name in graph["R9b"]["outputs"] if name != LIVE_PIN]
    if sorted(outputs) != sorted(active(recipes)) or owners.get(LIVE_PIN) != "R9b":
        raise ValueError("R9b requires every active live receipt exactly once and its pin")
    programs, ancestors = {}, {}
    if any(recipes[n].get("indexer") for n in outputs) and INDEXER_REFERENCE not in owners:
        raise ValueError("missing producer for the indexer reference")
    for step in order:
        parents = graph[step]["after"]
        ancestors[step] = set(parents).union(*(ancestors[p] for p in parents))
    for name in outputs:
        for path in run_files(root, recipes[name], programs):
            owner = owners.get(path)
            if owner == "R9b" and path != name and run_order(path) < run_order(name):
                continue
            if owner and owner not in ancestors["R9b"]:
                raise ValueError(f"R9b {name} reads {path} before {owner}")


def run_order(name):
    return (name != INDEXER_REFERENCE, name)


def check_compiled(root, recipes, compiled):
    programs = {}
    listed = set().union(*(run_files(root, recipe, programs) for recipe in recipes.values()))
    require_listed(compiled, listed)


def check_trace(root, recipe, opened, cache):
    listed = run_files(root, recipe, {})
    parameters = cache.resolve()
    require_listed((name for name in opened
                    if not (root / name).resolve().is_relative_to(parameters)), listed)


def driver_files(root, recipe):
    scripts = root / "scripts"
    pending = [scripts / name for name in (
        "replay-live-receipts.py", "replay-native-220.py", "live_operations.py", "live_execution.py",
        "development_chain.py", "check-native-220.py", "compiler_identity.py", "zkir/published_tool.py",
        "localnet/observe-contracts.mjs", "record_opens.c")]
    if recipe.get("indexer"):
        pending.append(scripts / "localnet/check-standard-helper-events-indexer.mjs")
    if "compare" in recipe:
        comparator = recipe["compare"][0]
        if comparator not in ("scripts/zkir/check-verifier-key-maintenance.mjs", "scripts/zkir/check-ir-maintenance.mjs"):
            raise ValueError("unknown live comparator")
        pending.append(root / comparator)
    for item in recipe.get("inputs", {}).values():
        for part in item["tree"].values():
            if "compact" in part:
                pending.append(root / "tests/compact" / part["compact"])
                pending.append(root / "tests/compact" / part["contract"])
            if "script" in part:
                pending.append(root / part["script"].split()[1])
    seen = set()
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        text = path.read_text()
        if path.suffix == ".py":
            for node in ast.walk(ast.parse(text)):
                if isinstance(node, ast.Import):
                    modules = [alias.name for alias in node.names]
                elif isinstance(node, ast.ImportFrom) and node.module:
                    modules = [node.module]
                else:
                    continue
                for name in modules:
                    module = scripts / (name.replace(".", "/") + ".py")
                    if module.is_file():
                        pending.append(module)
        elif path.suffix in (".mjs", ".js"):
            for name in re.findall(r"""(?:from|import|require)\s*\(?\s*['"](\.[^'"]+)['"]""", text):
                if path.parent == root / "tests/compact" and name == "./compact/contract/index.js":
                    continue
                pending.append((path.parent / name).resolve())
    return seen


def installed(folder, digest_path):
    modules = folder / "node_modules"
    for path in modules.rglob("*"):
        if path.is_symlink() and (not path.is_file() or not path.resolve().is_relative_to(modules.resolve())):
            raise ValueError(f"unbound package link: {path}")
    return [digest_path(folder / name) for name in ("package.json", "package-lock.json", "node_modules")]


def tool_inputs(live, recipe, runner):
    root, replay = live["ROOT"], live["replay"]
    packages = [live["OBSERVER_PACKAGES"]]
    if recipe.get("partial") and packages[0].resolve() != (root / "scripts/preview").resolve():
        packages.append(root / "scripts/preview")
    if "compare" in recipe:
        packages.append(root / "scripts/zkir")
    files = ["lean-toolchain", "midnight-releases.json", "runtime/Cargo.lock", "runtime/Cargo.toml",
             "runtime/rust-toolchain.toml", ".lake/build/bin/noctium"]
    commands = [["node", "--version"], ["cargo", "+1.100.0", "--version"],
                ["rustc", "+1.100.0", "--version"], ["lean", "--version"], ["lake", "--version"]]
    versions = [subprocess.check_output(command, cwd=root, text=True, timeout=30).strip()
                for command in commands]
    docker = live["docker"]("version", "--format", "{{.Client.Version}}/{{.Server.Version}}")
    if not all(versions) or not docker:
        raise ValueError("missing live tool version")
    compact = []
    if any("compact" in part for item in recipe.get("inputs", {}).values() for part in item["tree"].values()):
        compiler = Path(runner.external["COMPACTC"]).resolve()
        compact = [replay["digest_path"](path) for path in (
            compiler, compiler.with_name("compactc.bin"), runner.external["COMPACT_RUNTIME"])]
    return [compact, replay["digest_files"](root / path for path in files), sys.version, versions, docker,
            [installed(folder, replay["digest_path"]) for folder in packages]]
