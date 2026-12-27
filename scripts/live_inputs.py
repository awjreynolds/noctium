import json
import re

INDEXER_REFERENCE = "tests/standard-helper-event-localnet-evidence.json"
OTHER_TESTS = {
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
        if target == "deployment_audit":
            folders.append("examples/claim_deployment")
    for folder in folders:
        files.update(p for p in (runtime / folder).rglob("*") if p.is_file())
    found = {str(p.relative_to(root)) for p in files}
    if target == "deployment_audit":
        found.add("scripts/compiler_identity.py")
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
    programs, ancestors = {}, {}
    if any(recipes[n].get("indexer") for n in graph["R9b"]["outputs"]) and INDEXER_REFERENCE not in owners:
        raise ValueError("missing producer for the indexer reference")
    for step in order:
        parents = graph[step]["after"]
        ancestors[step] = set(parents).union(*(ancestors[p] for p in parents))
    for name in graph["R9b"]["outputs"]:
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
