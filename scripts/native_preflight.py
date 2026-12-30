"""Run affected native row checks against fresh output in a disposable source tree."""
import argparse
import ast
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

from cargo_target import check_runtime_profile, use_checkout_target
from code_rules.tools import ast_grep, rust_test_files, syntax_hits
from code_rules.sources import ToolError
import live_inputs
from paused_hosts import active

ROOT = Path(__file__).resolve().parents[1]
PAIR = "runtime/tests/typed_witness_localnet/pair.rs"
PINS = "scripts/proofs/replay-sdk-pair-finality.py"
UPDATE = "python3 -B scripts/replay-native-220.py committed --update"


def paths(*args):
    return set(subprocess.check_output(["git", *args, "-z"], cwd=ROOT).decode().split("\0")) - {""}


def check_pair(root):
    source = (root / PAIR).read_text()
    constants = dict(re.findall(r'const (ENTRYPOINT|MANIFEST): &str = "([^"]+)";', source))
    pins, = [ast.literal_eval(node.value) for node in ast.parse((root / PINS).read_text()).body
             if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "PINS"
                                                     for t in node.targets)]
    contract = constants["ENTRYPOINT"]
    expected, found = pins[contract][0], constants["MANIFEST"]
    if expected != found:
        raise ValueError(f"{contract} manifest expected {expected}, found {found} in {PAIR}. "
                         "Rebuild with python3 -B scripts/proofs/build-sdk-pair-deployments.py "
                         '--registry "$registry" --artifacts "$work/first" --parameters "$MIDNIGHT_PP" '
                         '--zkir "$PWD/build/zkir/bin/zkir" --bundle-cli "$CARGO_TARGET_DIR/debug/noctium-bundle" '
                         '--output "$work/pairs" (R9d-Pairs), then review MANIFEST.')


def check_live(root):
    recipes = json.loads((root / "docs/compatibility/native-live-recipes.json").read_bytes())
    for program in sorted({live_inputs.program(recipe) for recipe in active(recipes).values()}):
        listed = live_inputs.program_files(root, program)
        for name in sorted(listed):
            if not name.endswith(".rs") or not name.startswith(("runtime/tests/", "runtime/examples/")):
                continue
            path = root / name
            for relative in re.findall(r'#\[path\s*=\s*"([^"]+)"\]', path.read_text()):
                actual = str((path.parent / relative).resolve().relative_to(root))
                if actual not in listed:
                    raise ValueError(f"{program}: {name} reads {actual}, missing from live_inputs.program_files")


def check_calls(root):
    files = [str(p.relative_to(root)) for p in (root / "runtime/src/localnet").rglob("*.rs")]
    for hit in syntax_hits(root, files):
        if hit.rule == "call-without-origin":
            raise ValueError(f"{hit.path}:{hit.line}: pass the whole proof with its origin")


def separate_localnet_tests(root):
    """List the localnet test files that never held node code or the tests beside it."""
    folder = root / "runtime/src/localnet"
    sources = [folder.with_suffix(".rs"), *folder.rglob("*.rs")]
    found = rust_test_files(ast_grep(root, [str(p.relative_to(root)) for p in sources]))
    moved = {folder / "tests.rs", *(folder / "tests").glob("*.rs")}
    return {root / name for name in found} - moved


def check_sources(root):
    wrong = []
    for check in (check_pair, check_live, check_calls):
        try:
            check(root)
        except (OSError, ValueError, ToolError) as error:
            wrong.append(str(error))
    if wrong:
        raise ValueError("\n".join(wrong))


def program_source(root, program):
    """Return the root file of a suite: a binary with its tests, or a file of runtime/tests."""
    name = program.removeprefix("--bin ")
    return root / ("runtime/tests" if name == program else "runtime/src/bin") / f"{name}.rs"


def select(native, inventory, changed):
    replay = native["replay"]
    root = replay["ROOT"]
    rust = {p for p in changed if p.suffix == ".rs" and p.is_file()}
    changed = changed | {p for p in replay["repository_reads"](rust) if p.suffix == ".lean"}
    shared = bool(changed & replay["shared_files"]() - separate_localnet_tests(root)
                  or changed & {replay["RECIPES"], replay["SUITES"], replay["TABLE"]})
    origins = {p: o for p, o in inventory.origins.items() if "source" in o or "program" in o}
    selected = {p: o for p, o in origins.items()
                if shared or p in changed or changed & replay["lean_closure"](o.get("source") or o["program"])}
    checks, excluded = native["sort_checks"](inventory)
    if native["listing"](checks, excluded) != native["LIST"].read_text():
        raise ValueError("native row selection changed, review scripts/run-native-checks.py --list")
    chosen = {}

    def affected(program, recipe, reads):
        source = program_source(root, program)
        return (shared or source in changed
                or any(p.is_relative_to(folder)
                       for folder in (source.with_suffix(""), root / "runtime/tests/common") for p in changed)
                or changed & replay["recipe_reads"](recipe) or selected.keys() & set(reads))

    groups = {}
    registry = json.loads(replay["SUITES"].read_bytes())
    for group in ("plain", "emitted"):
        for program, entry in native["group_entries"](registry, group).items():
            recipe = entry if "env" in entry else inventory.recipes["targets"].get(program, {})
            if program == "--lib":
                reads = set().union(*(inventory.committed(name) for name in entry["only"]))
            else:
                reads = set(replay["committed_artifacts"](program_source(root, program)))
            if affected(program, recipe, reads):
                groups.setdefault(group, {})[program] = reads
    for group in ("proofs", "keyed"):
        for program, entry in native["group_entries"](registry, group).items():
            if program == "--lib":
                continue
            reads = replay["committed_artifacts"](program_source(root, program))
            if not reads or not affected(program, {}, reads):
                continue
            for name, places in inventory.locations.items():
                if (places == [(program, False, False)] and name in entry.get("only", [name])
                        and name not in entry.get("skip", {}) and name not in checks.get(program, [])):
                    inventory.recipes["tests"][name] = {"env": {}}
                    chosen.setdefault(program, []).append(name)
    for program, names in checks.items():
        for name in names:
            recipe = inventory.recipes["tests"].get(name) or inventory.recipes["targets"].get(program, {})
            reads = inventory.committed(name)
            if affected(program, recipe, reads):
                chosen.setdefault(program, []).append(name)
    for names in chosen.values():
        for name in names:
            selected.update((p, o) for p, o in inventory.committed(name).items() if p in origins)
    for suites in groups.values():
        for reads in suites.values():
            selected.update((p, origins[p]) for p in reads if p in origins)
    return selected, chosen, groups


def stage(replay, origins):
    replay["STATE"].mkdir(parents=True, exist_ok=True)
    replay["build_compiler"](replay["origin_sources"](origins))
    _, stale = replay["compare_artifacts"](origins)
    return replace_stale(replay, stale)


def replace_stale(replay, stale):
    for path, fresh in sorted(stale.items()):
        expected = replay["digest_path"](fresh)
        found = replay["tree_digest"](path) or "missing"
        print(f"{path.relative_to(replay['ROOT'])} expected {expected}, found {found}. "
              f"Refresh with {UPDATE}", flush=True)
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(fresh, path)
    return len(stale)


def run(root, changes):
    target = use_checkout_target(ROOT, {}) / "native-preflight"
    os.environ.update(NATIVE220_ROOT=str(root), NATIVE220_STATE=str(root / "build/native-220"),
                      CARGO_TARGET_DIR=str(target), CARGO_NET_OFFLINE="true")
    native = runpy.run_path(str(ROOT / "scripts/run-native-checks.py"))
    replay = native["replay"]
    try:
        inventory = replay["Inventory"]()
        origins, checks, groups = select(native, inventory, {root / name for name in changes})
        wanted = sum(map(len, checks.values()))
        print(f"{len(origins)} compiler outputs, {wanted} checks in {sorted(checks)}", flush=True)
        for group, suites in groups.items():
            print(f"{group} suites: {sorted(suites)}", flush=True)
        stale = stage(replay, origins) if origins else 0
        if checks:
            ran, reused, failed = native["run_checks"](inventory, checks, sorted(checks))
            if failed or ran + reused != wanted:
                raise ValueError(f"{ran} passed, {reused} reused, failed {failed}")
        for group, suites in groups.items():
            feature, tests = native["group_checks"](group)
            selected = {program: tests[program] for program in suites}
            if failures := native["run_group"](inventory, group, feature, selected):
                raise ValueError(f"failed {group} suites: {failures}")
        if stale:
            raise ValueError(f"{stale} stale outputs, fresh copies tested only in scratch")
    except replay["ReplayError"] as error:
        logs = replay["STATE"] / "logs"
        for path in logs.glob("*.log"):
            if str(path) in str(error) or str(path.relative_to(replay["STATE"])) in str(error):
                print(path.read_text(errors="replace")[-3000:], file=sys.stderr)
        raise ValueError(str(error)) from error


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--base", default="main")
    selection.add_argument("--changed", nargs="+")
    selection.add_argument("--sources", action="store_true", help="only the checks that need no build")
    args = parser.parse_args()
    check_runtime_profile()
    check_sources(ROOT)
    if args.sources:
        return
    new = paths("ls-files", "--others", "--exclude-standard")
    changes = args.changed or (paths("diff", "--name-only", "--no-renames", "--merge-base", args.base) | new)
    if not changes:
        print("No changed files. Pair manifest, live inputs and call origins checked.")
        return
    parent = ROOT / "build/experiments"
    parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=parent, prefix="native-preflight-") as folder:
        root = Path(folder)
        for name in paths("ls-files") | new:
            source = ROOT / name
            if source.is_file():
                target = root / name
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(source, target)
        (ROOT / ".lake").mkdir(exist_ok=True)
        (root / ".lake").symlink_to(ROOT / ".lake", target_is_directory=True)
        run(root, changes)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, ToolError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
