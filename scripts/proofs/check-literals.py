#!/usr/bin/env python3
"""Compare the circuits and plans written out in proofs/ with fresh compiler output.

  check-literals.py [--jobs N] [CHECKER ...]

A proof about a compiled contract names the contract's circuit or plan as a Lean literal. The
proof says nothing about the contract when the literal is out of date. Each checker in CHECKERS
reads fresh output and compares it with the literals it uses. A proof that reads the token
artifacts while it compiles is a checker too.

REPLAYED names the checkers that another CI job runs on fresh output. Every literal in a file
that they import counts as checked, used or not. The run fails when a checker fails, when a
literal without a checker is not in unchecked-literals.json, and when that list names a literal
that has a checker. A theorem that names wires is no literal: its proof fails when the definition
that it speaks about changes. NOT_COMPILED lists the files whose matches are not compiler output.
A cited theorem can also assume that a reader accepts the compiler output. The run fails when no
checker that imports its module runs that reader, and when a checker accepts a compiled plan with
an unknown field. unchecked-assumptions.json names the known cases and their reasons.
The run does not see a literal in an example or in another command without a name, and it does not
see a circuit that a theorem writes out itself.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import reader_assumptions as assumptions

ROOT = Path(__file__).resolve().parents[2]
TARGET = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
LEDGER = ("--emit", "ledger")
WITNESS = (*LEDGER, "--emit", "witness")
TOKEN = "examples/openzeppelin/ConfidentialToken.lean"
EMISSIONS = {
    "scalar": (
        "tests/WitnessSource.lean", *WITNESS, "--emit", "control", "--bindings", "typescript",
    ),
    "constructor": ("tests/ConstructorPreflight.lean", *LEDGER, "--bindings", "typescript"),
    "composition": ("examples/EligibilityEscrowComposition.lean", *WITNESS),
    "escrow": ("examples/EligibilityEscrow.lean", *LEDGER),
    "claim-standalone": ("examples/PrivateClaim.lean", "--emit", "standalone"),
    "claim": ("examples/PrivateClaim.lean", *LEDGER),
    "bounded-dedup": ("examples/BoundedScalars.lean", *LEDGER, "--dedup-range-checks"),
    "bounded-standalone": ("examples/BoundedScalars.lean", "--emit", "standalone"),
    "bounded": ("examples/BoundedScalars.lean", *LEDGER),
    "guarded-cell": ("tests/GuardedScalarCellAdmission.lean", *LEDGER),
    "counter": ("examples/PrivateStateCounter.lean", *WITNESS),
    "helpers": ("tests/HelperLowering.lean", *WITNESS),
    "opaque": ("tests/OpaqueByteWitnessCell.lean",),
    "guarded/baseline": ("tests/GuardedWitness.lean", *WITNESS),
    "guarded/optimized": ("tests/GuardedWitness.lean", *WITNESS, "--dedup-range-checks"),
    "token": (TOKEN, *WITNESS),
    "token-dedup": (TOKEN, *WITNESS, "--dedup-range-checks"),
}
MINT = "OpenZeppelinPort.ConfidentialToken.mint"
CHECKERS = {
    "BoundedScalarsABI": ("{bounded}", "/dev/null"),
    "BoundedScalarsHistoryReplay": ("{bounded}", "/dev/null"),
    "BoundedScalarsReconstruction": ("{bounded}",),
    "BurnPlanHistories": ("{token}",),
    "CacheArtifactReaders": (),
    "ConfidentialTokenMintFreshSupply": (f"{{token}}/{MINT}.impact.json",),
    "ConfidentialTokenMintNativeObservers": (),
    "ConfidentialTokenMintReplay": (f"{{token}}/{MINT}", f"{{token-dedup}}/{MINT}"),
    "ConfidentialTokenMintSuccessor": (),
    "ConfidentialTokenRewriteChecks": (),
    "CounterArtifactReaders": ("{counter}",),
    "EligibilityEscrowArtifactCheck": (
        "{escrow}/EligibilityEscrow.release.impact.json",
        "{escrow}/EligibilityEscrow.release.zkir",
    ),
    "EligibilityRegistryCheck": ("{composition}",),
    "EscrowVaultCheck": (
        "{composition}/EscrowVault.release.zkir",
        "{composition}/EscrowVault.release.impact.json",
    ),
    "GuardedArtifactReaders": ("{guarded-cell}",),
    "GuardedWitnessComparison": ("{guarded}",),
    "HelperArtifactReaders": ("{helpers}",),
    "MintInitialMemory": (f"{{token}}/{MINT}", f"{{token-dedup}}/{MINT}"),
    "MintCommittedReleaseControls": (),
    "OpaqueByteWitnessReplay": ("{opaque}",),
    "PrivateClaimArtifactReaders": ("{claim-standalone}", "{claim}", TARGET),
    "PrivateClaimConstructor": ("{claim}",),
    "PrivateClaimImpactLowering": ("{claim}",),
    "PrivateClaimNativeHistory": ("{claim}",),
    "ScalarArtifactReaders": ("{bounded}", "{bounded-dedup}", "{bounded-standalone}"),
    "SDKArtifactReaders": ("{constructor}", "{scalar}"),
    "SDKCallerObservers": ("{scalar}",),
    "SDKCommitRecovery": ("{scalar}",),
    "SDKConstructorInspectOperation": ("{constructor}",),
    "SDKConstructorInspectReconstruction": ("{constructor}",),
    "SDKConstructorInspectVerification": ("{constructor}",),
    "SDKDeploymentReplies": ("{scalar}",),
    "SDKInitializerOperation": ("{constructor}",),
    "SDKInitializerVerification": ("{constructor}",),
    "SDKPairArgumentsOperation": ("{scalar}",),
    "SDKPairArgumentsReconstruction": ("{scalar}",),
    "SDKPairArgumentsVerification": ("{scalar}",),
    "SDKPairCallerOperation": ("{scalar}",),
    "SDKPairCallerReconstruction": ("{scalar}",),
    "SDKPairCallerVerification": ("{scalar}",),
    "SDKPairComposition": ("{scalar}",),
    "SDKPairObservers": ("{scalar}",),
    "SDKPairWitnessOperation": ("{scalar}",),
    "SDKPairWitnessReconstruction": ("{scalar}",),
    "SDKPairWitnessVerification": ("{scalar}",),
    "SDKScalarABI": ("{scalar}",),
    "SDKScalarContinuation": ("{scalar}",),
    "SDKScalarControl": ("{scalar}",),
    "SDKScalarControlElaboration": ("{scalar}",),
    "SDKScalarElaborationJoin": ("{scalar}",),
    "SDKScalarFinality": ("{scalar}",),
    "SDKScalarNative": ("{scalar}",),
    "SDKScalarReconstruction": ("{scalar}",),
    "SDKScalarRecording": (),
    "SDKScalarRefusal": ("{scalar}",),
    "SDKScalarReplay": (),
    "SDKScalarSecondRecovery": ("{scalar}",),
    "SDKScalarStagedRefusal": ("{scalar}",),
    "SDKScalarStatement": ("{scalar}",),
    "SDKScalarStatementJoin": ("{scalar}",),
    "TokenArtifactReaders": ("{token}",),
}
PLAN_CONTROLS = {
    **{name: ("scalar/TypedWitness.ScalarWitness.claim",) for name in (
        "SDKCommitRecovery", "SDKDeploymentReplies", "SDKScalarControl",
        "SDKScalarControlElaboration",
        "SDKScalarElaborationJoin", "SDKScalarFinality", "SDKScalarRefusal",
        "SDKScalarSecondRecovery", "SDKScalarStagedRefusal")},
    "SDKConstructorInspectVerification": ("constructor/ConstructorPreflight.inspect",),
    "SDKPairArgumentsVerification": ("scalar/TypedWitness.PairCallArguments.claim",),
    "SDKPairCallerVerification": ("scalar/TypedWitness.PairCaller.forward",),
    "SDKPairWitnessVerification": ("scalar/TypedWitness.PairWitness.claim",),
    "BurnPlanHistories": tuple(f"token/OpenZeppelinPort.ConfidentialToken.{entry}"
                               for entry in ("burn", "burnFrom")),
    "CounterArtifactReaders": ("counter/NoctiumExamples.PrivateStateCounter.advance",),
    "GuardedArtifactReaders": ("guarded-cell/GuardedScalarCellAdmission.update",),
    "HelperArtifactReaders": tuple(f"helpers/HelperLowering.Vault.{entry}"
                                   for entry in ("transfer", "batch", "settle")),
    "MintInitialMemory": (f"token/{MINT}",),
    "PrivateClaimArtifactReaders": ("claim/PrivateClaim.claim",),
    "PrivateClaimConstructor": ("claim/PrivateClaim.claim",),
    "ScalarArtifactReaders": ("bounded/BoundedScalars.apply", "bounded-dedup/BoundedScalars.apply"),
    "TokenArtifactReaders": tuple(f"token/OpenZeppelinPort.ConfidentialToken.{entry}" for entry in (
        "approve", "transfer", "registerWithKey", "sweep", "transferFrom", "_move", "clearMemos",
        "burn", "burnFrom")),
    "SDKArtifactReaders": (
        "constructor/ConstructorPreflight.inspect", "scalar/TypedWitness.PairCallArguments.claim",
        "scalar/TypedWitness.PairCaller.forward", "scalar/TypedWitness.PairWitness.claim",
        "scalar/TypedWitness.ScalarWitness.claim",
    ),
}
REPLAYED = {
    "BurnFromNative": "replay-confidential-token-transfer.sh",
    "DirectBurnNative": "replay-confidential-token-transfer.sh",
    "EffectCallReplay": "replay-effect-calls.sh",
    "SDKComparisonCost": "replay-sdk-rewrites.sh",
    "ShippedOperations": "replay-shipped-operations.sh",
    "TokenCallNative": "replay-confidential-token-transfer.sh",
}
UNCHECKED = ROOT / "scripts/proofs/unchecked-literals.json"
UNSUPPORTED = ROOT / "scripts/proofs/unchecked-assumptions.json"
NOT_COMPILED = {
    "proofs/ConfidentialTokenMintActivityPrivacy.lean":
        "It names two wires of the layout in ConfidentialTokenMintLayout.",
    "proofs/ConfidentialTokenReviewedSettlement.lean":
        "It names one circuit input in a statement about a run.",
    "proofs/EligibilityEscrowSourceRefusal.lean":
        "Its match is the name of a contract field.",
    "proofs/RangeDedupDecision.lean":
        "Its rows are made up to test the decision.",
}
WIRE = re.compile(r'"%\w|"tag"|ScheduledOperation|"op"')
KEYWORD = re.compile(r"\b(?:theorem|lemma|def|abbrev|instance|opaque|structure|inductive)\b")
TEXT_OR_COMMENT = re.compile(r'''"(?:\\.|[^"\\])*"|'"'|(/-.*?-/|--[^\n]*)''', re.DOTALL)


def load_lean_runner():
    path = ROOT / "scripts/check-unrun-lean.py"
    spec = importlib.util.spec_from_file_location("lean_files", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def literal_lines(source: str) -> list[int]:
    """The lines, from 0, that hold a wire name or an operation of a circuit or plan."""
    blank = TEXT_OR_COMMENT.sub(
        lambda found: re.sub(r"[^\n]", " ", found[1]) if found[1] else found[0], source)
    return [number for number, line in enumerate(blank.split("\n")) if WIRE.search(line)]


def owner(declarations: dict[str, list[int]], line: int) -> str | None:
    holding = [name for name, span in declarations.items() if span[0] <= line <= span[2]]
    return min(holding, key=lambda name: declarations[name][2] - declarations[name][0],
               default=None)


def is_theorem(source: str, span: list[int]) -> bool:
    keyword = KEYWORD.search("\n".join(source.split("\n")[span[0]:span[2] + 1]))
    return keyword is not None and keyword.group() in ("theorem", "lemma")


def uses(index: dict) -> dict[str | None, set[str]]:
    """Map each declaration to the names it uses. None collects those of the file's commands."""
    found: dict[str | None, set[str]] = {}
    for reference, places in index["references"].items():
        name = json.loads(reference).get("c", {}).get("n")
        for place in places["usages"]:
            found.setdefault(place[4] if len(place) > 4 else None, set()).add(name)
    return found


def reached(graph: dict[str | None, set[str]], roots: set[str]) -> set[str]:
    seen: set[str] = set()
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending += graph.get(name, ())
    return seen


def unchecked(indexes: dict[str, dict], readers: set[str], literals: set[str]) -> list[str]:
    """Literals that no declaration or command of a reader uses, directly or through others."""
    graph: dict[str | None, set[str]] = {}
    roots: set[str] = set()
    for source, index in indexes.items():
        used = uses(index)
        if source in readers:
            roots |= set(index["decls"]).union(*used.values())
        for name, names in used.items():
            graph.setdefault(name, set()).update(names)
    seen = reached(graph, roots)
    faults = []
    for source in sorted(literals):
        if source not in indexes:
            faults.append(f"{source}: no checker imports it")
            continue
        declarations = indexes[source]["decls"]
        text = (ROOT / source).read_text()
        owners = {owner(declarations, line) for line in literal_lines(text)} - {None} - seen
        faults += [f"{source}: no checker uses {name}" for name in sorted(owners)
                   if not is_theorem(text, declarations[name])]
    return faults


def imported(graph: dict[str, dict[str, str]], sources: set[str]) -> set[str]:
    return reached({name: set(found.values()) for name, found in graph.items()}, sources)


def compare_with_list(faults: list[str], listed: dict[str, list[str]],
                      list_name: str = UNCHECKED.name) -> list[str]:
    """Return each fault that the list lacks and each list entry that is no longer a fault."""
    known = {entry for entries in listed.values() for entry in entries}
    return [fault for fault in faults if fault not in known] + [
        f"{list_name} still lists: {entry}" for entry in sorted(known - set(faults))]


def coverage_faults(
    graph: dict[str, dict[str, str]],
    jobs: dict[tuple, set[tuple]],
    readers: set[str],
    literals: set[str],
    scratch: Path,
) -> list[str]:
    indexes = {}
    for module, source in jobs:
        index = (scratch / module.replace(".", "/")).with_suffix(".ilean")
        if index.is_file():
            indexes[source] = json.loads(index.read_text())
    replayed = imported(graph, {f"scripts/proofs/{name}.lean" for name in REPLAYED})
    faults = unchecked(indexes, readers, literals - replayed)
    return compare_with_list(faults, json.loads(UNCHECKED.read_text()))


def changed_plan_fault(lean: list[str], emitted: dict[str, Path], scratch: Path,
                       case: tuple[str, str]) -> str | None:
    """Change one plan per run so a successful sibling cannot hide an ignored reader result."""
    name, stem = case
    key, file = stem.split("/", 1)
    with TemporaryDirectory(dir=scratch) as directory:
        target = Path(directory) / key
        shutil.copytree(emitted[key], target)
        assumptions.change_entrypoint(target / f"{file}.impact.json")
        paths = emitted | {key: target}
        arguments = [argument.format_map(paths) for argument in CHECKERS[name]]
        _, code, _, _ = run_checker(lean, name, arguments)
        if code == 0:
            return f"{name}: accepts a changed entrypoint in {stem}.impact.json"
    return None


def assumption_faults(lean: list[str], graph: dict[str, dict[str, str]], cited: set[str],
                      words: set[str], names: list[str], emitted: dict[str, Path],
                      scratch: Path, workers: int) -> list[str]:
    """Return each assumption about compiler output that no checker tests."""
    modules = {name: f"scripts.proofs.{name}" for name in names}
    readers = assumptions.driver_readers(lean, ROOT, list(modules.values()), workers)
    checkers = []
    for name, module in modules.items():
        driver = f"scripts/proofs/{name}.lean"
        direct, reached_readers = readers[module]
        dependencies = {path[:-5].replace("/", ".") for path in imported(graph, {driver})}
        checkers.append((dependencies | direct, reached_readers))
    theorems = assumptions.cited_theorems(lean, ROOT, cited, words, scratch)
    faults = assumptions.unsupported(theorems, checkers)
    changed = {}
    for name, path in emitted.items():
        changed[name] = scratch / "unknown-field" / name
        shutil.copytree(path, changed[name])
        assumptions.add_unknown_field(changed[name])
    plans = [name for name in names if CHECKERS[name]]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for name, code, _, _ in pool.map(lambda name: run_checker(
                lean, name, [argument.format_map(changed) for argument in CHECKERS[name]]), plans):
            if code == 0:
                faults.append(f"{name}: accepts a compiled plan with an unknown field")
        cases = [(name, stem) for name in names for stem in PLAN_CONTROLS.get(name, ())]
        results = pool.map(lambda case: changed_plan_fault(lean, emitted, scratch, case), cases)
        faults.extend(fault for fault in results if fault)
    return compare_with_list(faults, json.loads(UNSUPPORTED.read_text()), UNSUPPORTED.name)


def emit(name: str, scratch: Path) -> None:
    output = scratch / "emitted" / name
    source, *options = EMISSIONS[name]
    command = [".lake/build/bin/noctium", "compile", source, "--target", TARGET, *options]
    subprocess.run([*command, "--output", str(output)], check=True, stdout=subprocess.DEVNULL)


def emit_for(names: list[str], scratch: Path, workers: int) -> dict[str, Path]:
    """Compile what the checkers read. Return the directory of each placeholder."""
    wanted = {match for name in names for argument in CHECKERS[name]
              for match in re.findall(r"{([\w-]+)}", argument)} | {"token"}
    outputs = [name for name in EMISSIONS if name.split("/")[0] in wanted]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(lambda name: emit(name, scratch), outputs))
    return {name: scratch / "emitted" / name for name in wanted}


def run_checker(lean: list[str], name: str, arguments: list[str]) -> tuple[str, int, str, float]:
    source = f"scripts/proofs/{name}.lean"
    env = os.environ.copy()
    if name == "CounterArtifactReaders":
        env["NOCTIUM_COUNTER_ARTIFACTS"], = arguments
        command = [*lean, "--root=.", source]
    else:
        command = [*lean, "--root=.", "--run", source, *arguments]
    started = time.monotonic()
    result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                            check=False, env=env)
    if name == "CounterArtifactReaders" and result.returncode == 0 and (
            "PrivateStateCounter.advance certificate matched" not in result.stdout.splitlines()):
        raise RuntimeError("counter artifact check did not run")
    return name, result.returncode, result.stdout.strip(), time.monotonic() - started


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4, help="programs to run at once")
    parser.add_argument("checkers", nargs="*", help="run only these and skip the coverage check")
    parser.add_argument("--before-host-recovery", action="store_true",
                        help="defer SDKDeploymentReplies until the mandatory full run after R14")
    args = parser.parse_args()
    if args.before_host_recovery and args.checkers:
        parser.error("the pre-recovery pass requires the full checker inventory")
    os.chdir(ROOT)
    lean_files = load_lean_runner()
    files = lean_files.repository_files(ROOT)
    graph = lean_files.imports(ROOT, {name for name in files if name.endswith(".lean")})
    names = args.checkers or sorted(CHECKERS)
    running_names = names.copy()
    if args.before_host_recovery:
        running_names.remove("SDKDeploymentReplies")
        print("SDKDeploymentReplies waits for R14. The full run follows host recovery.")
    readers = {f"scripts/proofs/{name}.lean" for name in names}
    if not args.checkers:
        readers |= {name for name in graph if name.startswith("proofs/")
                    and lean_files.TOKEN_FIXTURE in (ROOT / name).read_text()}
    literals = {name for name in graph if name.startswith("proofs/")
                and literal_lines((ROOT / name).read_text())} - set(NOT_COMPILED)
    words = assumptions.named_words(ROOT)
    proofs = [name for name in graph if name.startswith("proofs/")]
    cited = set() if args.checkers else assumptions.named_sources(ROOT, proofs, words)
    parent = ROOT / "build/experiments"
    parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=parent, prefix="literals.") as directory:
        scratch = Path(directory)
        lean = lean_files.lean_command(scratch)
        emitted = emit_for(names, scratch, args.jobs)
        os.environ[lean_files.TOKEN_FIXTURE] = str(emitted["token"])
        jobs = lean_files.jobs_for(sorted(readers | cited), graph)
        failures = lean_files.compile_jobs(lean, jobs, {}, args.jobs, scratch)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            running = [pool.submit(run_checker, lean, name,
                                   [argument.format_map(emitted) for argument in CHECKERS[name]])
                       for name in running_names]
            for future in running:
                name, code, output, seconds = future.result()
                print(f"{'FAIL' if code else 'ok'} {seconds:.1f}s {name}: {output[-300:]}",
                      flush=True)
                failures += code != 0
        faults = []
        if not args.checkers:
            faults = coverage_faults(graph, jobs, readers, literals, scratch)
            faults += assumption_faults(lean, graph, cited, words, names, emitted, scratch, args.jobs)
    print("\n".join(faults), file=sys.stderr)
    print(f"{len(running_names)} checkers, {failures} failed. {len(literals)} files with literals, "
          f"{len(faults)} differences from {UNCHECKED.name} and {UNSUPPORTED.name}.")
    return 1 if failures or faults else 0


if __name__ == "__main__":
    sys.exit(main())
