#!/usr/bin/env python3
"""Set up one proof exercise in a new directory, then judge the finished files.

The participant pages are in docs/development/exercises. Both commands work offline.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
# scripts/check-unrun-lean.py looks for these paths. It must not compile the files on their own.
START = {
    "ClaimProperty": ROOT / "tests/exercises/start/ClaimProperty.lean",
    "RegistryProperty": ROOT / "tests/exercises/start/RegistryProperty.lean",
    "Voucher": ROOT / "tests/exercises/start/Voucher.lean",
    "VoucherProof": ROOT / "tests/exercises/start/VoucherProof.lean",
    "Terms": ROOT / "tests/exercises/start/Terms.lean",
    "LooseQuota": ROOT / "tests/exercises/start/LooseQuota.lean",
    "Booth": ROOT / "tests/exercises/start/Booth.lean",
    "BoothProof": ROOT / "tests/exercises/start/BoothProof.lean",
    "Quota": ROOT / "tests/exercises/start/Quota.lean",
    "QuotaProof": ROOT / "tests/exercises/start/QuotaProof.lean",
    "Joint": ROOT / "tests/exercises/start/Joint.lean",
}
CORPUS = runpy.run_path(str(ROOT / "tests/proof-corpus/corpus.py"))
require = CORPUS["require"]
PROFILE = ROOT / "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
NOCTIUM = ROOT / ".lake/build/bin/noctium"
SOURCE_EFFECTS = "Noctium.Verification.SourceEffects"
# The empty-kernel replay imports this module.
REPLAY = "Noctium.Verification.GenericStateExportAudit"

# `files` compile in this order. `given` files must stay as supplied. `proofs` files hold the
# fixed statements. `operations` are the arguments of `noctium proof check`.
EXERCISES = {
    "claim-property": {
        "support": ["proofs.PrivateClaimVerification"],
        "files": ["ClaimProperty"],
        "proofs": ["ClaimProperty"],
        "operations": [["ClaimProperty", "PrivateClaim.claim", "ClaimProperty.policy"]],
    },
    "registry-property": {
        "support": ["proofs.EligibilityRegistryPrivacy"],
        "files": ["RegistryProperty"],
        "proofs": ["RegistryProperty"],
        "operations": [
            ["RegistryProperty", "EligibilityRegistry.authorize", "RegistryProperty.policy"]
        ],
    },
    "voucher-operation": {
        "libraries": [SOURCE_EFFECTS],
        "files": ["Voucher", "VoucherProof"],
        "proofs": ["VoucherProof"],
        "contracts": ["Voucher"],
        "operations": [["VoucherProof", "Voucher.redeem", "VoucherProof.policy"]],
    },
    "booth-caller": {
        "libraries": [SOURCE_EFFECTS, "Noctium.Verification.AtomicPair"],
        "files": ["Terms", "Booth", "BoothProof"],
        "given": ["Terms"],
        "proofs": ["BoothProof"],
        "contracts": ["Booth"],
    },
    "quota-callee": {
        "libraries": [SOURCE_EFFECTS, "Noctium.Verification.AtomicPair"],
        "files": ["Terms", "Quota", "QuotaProof"],
        "given": ["Terms"],
        "proofs": ["QuotaProof"],
        "contracts": ["Quota"],
    },
    "joint-invariant": {
        "libraries": [SOURCE_EFFECTS, "Noctium.Verification.AtomicPair"],
        "files": ["Terms", "LooseQuota", "Booth", "BoothProof", "Quota", "QuotaProof", "Joint"],
        "given": ["Terms", "LooseQuota"],
        "proofs": ["BoothProof", "QuotaProof", "Joint"],
        "contracts": ["Booth", "Quota"],
    },
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SORRY = "declaration uses `sorry`"
HOLE = re.compile(r"\n  (?:sorry|True)$")


def run(args, env, cwd=ROOT):
    result = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True, timeout=1800)
    output = (result.stdout + result.stderr).strip()
    require(result.returncode == 0, f"{Path(args[0]).name} failed:\n{output}")
    return output


def lake(*args):
    """Run Lake with the shared build settings, so that every script reuses one build."""
    script = 'source scripts/noctium-dev-env.sh && exec lake "$@"'
    return run(["bash", "-c", script, "lake", *args], None)


def start(name, work):
    """Copy the starting files and compile the repository modules they import."""
    exercise = EXERCISES[name]
    require(not work.exists(), f"{work} already exists")
    work.mkdir(parents=True)
    began = time.monotonic()
    lake("build", "noctium", "Noctium.Verification", REPLAY, *exercise.get("libraries", []))
    support = work / "support"
    support.mkdir()
    if modules := exercise.get("support"):
        env = CORPUS["prepare"](support, modules)
        paths = {"PATH": env["PATH"], "LEAN_PATH": f"{work}{os.pathsep}{env['LEAN_PATH']}"}
    else:
        paths = json.loads(lake("env", sys.executable, "-c", PRINT_PATHS))
        paths["LEAN_PATH"] = f"{work}{os.pathsep}{paths['LEAN_PATH']}"
    paths["PATH"] = f"{NOCTIUM.parent}{os.pathsep}{paths['PATH']}"
    (support / "environment.json").write_text(json.dumps(paths) + "\n")
    for module in exercise["files"]:
        shutil.copy(START[module], work)
    print(f"support compiled in {time.monotonic() - began:.1f} s")
    for module in exercise["files"]:
        print(f"wrote {module}.lean{' (keep as supplied)' if is_given(name, module) else ''}")


PRINT_PATHS = (
    "import json, os; print(json.dumps({k: os.environ[k] for k in ('PATH', 'LEAN_PATH')}))"
)


def is_given(name, module):
    return module in EXERCISES[name].get("given", [])


def load_paths(work):
    path = work / "support/environment.json"
    require(path.is_file(), "this directory was not made by `exercise.py start`")
    return json.loads(path.read_text())


def print_environment(_name, work):
    for key, value in load_paths(work).items():
        print(f"export {key}={shlex.quote(value)}")


def compile_file(work, module, env):
    """Compile one file. Print its diagnostics and return the lines which still use `sorry`."""
    began = time.monotonic()
    output = run(["lean", "--root", ".", "-o", f"{module}.olean", f"{module}.lean"], env, cwd=work)
    print(f"{module}.lean compiled in {time.monotonic() - began:.1f} s")
    unfinished = [line for line in output.splitlines() if line.endswith(SORRY)]
    print("".join(f"{line}\n" for line in output.splitlines() if line not in unfinished), end="")
    return [line.split(": warning")[0] for line in unfinished]


def compile_files(name, work, only=None):
    """Compile the exercise files in order, or one of them against its compiled imports."""
    env = dict(os.environ, **load_paths(work))
    files = EXERCISES[name]["files"]
    require(only is None or only in files, f"choose one of {', '.join(files)}")
    for module in files:
        supplied = START[module].read_bytes()
        require(
            not is_given(name, module) or (work / f"{module}.lean").read_bytes() == supplied,
            f"{module}.lean must stay as supplied",
        )
    unfinished = []
    for module in [only] if only else files:
        unfinished += compile_file(work, module, env)
    if unfinished:
        print(f"still to prove: {', '.join(unfinished)}")
    return env, unfinished


def binder_names(signature):
    """List the argument names written before a declaration's own colon."""
    names, depth, group = [], 0, ""
    for character in signature:
        if character in "({[":
            depth += 1
            group = "" if depth == 1 else group + character
        elif character in ")}]":
            depth -= 1
            if depth == 0:
                names += group.split(" :", 1)[0].split()
            group += character
        elif depth:
            group += character
        elif character == ":":
            return names
    raise ValueError("a starting file has a declaration without a type")


def restate(module, declaration, kind, name):
    """Fill one hole from the submission, or require an unchanged definition."""
    judged = f"@{module}.{name}"
    hole = HOLE.search(declaration)
    if kind != "theorem" and not hole:
        return f"{declaration}\n\ntheorem {name}_unchanged : @{name} = {judged} := rfl"
    require(hole, f"{module}.{name} has no hole")
    signature = declaration[declaration.index(name) + len(name) :]
    term = " ".join([judged, *binder_names(signature)])
    return declaration[: hole.start()] + (f" exact {term}" if kind == "theorem" else f"\n  {term}")


def judge_source(module, text):
    """Restate the starting file with its own definitions, and fill each hole from the submission.

    Lean then rejects a submission whose statements or fixed definitions differ. The
    second result lists the theorems which the caller must check for axioms. The third
    lists the definitions which the participant writes.
    """
    judge = f"{module}Judge"
    text = text.replace(f"namespace {module}\n", f"namespace {judge}\n", 1)
    text = text.removesuffix(f"\nend {module}\n")
    parts, holes = [f"import {module}"], []
    for part in re.split(r"\n(?=(?:theorem|def|abbrev) )|\n\n", text):
        part = part.rstrip()
        if found := re.search(r"^(theorem|def|abbrev) (\w+)", part, re.M):
            kind, name = found.groups()
            if kind != "theorem" and HOLE.search(part):
                holes.append(f"{judge}.{name}")
            part = restate(module, part, kind, name)
        parts.append(part)
    source = "\n\n".join([*parts, f"end {judge}"]) + "\n"
    theorems = [f"{judge}.{name}" for name in re.findall(r"^theorem (\w+)", source, re.M)]
    return source, theorems, holes


def compile_judge(scratch, module, source, env):
    try:
        CORPUS["compile_module"](scratch, f"{module}Judge", source, env)
    except ValueError as error:
        failed = re.search(rf"{module}Judge\.lean:(\d+):", str(error))
        require(failed, str(error))
        above = "\n".join(source.splitlines()[: int(failed[1])])
        name = re.findall(r"^(?:theorem|def|abbrev) (\w+)", above, re.M)[-1]
        raise ValueError(
            f"{module}.{name.removesuffix('_unchanged')} differs from the starting file"
        ) from None


def fingerprint(judges, holes, env):
    """Read the compiled judge modules without loading any syntax from the submission."""
    script = str(HERE / "Fingerprint.lean")
    output = run(["lean", "--run", script, json.dumps(judges), json.dumps(holes)], env)
    return {row[0]: row[1:] for row in json.loads(output)}


def check_meaning(name, scratch, sources, holes, env):
    """Require the fixed statements to mean what they mean against the starting files.

    A macro, instance or shadowing name in a submission could change how Lean reads the
    judge source. The compiled statements would then differ from the ones built here.
    """
    expected = scratch / "expected"
    expected.mkdir()
    expected_env = CORPUS["with_path"](expected, env)
    for module in EXERCISES[name]["files"]:
        shutil.copy(START[module], expected)
        run(
            ["lean", "--root", ".", "-o", f"{module}.olean", f"{module}.lean"],
            expected_env,
            cwd=expected,
        )
    for judge, source in sources.items():
        CORPUS["compile_module"](expected, judge, source, expected_env)
    fixed = fingerprint(list(sources), holes, expected_env)
    submitted = fingerprint(list(sources), holes, env)
    changed = sorted(
        key for key in fixed.keys() | submitted if fixed.get(key) != submitted.get(key)
    )
    require(not changed, f"the submission changes the meaning of {', '.join(changed)}")


def check_statements(name, work, scratch, env):
    """Check every fixed statement and its axioms, then replay the proofs in an empty kernel."""
    env = CORPUS["with_path"](scratch, env)
    sources, theorems, holes = {}, [], []
    for module in EXERCISES[name]["proofs"]:
        source, names, filled = judge_source(module, START[module].read_text())
        compile_judge(scratch, module, source, env)
        sources[f"{module}Judge"] = source
        theorems.extend(names)
        holes.extend(filled)
    check_meaning(name, scratch, sources, holes, env)
    judges = list(sources)
    # `freeze` also refuses a proof which rests on `sorry` or any other extra axiom.
    CORPUS["freeze"](scratch, judges, theorems, env)
    model = scratch / "model.ndjson"
    anchors = [CORPUS["anchor"](item) for item in theorems]
    CORPUS["export"]("FrozenStatements", anchors, model, CORPUS["with_path"](scratch, env))
    rows = CORPUS["replay"](scratch, model, judges, [(item, item) for item in theorems], env)
    errors = [row["error"] for row in rows if "error" in row]
    require(not errors, f"the empty kernel rejected a proof: {'; '.join(errors)}")
    extra = sorted({axiom for row in rows for axiom in row["axioms"]} - AXIOMS)
    require(not extra, f"a proof rests on {', '.join(extra)}")
    print(f"{len(theorems)} fixed statements hold and replay in an empty kernel")


def check_contracts(name, work, scratch, env):
    for contract in EXERCISES[name].get("contracts", []):
        output = scratch / f"emitted-{contract}"
        source = work / f"{contract}.lean"
        run(
            [
                str(NOCTIUM),
                "compile",
                str(source),
                "--target",
                str(PROFILE),
                "--output",
                str(output),
            ],
            env,
        )
        for path in sorted(output.glob(f"{contract}.*")):
            print(f"{path.name} sha256 {hashlib.sha256(path.read_bytes()).hexdigest()}")


def check(name, work):
    began = time.monotonic()
    env, unfinished = compile_files(name, work)
    require(not unfinished, f"{len(unfinished)} declarations still use sorry")
    with tempfile.TemporaryDirectory(prefix="judge-", dir=work) as directory:
        scratch = Path(directory)
        check_statements(name, work, scratch, env)
        for arguments in EXERCISES[name].get("operations", []):
            theorem = f"{arguments[0]}.functional"
            print(run([str(NOCTIUM), "proof", "check", *arguments, "functional", theorem], env))
        check_contracts(name, work, scratch, env)
    print(f"{name}: PASS in {time.monotonic() - began:.1f} s")


COMMANDS = {
    "start": (start, "copy the starting files into a new directory"),
    "compile": (compile_files, "compile your files, or one file against its compiled imports"),
    "env": (print_environment, "print the search path for your shell"),
    "check": (check, "compile and judge the finished files"),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for command, (_, text) in COMMANDS.items():
        sub = commands.add_parser(command, help=text)
        sub.add_argument("exercise", choices=EXERCISES)
        sub.add_argument("directory", type=Path)
        if command == "compile":
            sub.add_argument("module", nargs="?", metavar="file")
    args = parser.parse_args()
    sys.stdout.reconfigure(line_buffering=True)
    module = [args.module] if getattr(args, "module", None) else []
    try:
        COMMANDS[args.command][0](args.exercise, args.directory.resolve(), *module)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print(f"{args.exercise}: FAIL. {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
