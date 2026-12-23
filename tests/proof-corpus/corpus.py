#!/usr/bin/env python3
"""Replay frozen theorem statements and require each negative case to fail."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CORPUS = HERE / "corpus.json"
# Changing a statement, a pin or a negative case means reviewing and updating this digest.
CORPUS_SHA256 = "291dd55bc5c84cbbe89f940552426ca1e1231b09037803bbf6a5bebdf94c6b0e"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
NEGATIVE_KINDS = {
    "weakened-conclusion",
    "impossible-premise",
    "swapped-theorem",
    "extra-axiom",
    "sorry",
    "redefined-statement",
}
strict_json = runpy.run_path(str(ROOT / "scripts/proofs/check-source-operation-artifacts.py"))[
    "strict_json"
]


# The shared closure script compiles the reviewed sources into $scratch/oleans.
PREPARE = """set -euo pipefail
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
source scripts/proofs/mint-source-closure.sh "$@"
lake build Noctium.Verification.GenericStateExportAudit \\
  Noctium.Cli Noctium.Compiler Noctium.Frontend
printf '%s' "$base_lean_path" > "$scratch/lean-path"
lake env printenv PATH > "$scratch/path"
"""


def require(valid, message):
    if not valid:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load(raw, pin):
    require(sha(raw) == pin, f"corpus_changed: {sha(raw)}")
    corpus = strict_json(raw, "corpus")
    for name, suite in corpus["suites"].items():
        statements = {row["id"]: row for row in suite["statements"]}
        require(len(statements) == len(suite["statements"]), f"duplicate_statement: {name}")
        for row in suite["statements"]:
            require(set(row["axioms"]) <= set(AXIOMS), f"unapproved_axiom: {row['id']}")
        for row in suite["negatives"]:
            require(row["statement"] in statements, f"unknown_statement: {row['id']}")
            require(row["kind"] in NEGATIVE_KINDS, f"unknown_negative_kind: {row['id']}")
    return corpus


def prepare(scratch, modules):
    """Compile the local proof closure and return an environment which imports it."""
    result = subprocess.run(
        ["bash", "-c", PREPARE, "prepare", "--proof-only", *modules],
        cwd=ROOT,
        env=dict(os.environ, scratch=str(scratch)),
        capture_output=True,
        text=True,
        timeout=1800,
    )
    require(
        result.returncode == 0, f"source closure failed: {(result.stdout + result.stderr)[-3000:]}"
    )
    return dict(
        os.environ,
        PATH=(scratch / "path").read_text().strip(),
        LEAN_PATH=f"{scratch / 'oleans'}{os.pathsep}{(scratch / 'lean-path').read_text()}",
    )


def lean(args, env):
    result = subprocess.run(args, cwd=ROOT, env=env, capture_output=True, text=True, timeout=600)
    require(
        result.returncode == 0,
        f"{Path(args[0]).name} failed: {(result.stdout + result.stderr)[-3000:]}",
    )
    return result.stdout


def compile_module(work, name, source, env):
    path = work / f"{name}.lean"
    path.write_text(source)
    return lean(["lean", "--root", str(work), "-o", str(work / f"{name}.olean"), str(path)], env)


def export(module, roots, path, env):
    with path.open("xb") as stream:
        subprocess.run(
            ["leanexport", module, "--", *roots, *AXIOMS],
            cwd=ROOT,
            env=env,
            stdout=stream,
            check=True,
            timeout=600,
        )
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def anchor(declaration):
    return "ProofCorpus." + declaration


def with_path(work, env):
    return dict(env, LEAN_PATH=f"{work}{os.pathsep}{env['LEAN_PATH']}")


def compile_edited(oleans, file, source, env):
    """Compile replacement source text under the original module name."""
    target = (oleans / file).with_suffix(".olean")
    target.unlink(missing_ok=True)
    return subprocess.run(
        ["lean", "--stdin", file, "-o", str(target)],
        cwd=ROOT,
        env=env,
        input=source,
        capture_output=True,
        text=True,
        timeout=900,
    )


def overlay(oleans, target, env):
    """Link every compiled module. Lean searches one directory per package root."""
    for path in oleans.rglob("*.olean"):
        link = target / path.relative_to(oleans)
        link.parent.mkdir(parents=True, exist_ok=True)
        link.symlink_to(path)
    return with_path(target, env)


def freeze(work, modules, declarations, env):
    """Read each statement's identity in Lean and export it without its proof."""
    env = with_path(work, env)
    compile_module(work, "CorpusModel", (HERE / "CorpusModel.lean").read_text(), env)
    imports = "".join(f"import {name}\n" for name in [*modules, "CorpusModel"])
    names = ", ".join("``" + name for name in declarations)
    rows = json.loads(
        compile_module(
            work, "FrozenStatements", f"{imports}run_cmd ProofCorpus.freeze [{names}]\n", env
        )
    )
    require([row["declaration"] for row in rows] == declarations, "frozen_statement_rows")

    def digest(item):
        path = work / f"statement-{item[0]}.ndjson"
        value = export("FrozenStatements", [anchor(item[1])], path, env)
        path.unlink()
        return value

    with ThreadPoolExecutor(2) as pool:
        digests = list(pool.map(digest, enumerate(declarations)))
    return {
        row["declaration"]: {
            "propositionSha256": sha(row["proposition"].encode()),
            "modelSha256": digest,
            "axioms": row["axioms"],
        }
        for row, digest in zip(rows, digests, strict=True)
    }


def replay(work, model, modules, pairs, env):
    """Check submitted proofs against the exported statements in an empty kernel."""
    env = with_path(work, env)
    compile_module(work, "Submissions", "".join(f"import {name}\n" for name in modules), env)
    export(
        "Submissions", list(dict.fromkeys(proof for _, proof in pairs)), work / "proofs.ndjson", env
    )
    (work / "pairs.json").write_text(json.dumps([[anchor(name), proof] for name, proof in pairs]))
    rows = json.loads(
        lean(
            [
                "lean",
                "--run",
                str(HERE / "CheckCorpus.lean"),
                str(model),
                str(work / "proofs.ndjson"),
                str(work / "pairs.json"),
            ],
            env,
        )
    )
    require(len(rows) == len(pairs), "replay_row_count")
    for row in rows:
        if "proposition" in row:
            row["propositionSha256"] = sha(row.pop("proposition").encode())
    return rows


def compare(row, observed):
    for key in ("propositionSha256", "modelSha256", "axioms"):
        require(
            row[key] == observed[key],
            f"{key}_changed: {row['id']}: expected {row[key]}, observed {observed[key]}",
        )


def redefined(work, oleans, model, row, statement, env):
    """Keep the theorem's text and change a definition it uses."""
    edit = row["edit"]
    source = (ROOT / edit["file"]).read_text()
    head, found, _ = source.partition(edit["cutBefore"])
    require(found and head.count(edit["replace"]) == 1, f"edit_site_changed: {row['id']}")
    changed_env = overlay(oleans, work / "oleans", env)
    result = compile_edited(
        work / "oleans",
        edit["file"],
        head.replace(edit["replace"], edit["with"]) + edit["append"],
        changed_env,
    )
    require(
        result.returncode == 0, f"negative_does_not_compile: {row['id']}: {result.stdout[-2000:]}"
    )
    module = edit["file"].removesuffix(".lean").replace("/", ".")
    name = statement["declaration"]
    changed = freeze(work, [module], [name], changed_env)[name]
    require(
        changed["propositionSha256"] == statement["propositionSha256"],
        f"negative_changed_statement_text: {row['id']}",
    )
    require(changed["modelSha256"] != statement["modelSha256"], f"negative_accepted: {row['id']}")
    submitted = work / "submitted"
    submitted.mkdir()
    try:
        replay(submitted, model, [module], [(name, name)], changed_env)
    except ValueError as error:
        reason = re.search(r"model_declaration_mismatch: \S+", str(error))
        require(reason is not None, f"unexpected_rejection: {row['id']}: {error}")
        return reason[0]
    raise ValueError(f"negative_accepted: {row['id']}")


def check_suite(name, suite, work, oleans, env):
    statements = {row["id"]: row for row in suite["statements"]}
    declarations = [row["declaration"] for row in suite["statements"]]
    frozen = freeze(work, suite["modules"], declarations, env)
    export(
        "FrozenStatements",
        [anchor(name) for name in declarations],
        work / "model.ndjson",
        with_path(work, env),
    )
    direct = [row for row in suite["negatives"] if row["kind"] != "redefined-statement"]
    pairs = [(row["declaration"], row["declaration"]) for row in suite["statements"]]
    pairs += [(statements[row["statement"]]["declaration"], row["proof"]) for row in direct]
    negative = f"{name.capitalize()}Negatives"
    compile_module(
        work,
        negative,
        (HERE / "negatives" / f"{name.capitalize()}.lean").read_text(),
        with_path(work, env),
    )
    rows = replay(work, work / "model.ndjson", [*suite["modules"], negative], pairs, env)
    for row, observed in zip(suite["statements"], rows[: len(declarations)], strict=True):
        require("error" not in observed, f"{observed.get('error')}: {row['id']}")
        compare(row, frozen[row["declaration"]])
        compare(row, observed | {"modelSha256": row["modelSha256"]})
        print(f"accepted {row['id']}")
    for row, observed in zip(direct, rows[len(declarations) :], strict=True):
        require("error" in observed, f"negative_accepted: {row['id']}")
        require(
            observed["error"] == row["expected"],
            f"unexpected_rejection: {row['id']}: {observed['error']}",
        )
        print(f"rejected {row['id']} ({row['kind']}): {observed['error']}")
    for row in suite["negatives"]:
        if row["kind"] == "redefined-statement":
            scratch = work / row["id"]
            scratch.mkdir()
            reason = redefined(
                scratch, oleans, work / "model.ndjson", row, statements[row["statement"]], env
            )
            require(reason == row["expected"], f"unexpected_rejection: {row['id']}: {reason}")
            print(f"rejected {row['id']} ({row['kind']}): {reason}")


def main():
    suites = load(CORPUS.read_bytes(), CORPUS_SHA256)["suites"]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", nargs="*", choices=[[], *suites], help="default: every suite")
    names = parser.parse_args().suite or list(suites)
    base = ROOT / "build/experiments"
    base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="proof-corpus.", dir=base) as directory:
        scratch = Path(directory)
        env = prepare(scratch, dict.fromkeys(m for name in names for m in suites[name]["modules"]))
        for name in names:
            work = scratch / f"corpus-{name}"
            work.mkdir()
            check_suite(name, suites[name], work, scratch / "oleans", env)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        sys.exit(f"proof corpus: {error}")
