"""Measure the registration reading budget. Run at the repository root with ast-grep."""

from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import subprocess
import sys

from code_rules.lean import blanked, spans
from rust_test_inventory import blank_literals

LEAN = re.compile(
    r"^(?:@\[[^\n]*?\]\s*)?(?:(?:private|protected|partial|unsafe|noncomputable|public|local) )*"
    r"(def|abbrev|theorem|lemma|structure|inductive|class|instance|syntax|elab|macro|macro_rules|"
    r"initialize|builtin_initialize|elab_rules|example|end|namespace|section|variable|mutual|open|set_option)\b[ \t]*([\w.'!?]*)",
    re.M,
)


def closure(*modules):
    seen = set()
    todo = list(modules)
    while todo:
        path = Path(todo.pop().replace(".", "/") + ".lean")
        if path in seen or not path.is_file():
            continue
        seen.add(path)
        todo.extend(re.findall(r"^(?:public )?import ([\w.]+)", path.read_text(), re.M))
    return seen


def declarations(path):
    source = path.read_text()
    code = blanked(source, list(spans(source)))
    markers = list(LEAN.finditer(code))
    for i, match in enumerate(markers):
        kind, name = match.groups()
        if kind in {
            "namespace",
            "section",
            "end",
            "variable",
            "mutual",
            "open",
            "set_option",
        }:
            continue
        end = markers[i + 1].start() if i + 1 < len(markers) else len(code)
        body = code[match.start() : end].rstrip()
        line = code.count("\n", 0, match.start()) + 1
        doc = source[: match.start()].rstrip()
        yield (
            kind,
            name,
            line,
            body,
            doc.endswith("-/") and doc.rfind("/--") == doc.rfind("/-"),
        )


def rust_items(kind):
    result = subprocess.check_output(
        [
            "ast-grep",
            "run",
            "--lang",
            "rust",
            "--kind",
            kind,
            "--json=stream",
            "runtime/src",
        ]
    )
    for item in map(json.loads, result.splitlines()):
        bounds = item["range"]
        yield (
            Path(item["file"]),
            bounds["start"]["line"] + 1,
            bounds["end"]["line"] + 1,
            item["text"],
        )


def production_modules():
    todo = [Path("runtime/src/lib.rs")]
    seen = set()
    while todo:
        path = todo.pop()
        if path in seen or path not in lines:
            continue
        seen.add(path)
        base = path.parent if path.stem in {"lib", "mod"} else path.with_suffix("")
        for index, row in enumerate(lines[path]):
            child = re.fullmatch(r"(?:pub(?:\(crate\))? )?mod (\w+);", row)
            if not child:
                continue
            prior = lines[path][index - 1]
            if prior == "#[cfg(test)]":
                continue
            override = re.fullmatch(r'#\[path = "([^"]+)"\]', prior)
            target = (
                path.parent / override[1] if override else base / (child[1] + ".rs")
            )
            todo.append(target if target.is_file() else base / child[1] / "mod.rs")
    return seen


def rust_functions():
    excluded = defaultdict(set)
    for path, start, end, body in rust_items("mod_item"):
        if re.search(
            r"#\[cfg\(test\)\]\s*$",
            "\n".join(lines[path][max(0, start - 4) : start - 1]),
        ):
            excluded[path].update(range(start, end + 1))
    for path, start, end, body in rust_items("function_item"):
        name = re.search(r"\bfn\s+(\w+)", body)[1]
        yield path, start, end, name, body, start in excluded[path]


def reached(functions, roots):
    names = defaultdict(list)
    for key in functions:
        names[key[2]].append(key)
    pending = [key for key in functions if key[2] in roots.get(key[0].name, ())]
    requested = {(file, name) for file, group in roots.items() for name in group}
    missing = requested - {(path.name, name) for path, _, name in pending}
    if missing:
        raise ValueError(f"unresolved runtime review roots: {sorted(missing)}")
    seen = set()
    while pending:
        key = pending.pop()
        if key in seen:
            continue
        seen.add(key)
        for call in re.findall(r"\b(\w+)\s*(?:::\s*<[^;{}]*?>)?\s*\(", functions[key]):
            pending.extend(names.get(call, ()))
    return seen


compiler = closure("Noctium.Compiler", "examples.openzeppelin.ConfidentialToken")
proof = closure("proofs.ConfidentialTokenRegisterNative")
files = sorted(
    p
    for root, ext in (("Noctium", "lean"), ("proofs", "lean"), ("runtime/src", "rs"))
    for p in Path(root).rglob("*." + ext)
)
lines = {p: p.read_text().splitlines() for p in files}
counts = Counter()
large = []
claims = Counter()
inventory = []
functions = {}
used = defaultdict(set)
for path in files:
    if path.suffix != ".lean":
        continue
    for kind, name, line, body, doc in declarations(path):
        size = body.count("\n") + 1
        theorem = kind in {"theorem", "lemma", "example"}
        if kind in {"theorem", "lemma"}:
            claims["doc" if doc else "missing"] += 1
        if kind == "def" and size > 100:
            large.append((size, str(path), line, name))
        if path not in compiler | proof:
            continue
        group = (
            "kernel" if theorem else "compiler" if path in compiler else "replay model"
        )
        counts[group] += size
        inventory.append((group, str(path), line, name, size))
modules = production_modules()
for path, start, end, name, body, test in rust_functions():
    if end - start >= 100:
        large.append((end - start + 1, str(path), start, name))
    if (
        path in modules
        and not test
        and "#[cfg(test)]" not in lines[path][max(0, start - 3) : start - 1]
    ):
        functions[path, start, name] = blank_literals(body)
roots = {
    "advance.rs": {"execute_next"},
    "finish.rs": {"finish"},
    "preparation.rs": {"check"},
    "create.rs": {"create_state"},
    "circuit.rs": {"load_circuit"},
    "prepared.rs": {"from_witness_inputs"},
    "proving.rs": {"prove_intent", "verify_service_response"},
    "service.rs": {"prove_locally"},
    "witness_execution.rs": {
        "begin_contract_operation",
        "advance",
        "prepare_proof",
        "resume_typed",
    },
    "replay.rs": {"replay_pair"},
    "assembly.rs": {"prepare_call_for_target"},
    "output.rs": {"assemble_verified"},
    "artifacts.rs": {"load_circuit"},
    "verification.rs": {"verify"},
}
for key in sorted(reached(functions, roots)):
    path, start, name = key
    size = functions[key].count("\n") + 1
    own = set(range(start, start + size)) - used[path]
    used[path].update(own)
    if own:
        counts["runtime"] += len(own)
        inventory.append(("runtime", str(path), start, name, len(own)))
promises = set(Path("docs/review/core-promises.txt").read_text().splitlines())
traced = [
    (group, path, line, name, size)
    for group, path, line, name, size in inventory
    if f"{path}#{name}" in promises
]
if len(traced) != len(promises):
    raise ValueError("registration promise missing from the measured surface")
if "--inventory" in sys.argv:
    for row in sorted(inventory):
        print(*row, sep="\t")
elif "--large" in sys.argv:
    for row in sorted(large, reverse=True):
        print(*row)
else:
    for root in ("Noctium", "runtime", "proofs"):
        selected = [len(lines[p]) for p in files if p.parts[0] == root]
        print(
            root,
            sum(selected),
            "lines,",
            sum(n > 2000 for n in selected),
            "files over 2000",
        )
    print("promised declarations", len(traced), "lines", sum(row[-1] for row in traced))
    print("runtime modules", len(modules))
    print(
        "imports including roots",
        len(compiler),
        len(proof),
        "overlap",
        len(compiler & proof),
    )
    print(
        "declaration lines",
        dict(counts),
        "core",
        counts["compiler"] + counts["runtime"],
    )
    print("functions over 100", len(large), "theorem headers", dict(claims))
    for row in sorted(large, reverse=True)[:16]:
        print(*row)
