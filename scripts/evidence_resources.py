import ast
import json
from functools import cache
from pathlib import Path
import re
import subprocess

from evidence_overlap import SCHEDULER, TOOL, commands


PROGRAM = re.compile(r"[\w.-]+\.(?:py|sh|mjs|js|mts|ts)\b")
TOOLS = {
    "cargo": re.compile(r"\bcargo\b.{0,60}?\b(?:build|test|run|check|rustc|clippy|bench|doc|install)\b"),
    "lake": re.compile(r"\blake\b.{0,18}?\b(?:build|exe)\b|\blean\b.{0,120}?['\" ]-o\b"),
    "docker": re.compile(r"\bdocker\b.{0,48}?\b(?:run|compose|create|start|build)\b"),
}
TREE = re.compile(r"""\bcommitted_compiler(?:["']\])?\(|["']rev-parse["'],\s*["']HEAD|\brev-parse HEAD""")
IDENTITY = {"scripts/compiler_identity.py", "scripts/record_pins.py"}
LAUNCH = re.compile(r"(?:run|call|check_output|check_call|Popen|execute|spawn|command|invoke|run_path)$")


LIBRARY_READS = {
    ("scripts/proofs/record-bounded-scalars-audit.py", "replay-native-220.py"),
    ("scripts/proofs/review-private-claim-ledger.py", "check-private-claim-artifacts.py"),
    ("scripts/proofs/review-private-claim-ledger.py", "check-private-claim-deployment.py"),
}
OWN_CARGO_TARGET = {"R9a", "R9b"}
LEDGERS = {
    29944: {"R9c", "R9c-local", "R9d-Confidential", "R6-R6d-mint"},
    39944: {"R9d-" + name for name in ("Ticket-pair", "Bounded", "Outcomes", "Layout", "Initializer", "Pairs",
                                       "ScalarWitness", "Staged-upgrade", "Counters", "All", "deployment", "receipts")},
    41944: {"R9b", "R14"},
}


def executable(text, suffix):
    if suffix == ".py":
        tree = ast.parse(text)
        names = {item.id: node.value for node in ast.walk(tree) if isinstance(node, ast.Assign)
                 for item in node.targets if isinstance(item, ast.Name)}
        for node in ast.walk(tree):
            if isinstance(node, ast.Call) and LAUNCH.search(ast.unparse(node.func)):
                yield ast.unparse(node)
                for arg in ast.walk(node):
                    if isinstance(arg, ast.Name) and arg.id in names:
                        yield ast.unparse(names[arg.id])
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                modules = [node.module] if isinstance(node, ast.ImportFrom) else [a.name for a in node.names]
                for module in modules:
                    if module:
                        yield module.rsplit(".", 1)[-1] + ".py"
    else:
        for line in text.replace("\\\n", " ").splitlines():
            if not line.lstrip().startswith(("#", "//")):
                yield line


def inventory(root, driver, files):
    paths = {}
    for file in files:
        path = root / file
        if PROGRAM.fullmatch(path.name) and path.name not in SCHEDULER and path.is_file() and not path.is_symlink():
            paths.setdefault(path.name, []).append(path)

    @cache
    def scan(path):
        return tuple(executable(path.read_text(), path.suffix))

    @cache
    def reads_head(path):
        return path.relative_to(root).as_posix() not in IDENTITY and bool(TREE.search(path.read_text()))

    result = {}
    for name, body in commands(driver).items():
        if "proof check-export-pins" in body and "--rebuild" in body:
            pins = json.loads((root / "docs/compatibility/proof-export-pins.json").read_bytes())
            body += "\n" + "\n".join(row["command"] for row in pins["replays"].values())
        found = result[name] = {}
        seen = set()
        todo = [("driver", executable(body, ".sh"))]
        while todo:
            source, lines = todo.pop()
            for line in lines:
                for tool, pattern in TOOLS.items():
                    if pattern.search(line):
                        found.setdefault(tool, set()).add(source)
                called = set(PROGRAM.findall(line))
                called.update("replay-native-220.py" if kind == "replay" else program + ".py"
                              for kind, program in TOOL.findall(line) if source == "driver")
                for file in called:
                    if (source, file) in LIBRARY_READS and line.startswith("runpy.run_path("):
                        continue
                    for path in paths.get(file, []):
                        if path not in seen:
                            seen.add(path)
                            todo.append((str(path.relative_to(root)), scan(path)))
        found.update({"tree": trees} if (trees := {str(p.relative_to(root)) for p in seen if reads_head(p)}
                                         | ({"driver"} if TREE.search(body) else set())) else {})
    return result


def undeclared_records(root, graph, nearest):
    """Yield the step and the path of each kept record and each file of record digests that no step declares."""
    owned = {path for node in graph.values() for path in node["outputs"] + node.get("prepare", [])}
    kept = json.loads((root / "scripts/evidence-keep.json").read_bytes())["port"]
    digests = [path.relative_to(root).as_posix() for path in (root / "scripts/record-pins").glob("*")]
    for path in sorted({*kept, *digests}):
        if path not in owned:
            yield nearest(path), path


def check(graph, found):
    if graph.keys() != found.keys():
        raise ValueError("resource inventory differs from the step list")
    for port, steps in LEDGERS.items():
        for name in steps & graph.keys():
            if graph[name].get("port") != port:
                raise ValueError(f"{name}: expected disposable ledger port {port}")
    for name, tools in found.items():
        node = graph[name]
        docker = tools.get("docker", set()) - {
            "R4": {"scripts/project-node.mjs"}, "R16-quick": {"scripts/rehearse-quick-linux.sh"}
        }.get(name, set())
        if docker and not node.get("port"):
            raise ValueError(f"{name}: missing Docker port for {sorted(docker)}")
        if "overlap" not in node:
            continue
        overlap = node["overlap"]
        if "lake" in tools and "lake" not in overlap:
            raise ValueError(f"{name}: declare the shared Lake build lock for {sorted(tools['lake'])}")
        if "tree" in tools and "tree" not in overlap:
            raise ValueError(f"{name}: declare tree, HEAD is read in {sorted(tools['tree'])}")
        if name in OWN_CARGO_TARGET:
            if "native-220" not in overlap:
                raise ValueError(f"{name}: missing native-220 Cargo target")
        if "cargo" in tools and "cargo" not in overlap:
            if name not in OWN_CARGO_TARGET or "driver" in tools["cargo"]:
                raise ValueError(f"{name}: missing cargo overlap for {sorted(tools['cargo'])}")


def inspect_graph(root, graph, driver):
    files = subprocess.check_output(["git", "ls-files", "-z"], cwd=root, text=True).split("\0")
    found = inventory(root, driver, files)
    check(graph, found)
    return found
