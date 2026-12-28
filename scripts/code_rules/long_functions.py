from __future__ import annotations

import json
import re
import subprocess
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

from code_rules.hits import Hit
from code_rules.sources import ToolError

RULE = "long-function"
LIMIT = 100
LIST = "scripts/code_rules/long-functions.json"
FUNCTION_NAME = re.compile(r"\bfn\s+([A-Za-z_][A-Za-z_0-9]*)\b")
MODULE_NAME = re.compile(r"\bmod\s+([A-Za-z_][A-Za-z_0-9]*)\b")
PATH_ATTRIBUTE = re.compile(r'#\[\s*path\s*=\s*"([^\"]+)"\s*\]')
INCLUDE_PATH = re.compile(r'\binclude!\s*\(\s*("(?:\\.|[^"\\])*")')
IDENTIFIER = re.compile(r"runtime/src/[A-Za-z0-9_./-]+\.rs#[A-Za-z_][A-Za-z_0-9]*\Z")


@dataclass(frozen=True)
class Function:
    identifier: str
    path: str
    line: int
    lines: int


def rust_items(root: Path, kind: str, files: list[str]) -> list[dict]:
    if not files:
        return []
    done = subprocess.run(
        ["ast-grep", "run", "--lang", "rust", "--kind", kind, "--json=stream", *files],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    if done.returncode not in (0, 1) or done.stderr:
        raise ToolError(f"ast-grep could not read Rust {kind} items:\n{done.stderr or done.stdout}")
    try:
        return [json.loads(line) for line in done.stdout.splitlines()]
    except json.JSONDecodeError as error:
        raise ToolError(f"ast-grep returned invalid Rust {kind} data: {error}") from error


def attributes_before(lines: list[str], item: dict) -> str:
    start = item["range"]["start"]
    line = start["line"]
    prefix = lines[line][:start["column"]].strip()
    found = [prefix] if prefix.startswith("#[") else []
    for row in reversed(lines[:line]):
        stripped = row.strip()
        if not stripped:
            continue
        if stripped.startswith(("#[", "///", "//!")):
            found.append(stripped)
            continue
        break
    return "\n".join(reversed(found))


def test_only(attributes: str) -> bool:
    cfgs = re.findall(r"#\[\s*cfg\s*\(([^]]*?)\)\s*\]", attributes)
    for cfg in cfgs:
        expression = cfg.strip()
        if expression == "test":
            return True
        all_of = re.fullmatch(r"all\(([^()]*)\)", expression)
        if all_of and "test" in (part.strip() for part in all_of[1].split(",")):
            return True
    return bool(re.search(r"#\[(?:[A-Za-z_][A-Za-z_0-9]*::)*test(?:\s*\([^]]*\))?\]", attributes))


def item_lines(item: dict) -> tuple[int, int]:
    return item["range"]["start"]["line"], item["range"]["end"]["line"]


def module_target(root: Path, source: Path, item: dict, attributes: str) -> Path | None:
    text = item["text"]
    if not text.rstrip().endswith(";"):
        return None
    override = PATH_ATTRIBUTE.search(attributes)
    if override:
        return (root / source.parent / override[1]).resolve()
    found = MODULE_NAME.search(text)
    if not found:
        return None
    base = source.parent if source.stem in {"lib", "main", "mod"} else source.with_suffix("")
    first = root / base / f"{found[1]}.rs"
    second = root / base / found[1] / "mod.rs"
    return first if first.is_file() else second


def production_roots(root: Path) -> list[str]:
    candidates = [root / "runtime/src/lib.rs", root / "runtime/src/main.rs"]
    binary = root / "runtime/src/bin"
    if binary.is_dir():
        candidates.extend(binary.glob("*.rs"))
        candidates.extend(binary.glob("*/main.rs"))
    return sorted(str(path.relative_to(root)) for path in candidates if path.is_file())


def production_files(
    root: Path, files: list[str], modules: list[dict], includes: list[dict]
) -> set[str]:
    sources = {name: (root / name).read_text().splitlines() for name in files}
    by_file: dict[str, list[dict]] = defaultdict(list)
    include_by_file: dict[str, list[dict]] = defaultdict(list)
    for item in modules:
        by_file[item["file"]].append(item)
    for item in includes:
        include_by_file[item["file"]].append(item)
    pending = production_roots(root)
    reached = set()
    while pending:
        name = pending.pop()
        if name in reached or name not in sources:
            continue
        reached.add(name)
        source = Path(name)
        line_rows = sources[name]
        test_spans = []
        for item in by_file[name]:
            start, end = item_lines(item)
            attrs = attributes_before(line_rows, item)
            if test_only(attrs) and "{" in item["text"]:
                test_spans.append((start, end))
        for item in by_file[name]:
            start, _ = item_lines(item)
            if any(first <= start <= last for first, last in test_spans):
                continue
            attrs = attributes_before(line_rows, item)
            if test_only(attrs):
                continue
            target = module_target(root, source, item, attrs)
            if target and target.is_file() and target.is_relative_to(root):
                pending.append(str(target.relative_to(root)))
        for item in include_by_file[name]:
            start, _ = item_lines(item)
            if any(first <= start <= last for first, last in test_spans):
                continue
            found = INCLUDE_PATH.search(item["text"])
            if not found:
                continue
            target = (root / source.parent / json.loads(found[1])).resolve()
            if target.is_file() and target.is_relative_to(root):
                pending.append(str(target.relative_to(root)))
    return reached


def functions_over_limit(root: Path, files: list[str]) -> list[Function]:
    root = root.resolve()
    selected = sorted(
        name for name in files if name.startswith("runtime/src/") and name.endswith(".rs")
    )
    if not selected:
        return []
    modules = rust_items(root, "mod_item", selected)
    includes = rust_items(root, "macro_invocation", selected)
    production = production_files(root, selected, modules, includes)
    items = rust_items(root, "function_item", sorted(production))
    sources = {name: (root / name).read_text().splitlines() for name in production}
    test_spans: dict[str, list[tuple[int, int]]] = defaultdict(list)
    for item in modules:
        name = item["file"]
        if name not in production:
            continue
        start, end = item_lines(item)
        if test_only(attributes_before(sources[name], item)) and "{" in item["text"]:
            test_spans[name].append((start, end))
    found = []
    identities = set()
    for item in items:
        name = item["file"]
        if test_only(attributes_before(sources[name], item)):
            test_spans[name].append(item_lines(item))
    for item in items:
        name = item["file"]
        if name not in production:
            continue
        start, end = item_lines(item)
        if any(first <= start <= last for first, last in test_spans[name]):
            continue
        function_name = FUNCTION_NAME.search(item["text"])
        if not function_name:
            raise ToolError(f"{name}:{start + 1}: ast-grep found a Rust function without a name")
        count = end - start + 1
        if count <= LIMIT:
            continue
        identifier = f"{name}#{function_name[1]}"
        if identifier in identities:
            raise ToolError(f"{LIST}: {identifier} identifies multiple over-limit functions")
        identities.add(identifier)
        found.append(Function(identifier, name, start + 1, count))
    return sorted(found, key=lambda function: function.identifier)


def parse_list(text: str) -> list[str]:
    try:
        rows = json.loads(text)
    except json.JSONDecodeError as error:
        raise ToolError(f"{LIST}: invalid JSON: {error}") from error
    if not isinstance(rows, list) or any(not isinstance(row, str) for row in rows):
        raise ToolError(f"{LIST}: expected a list of Rust function identifiers")
    if rows != sorted(set(rows)):
        raise ToolError(f"{LIST}: identifiers must be unique and sorted")
    for row in rows:
        if not IDENTIFIER.fullmatch(row) or ".." in Path(row.partition("#")[0]).parts:
            raise ToolError(f"{LIST}: invalid Rust function identifier {row!r}")
    return rows


def read_list(root: Path) -> list[str]:
    path = root / LIST
    if not path.is_file():
        raise ToolError(f"{LIST} is missing")
    return parse_list(path.read_text())


def function_hits(root: Path, functions: list[Function]) -> list[Hit]:
    listed = set(read_list(root))
    current = {function.identifier: function for function in functions}
    found = []
    for identifier in sorted(current.keys() - listed):
        function = current[identifier]
        found.append(
            Hit(RULE, function.path, function.line,
                f"{identifier} has {function.lines} lines, the limit is {LIMIT}")
        )
    for identifier in sorted(listed - current.keys()):
        path = identifier.partition("#")[0]
        found.append(
            Hit(
                RULE,
                path,
                1,
                f"{identifier} is listed but has no production body over {LIMIT} lines",
            )
        )
    return found


def long_function_hits(root: Path, files: list[str]) -> list[Hit]:
    if not production_roots(root):
        return []
    return function_hits(root, functions_over_limit(root, files))


def raised_functions(before_text: str, now_text: str) -> list[str]:
    before = set(parse_list(before_text))
    now = set(parse_list(now_text))
    return [f"{identifier}: {LIST} adds a function over {LIMIT} lines. The list may only shrink."
            for identifier in sorted(now - before)]
