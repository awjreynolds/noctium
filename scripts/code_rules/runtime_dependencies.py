"""Find which runtime module uses an item of which other module, from the Rust sources."""

import re

from code_rules.sources import ToolError
from rust_test_inventory import blank_literals, closing

USE = re.compile(r"\b(pub(?:\([^)]*\))?\s+)?use\s+([^;]+);")
ITEM = re.compile(
    r"(?<!')\b(?:struct|enum|union|trait|fn|type|const|static(?:\s+mut)?|macro_rules!)"
    r"\s+(?!fn\b)(\w+)"
)
INHERENT = re.compile(r"\bimpl(?:<[^{;]*?>)?\s+(?:\w+::)*(\w+)(?:<[^{;]*>)?\s*(?:where[^{;]*)?\{")
PATH = re.compile(r"(?<![\w:])(\w+(?:::\w+)+)")

TEST_ONLY = re.compile(r"#\[(?:cfg\((?:all\()?test\b[^\]]*\)|test)\]")
ITEM_START = re.compile(
    r"\s*(?:#\[[^\]]*\]\s*)*(?:pub(?:\([^)]*\))?\s+)?"
    r"(?:(?:async|const|enum|extern|fn|impl|macro_rules!|mod|static|struct"
    r"|trait|type|union|unsafe|use)\b|\w+!)"
)


def test_only_end(code, start):
    """Return the end of the item, field, variant, match arm or statement after an attribute."""
    ends = "{;" if ITEM_START.match(code, start) else "{;,}"
    at = start
    while at < len(code):
        if code[at] in ends:
            if code[at] == "{":
                return closing(code, at)
            return at + (code[at] != "}")
        at = closing(code, at) if code[at] in "([" else at + 1
    raise ToolError("a test-only part has no end")


def production(root):
    pending = {"lib": root / "lib.rs"}
    result = {}
    while pending:
        name, path = pending.popitem()
        source = path.read_text()
        code = blank_literals(source)
        while match := TEST_ONLY.search(code):
            code = code[: match.start()] + code[test_only_end(code, match.end()) :]
        if code.count("{") != code.count("}"):
            raise ToolError(f"{path}: unbalanced braces without the test-only parts")
        result[name] = code
        for child in re.findall(r"^(?:pub(?:\([^)]*\))? )?mod (\w+);", code, re.M):
            key = inside(name, child)
            file = root.joinpath(*key.split("::"))
            override = re.search(
                rf'#\[path = "([^"]+)"\]\s*(?:pub(?:\([^)]*\))? )?mod {child};', source
            )
            if override:
                pending[key] = path.parent / override[1]
                continue
            pending[key] = (
                file.with_suffix(".rs") if file.with_suffix(".rs").exists() else file / "mod.rs"
            )
    return result


def inside(module, child):
    return child if module == "lib" else f"{module}::{child}"


def outside(module):
    return module.rpartition("::")[0] or "lib"


def imports(text):
    """Yield the full path and the local name of each import in one use tree."""
    head, open_group, rest = text.partition("{")
    if not open_group:
        path, *alias = re.split(r"\s+as\s+", text.strip())
        path = path.removesuffix("::self")
        yield path, alias[0] if alias else path.rpartition("::")[2]
        return
    depth, part = 0, ""
    for character in rest.rpartition("}")[0] + ",":
        depth += (character == "{") - (character == "}")
        if character != "," or depth:
            part += character
            continue
        if part.strip():
            yield from imports(head.strip() + part.strip())
        part = ""


def top_level(code):
    """Keep only the code outside every pair of braces."""
    kept, depth = [], 0
    for character in code:
        depth -= character == "}"
        if not depth:
            kept.append(character)
        depth += character == "{"
    return "".join(kept)


class Names:
    """The names that each module defines, imports and passes on."""

    def __init__(self, sources):
        self.sources = sources
        self.bodies = {name: USE.sub("", code) for name, code in sources.items()}
        self.items = {
            name: set(ITEM.findall(top_level(body))) for name, body in self.bodies.items()
        }
        self.imported = {name: {} for name in sources}
        self.globs = {name: [] for name in sources}
        self.passed_on = {name: set() for name in sources}
        for name, code in sources.items():
            for public, tree in USE.findall(code):
                for path, local in imports(tree):
                    if local == "*":
                        self.globs[name].append(path.removesuffix("::*"))
                        continue
                    self.imported[name][local] = path
                    if public:
                        self.passed_on[name].add(local)

    def owner(self, name, path):
        """Return the module and the item that a path names, or None for another crate."""
        found, known = self.follow(name, path.split("::"), ())
        if not known and path.split("::")[0] in ("crate", "self", "super"):
            raise ToolError(f"{name}: cannot find {path}")
        return found

    def follow(self, name, parts, seen):
        """Return the owner of a path, and whether every step to it was understood."""
        first, *rest = parts
        if first == "crate":
            at = "lib"
        elif first == "self":
            at = name
        elif first == "super":
            at = outside(name)
            while rest[:1] == ["super"]:
                at, rest = outside(at), rest[1:]
        else:
            return self.member(name, parts, seen)
        return self.member(at, rest, seen)

    def member(self, at, rest, seen):
        while rest and inside(at, rest[0]) in self.sources:
            at, rest = inside(at, rest[0]), rest[1:]
        if not rest:
            return (at, "self"), True
        if rest[0] in self.items[at]:
            return (at, rest[0]), True
        if (at, rest[0]) in seen:
            return None, True
        seen = (*seen, (at, rest[0]))
        if rest[0] in self.imported[at]:
            path = self.imported[at][rest[0]].split("::")
            return self.follow(at, [*path, *rest[1:]], seen)[0], True
        for glob in self.globs[at]:
            module, _ = self.follow(at, glob.split("::"), seen)
            if module and module[1] == "self":
                found = self.member(module[0], rest, seen)
                if found[1]:
                    return found
        return None, False


def uses(sources):
    """Map each pair of modules to the names that the first uses from the second.

    A module that only passes on a name of its own child does not use that child.
    """
    names = Names(sources)
    found = {}

    def add(user, target):
        if target and target[0] != user:
            found.setdefault((user, target[0]), set()).add(target[1])

    for name in sources:
        body = names.bodies[name]
        words = set(re.findall(r"\w+", body))
        for local, path in names.imported[name].items():
            target = names.owner(name, path)
            child = target and (name == "lib" or target[0].startswith(name + "::"))
            if local in words or local not in names.passed_on[name] or not child:
                add(name, target)
        for path in PATH.findall(body):
            add(name, names.owner(name, path))
        for glob in names.globs[name]:
            target = names.owner(name, glob)
            if target and target[1] != "self":
                add(name, target)
        if names.globs[name]:
            for word in words - {"crate", "self", "super"}:
                add(name, names.owner(name, word))
    for pair, method in methods(names):
        found.setdefault(pair, set()).add(method)
    return found


def methods(names):
    """Yield the uses of methods that stand outside the module of their type.

    A call names no module, so a method counts only when no other type has one with its name.
    """
    sources = names.sources
    blocks = {}
    for key, code in sources.items():
        for block in INHERENT.finditer(code):
            body = top_level(code[block.end() : closing(code, block.end() - 1) - 1])
            for method in re.findall(r"\bfn\s+(\w+)", body):
                blocks.setdefault(method, set()).add((key, block[1]))
    for method, places in blocks.items():
        for place, owner in places:
            home = names.owner(place, owner)
            if owner == "Schema":
                callers = {key for key in sources if key.startswith("aggregates::")}
            elif (owner, method) == ("PreparationCursor", "finish"):
                callers = {"preparation"}
            elif len(places) > 1 or not home or home[0] == place:
                continue
            else:
                callers = set(sources)
            call = re.compile(rf"(?:\.\s*|\b(?:{owner}|Self)::){method}\s*\(")
            for key in callers - {place}:
                if call.search(sources[key]):
                    yield (key, place), f"{owner}.{method}"


def dependencies(sources):
    graph = {name: set() for name in sources}
    for user, target in uses(sources):
        graph[user].add(target)
    return graph


def cyclic_edges(graph):
    def reach(start):
        seen = set()
        todo = list(graph[start])
        while todo:
            node = todo.pop()
            if node not in seen:
                seen.add(node)
                todo.extend(graph[node] - seen)
        return seen

    reachable = {node: reach(node) for node in graph}
    return {
        (source, target)
        for source, targets in graph.items()
        for target in targets
        if source in reachable[target]
    }
