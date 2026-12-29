"""Find which runtime module uses an item of which other module, from the Rust sources."""

import re

from code_rules.sources import ToolError
from rust_test_inventory import blank_literals, closing

USE = re.compile(r"\b(pub(?:\([^)]*\))?\s+)?use\s+([^;]+);")
ITEM = re.compile(
    r"(?<!')\b(?:struct|enum|union|trait|fn|type|const|static(?:\s+mut)?|macro_rules!)"
    r"\s+(?!fn\b)(\w+)"
)
PATH = re.compile(r"(?<![\w:])(\w+(?:::\w+)+)")
TYPE = re.compile(r"\s*(?:&\s*(?:'\w+\s+)?(?:mut\s+)?)?((?:\w+::)*\w+)\s*(<)?")
METHOD = re.compile(
    r"(\bpub(?:\((?:in\s+)?([^)]*)\))?\s+)?(?:(?:async|const|unsafe)\s+)*\bfn\s+(\w+)"
)
CALL = re.compile(
    r"(?:(?P<path>\b\w+(?:::\w+)*)::|(?P<name>(?<![\w.)\]?])\w+)?\s*\.\s*)"
    r"(?P<method>\w+)\s*(?:::<[^()]*>\s*)?\("
)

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


def enclosing_block(code, position):
    """Return the innermost pair of braces around a position, or None."""
    depth = 0
    for at in range(position - 1, -1, -1):
        depth += (code[at] == "}") - (code[at] == "{")
        if depth < 0:
            return at, closing(code, at)
    return None


class Names:
    """The names that each module defines, imports and passes on."""

    def __init__(self, sources):
        self.sources = sources
        self.bodies = {
            name: USE.sub(lambda use: " " * len(use[0]), code) for name, code in sources.items()
        }
        self.items = {
            name: set(ITEM.findall(top_level(body))) for name, body in self.bodies.items()
        }
        self.imported = {name: {} for name in sources}
        self.globs = {name: [] for name in sources}
        self.passed_on = {name: set() for name in sources}
        self.local = {name: [] for name in sources}
        for name, code in sources.items():
            for match in USE.finditer(code):
                block = enclosing_block(code, match.start())
                for path, local in imports(match[2]):
                    if block:
                        self.local[name].append((block, path, local))
                    elif local == "*":
                        self.globs[name].append(path.removesuffix("::*"))
                    else:
                        self.add_import(name, local, path, match[1])

    def add_import(self, name, local, path, public):
        if local != "_" and self.imported[name].get(local, path) != path:
            raise ToolError(f"{name}: two imports outside a block are called {local}")
        self.imported[name][local] = path
        if public:
            self.passed_on[name].add(local)

    def at(self, name, position, path):
        """Return the full path that a path names inside the blocks around a position."""
        first, colons, rest = path.partition("::")
        inner = [
            (block[1] - block[0], full)
            for block, full, local in self.local[name]
            if local == first and block[0] <= position < block[1]
        ]
        return min(inner)[1] + colons + rest if inner else path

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
        for block, path, local in names.local[name]:
            target = names.owner(name, path.removesuffix("::*"))
            add(name, target)
            if local == "*" and target and target[1] == "self":
                for word in re.findall(r"\w+", body[slice(*block)]):
                    if inside(target[0], word) not in sources:
                        add(name, names.member(target[0], [word], ())[0])
        for path in PATH.finditer(body):
            add(name, names.owner(name, names.at(name, path.start(), path[1])))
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


def after_generics(code, at):
    """Return the offset after the angle brackets that may stand at a position."""
    at += len(code[at:]) - len(code[at:].lstrip())
    if code[at : at + 1] != "<":
        return at
    depth = 0
    for offset in range(at, len(code)):
        depth += (code[offset] == "<") - (code[offset] == ">" and code[offset - 1] != "-")
        if not depth:
            return offset + 1
    raise ToolError("unbalanced angle brackets")


def arguments(text):
    """Count the arguments of a call, or return None when commas can mean something else."""
    if "|" in text or "::<" in text:
        return None
    return len(split_top(text, "([{", ")]}"))


def split_top(text, opening, ending):
    parts, depth = [""], 0
    for at, character in enumerate(text):
        depth += character in opening
        depth -= character in ending and text[max(at - 1, 0) : at + 1] != "->"
        if character == "," and not depth:
            parts.append("")
        else:
            parts[-1] += character
    return [part for part in parts if part.strip()]


class Impl:
    """One impl block with the type that it is for."""

    def __init__(self, names, module, code, match):
        self.start = code.index("{", match.end() - 1)
        self.end = closing(code, self.start)
        header = code[after_generics(code, match.end()) : self.start]
        trait, _, subject = re.sub(r"\bfor\s*<", "for<", header).rpartition(" for ")
        self.inherent = not trait
        path = TYPE.match(subject)
        self.owner = path and names.owner(module, names.at(module, match.start(), path[1]))


class Function:
    """One function with its visibility and parameters."""

    def __init__(self, module, code, match):
        self.module, self.start, self.name = module, match.start(), match[3]
        opening = code.index("(", after_generics(code, match.end()))
        body = closing(code, opening)
        self.parameters = split_top(code[opening + 1 : body - 1], "([{<", ")]}>")
        while code[body] not in "{;":
            body = closing(code, body) if code[body] in "([" else body + 1
        self.end = closing(code, body) if code[body] == "{" else body
        self.body = code[body : self.end]
        self.scope = module
        if match[1]:
            self.scope = {None: "lib", "crate": "lib", "super": outside(module)}.get(match[2])
        if self.scope is None:
            self.scope = match[2].removeprefix("crate::")
        self.receiver = bool(self.parameters) and bool(
            re.fullmatch(r"\s*&?\s*(?:'\w+\s+)?(?:mut\s+)?self\b.*", self.parameters[0], re.S)
        )

    def visible(self, module):
        return self.scope == "lib" or f"{module}::".startswith(self.scope + "::")

    def type_of(self, name):
        """Return the type text of a parameter that nothing in the body can shadow."""
        binding = (
            rf"\blet\b[^=;]*\b{name}\b|\|[^|;]*\b{name}\b[^|;]*\||\b{name}\b[^;=]*=>"
            rf"|\bfor\b[^{{]*\b{name}\b[^{{]*\bin\b"
        )
        for parameter in self.parameters:
            pattern, _, kind = parameter.partition(":")
            if re.fullmatch(rf"\s*(?:mut\s+)?{name}\s*", pattern):
                return None if re.search(binding, self.body) else kind
        return None


def innermost(blocks, position):
    around = [block for block in blocks if block.start <= position < block.end]
    return max(around, key=lambda block: block.start, default=None)


def methods(names):
    """Yield the uses of methods that stand outside the module of their type.

    A receiver counts as decided when it is `self`, a path or a parameter with a type of this
    crate. Any other call is a possible use of each method that it can see and that takes as many
    arguments. Its name then ends with a question mark.
    """
    blocks, functions, defined = {}, {}, {}
    for module, code in names.bodies.items():
        blocks[module] = [
            Impl(names, module, code, match)
            for match in re.finditer(r"(?<![\w>(,&:=+] )(?<![(<&:])\bimpl\b", code)
        ]
        functions[module] = [Function(module, code, match) for match in METHOD.finditer(code)]
        for function in functions[module]:
            block = innermost(blocks[module], function.start)
            if block and block.inherent and block.owner:
                defined.setdefault(function.name, []).append((block.owner, function))
    distant = {
        method: places
        for method, places in defined.items()
        if any(owner[0] != function.module for owner, function in places)
    }
    for module, code in names.bodies.items():
        for call in CALL.finditer(code):
            for owner, function, sure in callees(
                names, module, call, distant, blocks[module], functions[module]
            ):
                if function.module not in (module, owner[0]):
                    yield (
                        (module, function.module),
                        f"{owner[1]}.{function.name}{'' if sure else '?'}",
                    )


def chain_root(code, at):
    """Return the name that starts a chain of calls and fields ending at a position, or None."""
    while True:
        text = code[:at].rstrip()
        while text.endswith((")", "]", "?")):
            if text[-1] == "?":
                text = text[:-1].rstrip()
                continue
            depth = 0
            for start in range(len(text) - 1, -1, -1):
                depth += (text[start] in ")]") - (text[start] in "([")
                if not depth:
                    break
            text = text[:start].rstrip()
        name = re.search(r"\w+$", text)
        if not name:
            return None
        before = text[: name.start()].rstrip()
        if not before.endswith("."):
            return None if before.endswith(("::", "!")) else name[0]
        at = len(before) - 1


def parameter_type(names, module, functions, name, position):
    """Return the owner of the type of a parameter, and whether another crate has that type."""
    function = innermost(functions, position)
    kind = TYPE.match(function.type_of(name) or "") if function and name else None
    if not kind or (kind[2] and not re.match(r"<\s*'\w+\s*>", kind.string[kind.start(2) :])):
        return None, False
    path = names.at(module, position, kind[1]).split("::")
    owner, known = names.follow(module, path, ())
    return owner, owner is None and (known or path[0] in ("std", "core", "alloc"))


def callees(names, module, call, distant, blocks, functions):
    """Return the methods that a call names, or all that it can name."""
    places = [
        (owner, function)
        for owner, function in distant.get(call["method"], [])
        if function.visible(module)
    ]
    if not places:
        return []
    code = names.bodies[module]
    receiver = call["path"] or call["name"]
    if receiver in ("self", "Self"):
        block = innermost(blocks, call.start())
        kind = block and block.owner
    elif call["path"]:
        path = names.at(module, call.start(), receiver).split("::")
        kind = names.follow(module, path, ())[0]
        return [(owner, function, True) for owner, function in places if owner == kind]
    else:
        root = receiver or chain_root(code, call.start())
        kind, foreign = parameter_type(names, module, functions, root, call.start())
        if foreign:
            return []
        kind = kind if receiver else None
    if any(owner == kind for owner, _ in distant[call["method"]]):
        return [(owner, function, True) for owner, function in places if owner == kind]
    given = arguments(code[call.end() : closing(code, call.end() - 1) - 1])
    return [
        (owner, function, False)
        for owner, function in places
        if function.receiver and given in (None, len(function.parameters) - 1)
    ]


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
