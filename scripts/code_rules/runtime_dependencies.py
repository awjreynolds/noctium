import re

from rust_test_inventory import blank_literals, closing


def production(root):
    pending = {"lib": root / "lib.rs"}
    result = {}
    while pending:
        name, path = pending.popitem()
        source = path.read_text()
        code = blank_literals(source)
        for match in reversed(list(re.finditer(r"#\[cfg\((?:all\()?test\b[^\]]*\)\]", code))):
            start = match.end()
            end = re.search(r"[;{]", code[start:])
            if end:
                pos = start + end.start()
                stop = closing(code, pos) if code[pos] == "{" else pos + 1
                code = code[: match.start()] + code[stop:]
        result[name] = code
        for child in re.findall(r"^(?:pub(?:\(\w+\))? )?mod (\w+);", code, re.M):
            key = child if name == "lib" else name + "::" + child
            file = root.joinpath(*key.split("::"))
            override = re.search(rf'#\[path = "([^"]+)"\]\s*(?:pub )?mod {child};', source)
            if override:
                pending[key] = path.parent / override[1]
                continue
            pending[key] = (
                file.with_suffix(".rs") if file.with_suffix(".rs").exists() else file / "mod.rs"
            )
    return result


def paths(text):
    prefix = []
    part = ""
    for token in re.findall(r"[\w:]+|[{},]", text):
        if token == "{":
            prefix.append(part)
        elif token == "}":
            prefix.pop()
        elif token != ",":
            part = token
            if not part.endswith("::"):
                yield "".join(prefix) + part


def dependencies(sources):
    graph = {key: set() for key in sources}
    exports = {}
    for group in re.findall(r"^pub use ([^;]+);", sources["lib"], re.M):
        for path in paths(group):
            exports[path.split("::")[-1]] = path
    for name, code in sources.items():
        parents = name.split("::")[:-1]
        body = re.sub(r"\buse [^;]+;", "", code)
        refs = re.findall(r"\b(?:crate|super|self)::\w+(?:::\w+)*", body)
        for child in re.findall(r"(?<!:)\b(\w+)::", body):
            if name + "::" + child in graph:
                graph[name].add(name + "::" + child)
        for group in re.findall(r"\buse ((?:crate|super|self)::[^;]+);", code):
            refs.extend(paths(group))
        for ref in refs:
            first, *parts = ref.split("::")
            if first == "crate":
                if parts[0] in exports:
                    parts[:1] = exports[parts[0]].split("::")
            elif first == "super":
                parts = parents + parts
            else:
                parts = [name] + parts
            if name in {"preparation::advance", "preparation::finish"} and parts in (
                ["preparation", "Execution"],
                ["preparation", "PreparationCursor"],
                ["preparation", "PreparationStep"],
            ):
                continue
            while parts and "::".join(parts) not in graph:
                parts.pop()
            if parts:
                graph[name].add("::".join(parts))
        graph[name].discard(name)
    for owner, method, receiver in [
        ("AssertionDiagnostic", "describe", r"\w+"),
        ("PreparationCursor", "finish", "cursor"),
        ("PreparationCursor", "execute_next", "self"),
    ]:
        files = []
        for key, code in sources.items():
            for block in re.finditer(rf"\bimpl\s+{owner}\s*\{{", code):
                body = code[block.end() : closing(code, block.end() - 1)]
                if re.search(rf"\bfn\s+{method}\s*\(", body):
                    files.append(key)
        (target,) = files
        for key, code in sources.items():
            call = rf"\b(?:{receiver}\s*\.|{owner}::)\s*{method}\s*\("
            if key != target and re.search(call, code):
                graph[key].add(target)
    for key, code in sources.items():
        for block in re.finditer(r"\bimpl Schema\s*\{", code):
            body = code[block.end() : closing(code, block.end() - 1)]
            for method in re.findall(r"\bfn (\w+)\b", body):
                for caller, text in sources.items():
                    if (
                        caller != key
                        and caller.startswith("aggregates::")
                        and re.search(rf"(?:\.|\b(?:Schema|Self)::){method}\s*\(", text)
                    ):
                        graph[caller].add(key)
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
