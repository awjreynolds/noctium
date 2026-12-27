"""List the tests of each Cargo target from its Rust source, without compiling it."""
from dataclasses import dataclass, field
import json
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "runtime/Cargo.toml"
LITERAL = re.compile(
    r"//[^\n]*|/\*.*?\*/|b?r(#*)\".*?\"\1|b?\"(?:\\.|[^\"\\])*\"|b?'(?:\\[^\n]{1,10}?|[^\\'\n])'",
    re.S)
TOKEN = re.compile(
    r"(?P<attribute>#!?\[)|\bmacro_rules!\s*(?P<macro>\w+)|\bmod\s+(?P<module>\w+)\s*(?P<body>[{;])"
    r"|\bfn\s+(?P<function>\w+)|\b(?P<call>\w+)!\s*[{(\[]|(?P<open>\{)|(?P<close>\})|(?P<end>;)")
PAIRS = {"{": "}", "[": "]", "(": ")"}


class InventoryError(Exception):
    """A source form that this reader does not understand."""


@dataclass(frozen=True)
class Test:
    """One test function, with the conditions that compile it."""

    name: str
    ignored: bool
    conditions: tuple[str, ...]
    path: Path = field(compare=False)
    line: int = field(compare=False)

    def exists(self, features):
        return all(holds(condition, features) for condition in self.conditions)


def holds(condition, features):
    """Evaluate a cfg predicate for a test build on Unix."""
    condition = condition.strip()
    if feature := re.fullmatch(r'feature\s*=\s*"([\w-]+)"', condition):
        return feature[1] in features
    if condition in ("test", "unix"):
        return True
    group = re.fullmatch(r"(all|any|not)\((.*)\)", condition, re.S)
    if not group:
        raise InventoryError(f"unknown cfg predicate {condition!r}")
    parts = [holds(part, features) for part in split_arguments(group[2])]
    return {"all": all(parts), "any": any(parts), "not": not parts[0]}[group[1]]


def split_arguments(text):
    parts, depth = [""], 0
    for character in text:
        depth += (character == "(") - (character == ")")
        if character == "," and not depth:
            parts.append("")
        else:
            parts[-1] += character
    return [part for part in parts if part.strip()]


def blank_literals(text):
    """Replace comments and literals by spaces, so that every offset stays valid."""
    return LITERAL.sub(lambda found: re.sub(r"[^\n]", " ", found[0]), text)


def closing(code, start):
    """Return the offset after the bracket that closes the one at start."""
    first, last, depth = code[start], PAIRS[code[start]], 0
    for offset in range(start, len(code)):
        depth += (code[offset] == first) - (code[offset] == last)
        if not depth:
            return offset + 1
    raise InventoryError("unbalanced brackets")


class SourceReader:
    """Collects the tests of one file and of the module files below it."""

    def __init__(self, path, directory, modules=(), conditions=()):
        self.path, self.directory = path, directory
        self.text = path.read_text()
        self.code = blank_literals(self.text)
        self.scopes = [(0, modules, conditions, directory)]
        self.attributes, self.macros, self.depth, self.tests = [], {}, 0, []

    def read(self):
        offset = 0
        while found := TOKEN.search(self.code, offset):
            kind = "module" if found["module"] else found.lastgroup
            offset = getattr(self, f"on_{kind}")(found) or found.end()
        return self.tests

    @property
    def scope(self):
        return self.scopes[-1]

    def on_attribute(self, found):
        end = closing(self.code, found.end() - 1)
        text = self.text[found.end():end - 1].strip()
        if found[0] == "#![":
            depth, modules, conditions, directory = self.scopes.pop()
            self.scopes.append((depth, modules, conditions + cfg([text]), directory))
        else:
            self.attributes.append(text)
        return end

    def take_attributes(self):
        attributes, self.attributes = self.attributes, []
        return attributes

    def on_macro(self, found):
        start = re.compile(r"[{(\[]").search(self.code, found.end()).start()
        end = closing(self.code, start)
        body = self.text[start:end]
        if re.search(r"#\[(?:\w+::)?test\b", body):
            if not re.search(r"fn \$name\b", body) or body.count("$name:ident:") != 1:
                raise InventoryError(f"{self.path}: cannot read tests from {found['macro']}!")
            self.macros[found["macro"]] = "#[ignore" in body
        self.take_attributes()
        return end

    def on_call(self, found):
        end = closing(self.code, found.end() - 1)
        if found["call"] in self.macros:
            for name in re.findall(r"\b([a-z]\w*)\s*:", self.code[found.end():end]):
                self.add(name, self.macros[found["call"]], (), found.start())
            return end
        if found["call"] == "include":
            name = re.match(r'\s*"([^"]+\.rs)"', self.text[found.end():end])
            if name:
                _, modules, conditions, directory = self.scope
                self.tests += SourceReader(self.path.parent / name[1], directory, modules,
                                           conditions + cfg(self.attributes)).read()
        return None

    def on_module(self, found):
        attributes = self.take_attributes()
        _, modules, conditions, directory = self.scope
        modules, conditions = (*modules, found["module"]), conditions + cfg(attributes)
        named = [a for a in attributes if re.match(r"path\s*=", a)]
        if found["body"] == "{":
            self.depth += 1
            self.scopes.append((self.depth, modules, conditions, directory / found["module"]))
            return
        if named:
            relative = json.loads(named[0].split("=", 1)[1])
            inline = len(self.scopes) > 1
            path = ((directory if inline else self.path.parent) / relative).resolve()
            below = path.parent
        else:
            path = directory / f"{found['module']}.rs"
            if not path.is_file():
                path = directory / found["module"] / "mod.rs"
            below = directory / found["module"]
        self.tests += SourceReader(path, below, modules, conditions).read()

    def on_function(self, found):
        attributes = self.take_attributes()
        if any(re.fullmatch(r"(?:\w+::)*test(?:\(.*\))?", a, re.S) for a in attributes):
            ignored = any(re.match(r"ignore\b", a) for a in attributes)
            self.add(found["function"], ignored, cfg(attributes), found.start())

    def add(self, function, ignored, conditions, offset):
        _, modules, outer, _ = self.scope
        line = self.text.count("\n", 0, offset) + 1
        self.tests.append(Test("::".join((*modules, function)), ignored, outer + conditions,
                               self.path, line))

    def on_open(self, _):
        self.take_attributes()
        self.depth += 1

    def on_end(self, _):
        """Drop the attributes of an item without a body, such as a use declaration."""
        self.take_attributes()

    def on_close(self, _):
        self.take_attributes()
        if len(self.scopes) > 1 and self.scope[0] == self.depth:
            self.scopes.pop()
        self.depth -= 1


def cfg(attributes):
    return tuple(a[4:-1] for a in attributes if a.startswith("cfg("))


def cargo_targets(root=ROOT, manifest=MANIFEST):
    """Return the root source file of each Cargo target in the workspace, by suite name."""
    if not shutil.which("cargo"):
        raise InventoryError("cargo is not on PATH. First run: source scripts/noctium-dev-env.sh")
    listing = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--offline", "--format-version", "1",
         "--manifest-path", str(root / manifest)], capture_output=True, text=True, check=True)
    found = {}
    for package in json.loads(listing.stdout)["packages"]:
        prefix = "" if package["name"] == "noctium-runtime" else f"{package['name']}/"
        for target in package["targets"]:
            kind = target["kind"][0]
            name = {"test": target["name"], "example": f"--example {target['name']}",
                    "bin": f"--bin {target['name']}"}.get(kind, "--lib")
            if kind != "custom-build":
                found[prefix + name] = Path(target["src_path"])
    return found


def inventory(targets):
    """Map each suite that has tests to those tests."""
    found = {}
    for name, path in sorted(targets.items()):
        tests = SourceReader(path, path.parent).read()
        if tests or not name.startswith("-") and "/" not in name:
            found[name] = tests
    return found
