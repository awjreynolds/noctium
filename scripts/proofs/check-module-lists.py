#!/usr/bin/env python3
"""Compare the Lean modules that each shell script compiles with their real imports.

  check-module-lists.py [SCRIPT...]

A replay compiles hand-written lists of modules into an empty directory. Lean stops, often hours
later, at an import that the list leaves out or names too late. This check follows the loops,
functions, arrays and called scripts of each shell script in order, without running a command.
It takes every branch, except one that compares a loop variable with another word.
It does not see the imports of a source that a script writes or copies into its own directory,
a module that is only an argument of `noctium proof`, or a list written in Python.

Without a SCRIPT it also names each file under proofs/ that no script of a workflow compiles.
"""
import functools
import itertools
from pathlib import Path
import re
import runpy
import shlex
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
CLOSURE = "scripts/proofs/mint-source-closure.sh"
UNRUN, SUITES = "scripts/check-unrun-lean.py", "scripts/check-runtime-suites.py"
FOLLOWS_IMPORTS = {"scripts/proofs/check-reuse-theorems.sh", "scripts/proofs/emit-processor-matrix.sh"}
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)$", re.MULTILINE)
HEREDOC = re.compile(r"<<-?\s*(['\"]?)(\w+)\1([^\n]*\n)(?:.*?\n)??\s*\2(?=\n|$)", re.DOTALL)
LEADING = {"then", "else", "elif", "if", "while", "until", "do", "!", "{", "}", "(", ")", "time",
           "exec", "local", "export"}
VARIABLE = re.compile(r"\$\{(\w+|@)(?:\[@\])?\}|\$(\w+|@)")
SUFFIX = re.compile(r"\$\{(\w+)%([^{}*?]+)\}")
LEAN = re.compile(r"(?:^|[\s/])(?:isolated_)?lean(?=\s|$)")
SOURCES = ("contracts", "examples", "proofs", "scripts", "tests")
MAX_DEPTH = 12


class Unreadable(Exception):
    pass


def imports(source: Path) -> list[str]:
    """Name the modules of this repository that a Lean file imports, also by a short name."""
    lines = (line.partition("--")[0] for line in IMPORT.findall(source.read_text()))
    return [name for line in lines for name in line.split() if name.split(".")[0] != "Noctium"
            and (module_file(name).is_file() or name in short_names(ROOT))]


@functools.cache
def short_names(root: Path) -> set[str]:
    """Name each Lean file as a script does that compiles it to the root of its directory."""
    return {name.stem for folder in SOURCES for name in (root / folder).rglob("*.lean")}


def module_file(name: str) -> Path:
    return ROOT / (name.replace(".", "/") + ".lean")


def braces(word: str) -> list[str]:
    match = re.search(r"(?<!\$)\{([^{}]*,[^{}]*)\}", word)
    if match is None:
        return [word]
    return [full for part in match[1].split(",")
            for full in braces(word[:match.start()] + part + word[match.end():])]


def commands(text: str, name: str) -> list[list[str]]:
    """Split a script into its simple commands, in the order they are written."""
    text = re.sub(r"^\s*#.*$", "", text, flags=re.MULTILINE).replace("\\\n", " ")
    text = re.sub(r"\s#\s[^'\"\n]*$", "", HEREDOC.sub(r"\3", text), flags=re.MULTILINE)
    lexer = shlex.shlex(text, posix=True, punctuation_chars=";&|()<>\n")
    lexer.whitespace, lexer.commenters, lexer.whitespace_split = " \t", "", True
    try:
        words = list(lexer)
    except ValueError as error:
        raise Unreadable(f"{name}: {error}") from error
    found, current, depth = [], [], 0
    for word in words:
        if current and current[-1].endswith("=") and word.startswith("("):
            depth = 1
            if word.startswith("()"):
                found.append(["array", *current])
                current, depth = [], 0
        elif depth and word.strip("\n") == "":
            continue
        elif depth and word.startswith(")"):
            found.append(["array", *current])
            current, depth = [], 0
        elif depth or not re.fullmatch(r"[;&|()\n]+", word) or word == "()":
            current.append(word)
        elif current:
            found.append(current)
            current = []
    return [*found, current] if current else found


class Script:
    """Walk one script and record each import that no earlier command compiled."""

    def __init__(self, faults: list[str]):
        self.faults, self.compiled, self.sources = faults, set(), 0

    def follow(self, path: Path, arguments: list[str], depth: int = 0) -> None:
        if depth > MAX_DEPTH:
            raise Unreadable(f"{path.relative_to(ROOT)}: scripts call each other")
        name = str(path.relative_to(ROOT))
        scope = {"path": path, "name": name, "depth": depth, "functions": {}, "arrays": {},
                 "running": set()}
        self.run(commands(path.read_text(), name), {"@": arguments, "loops": ()}, scope)

    def run(self, rows: list[list[str]], values: dict, scope: dict) -> None:
        index = 0
        while index < len(rows):
            row = rows[index]
            while row and row[0] in LEADING:
                row = row[1:]
            if rows[index][0] in ("if", "elif") and self.differs(row, values, scope):
                index = self.branch_end(rows, index)
                continue
            if row and (row[0] in ("for", "function") or "()" in row[:2]):
                end = self.block_end(rows, index, scope["name"])
                self.block(row, rows[index + 1:end], values, scope)
                index = end
            elif row:
                self.command(row, values, scope)
            index += 1

    def block_end(self, rows: list[list[str]], start: int, name: str) -> int:
        loop = "for" in rows[start][:2]
        opening, closing = ({"do"}, "done") if loop else ({"{"}, "}")
        depth = sum(word in opening for word in rows[start])
        for index in range(start + 1, len(rows)):
            depth += sum(word in opening for word in rows[index][:3])
            depth -= rows[index][0] == closing
            if not depth and rows[index][0] == closing:
                return index
        raise Unreadable(f"{name}: no end for {' '.join(rows[start][:3])}")

    def differs(self, row: list[str], values: dict, scope: dict) -> bool:
        if len(row) != 5 or row[0] != "[[" or row[2] != "==":
            return False
        match = VARIABLE.fullmatch(row[1])
        looped = match and (match[1] or match[2]) in values["loops"]
        return bool(looped) and self.expand(row[1:2], values, scope) != row[3:4]

    @staticmethod
    def branch_end(rows: list[list[str]], start: int) -> int:
        depth = 0
        for index in range(start + 1, len(rows)):
            if not depth and rows[index][0] in ("elif", "else", "fi"):
                return index
            depth += (rows[index][0] == "if") - (rows[index][0] == "fi")
        raise Unreadable(f"no end for {' '.join(rows[start])}")

    def block(self, row: list[str], body: list[list[str]], values: dict, scope: dict) -> None:
        if row[0] != "for":
            scope["functions"][row[1] if row[0] == "function" else row[0]] = body
            return
        loops = (*values["loops"], row[1])
        for item in self.expand(row[3:], values, scope):
            self.run(body, {**values, row[1]: item, "loops": loops}, scope)

    def expand(self, row: list[str], values: dict, scope: dict) -> list[str]:
        found = []
        for word in itertools.chain.from_iterable(map(braces, row)):
            match = VARIABLE.fullmatch(word)
            name = match and (match[1] or match[2])
            if name in scope["arrays"] and "[@]" in word:
                found += scope["arrays"][name]
            elif name == "@":
                found += values["@"]
            elif re.fullmatch(rf"(?:{'|'.join(SOURCES)})/[\w/]*\*\.lean", word):
                found += sorted(str(path.relative_to(ROOT)) for path in ROOT.glob(word))
            else:
                word = SUFFIX.sub(lambda m: self.value(m, values).removesuffix(m[2]), word)
                found.append(VARIABLE.sub(lambda m: self.value(m, values), word))
        return found

    @staticmethod
    def value(match: re.Match, values: dict) -> str:
        name = match[1] or match[2]
        if name.isdigit() and 0 < int(name) <= len(values["@"]):
            return values["@"][int(name) - 1]
        known = values.get(name)
        return known if isinstance(known, str) else match[0]

    def command(self, row: list[str], values: dict, scope: dict) -> None:
        if row[0] == "array":
            name = row[1].rstrip("+=")
            old = scope["arrays"].get(name, []) if row[1].endswith("+=") else []
            scope["arrays"][name] = old + self.expand(row[2:], values, scope)
            return
        while row and (match := re.fullmatch(r"(\w+)=(.*)", row[0], re.DOTALL)):
            values[match[1]] = "".join(self.expand([match[2]], values, scope)) if match[2] else ""
            row = row[1:]
        row = self.expand(row, values, scope)
        if not row:
            return
        if row[0] == "shift":
            count = int(row[1]) if row[1:] and row[1].isdigit() else 1
            values["@"] = values["@"][count:]
        elif row[0] in scope["functions"]:
            self.function(row, values, scope)
        elif row[0] in ("bash", "source", "."):
            self.call(row[1:], scope)
        else:
            self.lean(row, scope["name"])

    def function(self, row: list[str], values: dict, scope: dict) -> None:
        call = tuple(row)
        if call not in scope["running"]:
            if len(scope["running"]) >= MAX_DEPTH:
                raise Unreadable(f"{scope['name']}: functions call each other")
            running = scope["running"] | {call}
            self.run(scope["functions"][row[0]], {**values, "@": row[1:]},
                     {**scope, "running": running})

    def call(self, row: list[str], scope: dict) -> None:
        """Follow a called script, unless it makes a scratch directory of its own."""
        script = next((word for word in row if word.endswith(".sh")), "")
        named = re.sub(r"^.*\$\w*[})]*/", "", script)
        path = next((p for p in (ROOT / named, scope["path"].parent / named) if p.is_file()), None)
        if not script or path is None:
            return
        if path == ROOT / CLOSURE:
            self.closure([word for word in row if module_file(word).is_file()])
        elif not separate(path):
            self.follow(path, row[row.index(script) + 1:], scope["depth"] + 1)

    def closure(self, names: list[str]) -> None:
        for name in names:
            if name not in self.compiled:
                self.compiled.add(name)
                self.closure(imports(module_file(name)))

    def lean(self, row: list[str], name: str) -> None:
        if "compile" not in row and not any(LEAN.search(word) for word in row):
            return
        for word in (part for whole in row
                     for part in (whole.split() if LEAN.search(whole) else [whole])):
            if re.match(rf"(?:{'|'.join(SOURCES)})/[^\s]*\$[^\s]*\.lean$", word):
                raise Unreadable(f"{name}: unknown value in {word}")
            source = ROOT / word
            if word.endswith(".lean") and source.is_file():
                self.sources += 1
                self.faults += [f"{name}: {word} imports {module}, which is not compiled before it"
                                for module in imports(source) if module not in self.compiled]
        for flag, output in itertools.pairwise(row):
            if flag == "-o" and output.endswith(".olean"):
                self.compiled |= self.written(output.removesuffix(".olean"))

    @staticmethod
    def written(output: str) -> set[str]:
        parts = output.split("/")
        names = {name for start in range(len(parts))
                 if module_file(name := ".".join(parts[start:])).is_file()}
        return names or {parts[-1]}


def separate(path: Path) -> bool:
    """Tell whether a script compiles into a scratch directory of its own."""
    text = path.read_text()
    return "mktemp" in text and (".olean" in text or Path(CLOSURE).name in text)


def tracked() -> list[Path]:
    listed = subprocess.run(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard",
                             "*.sh"], cwd=ROOT, capture_output=True, text=True, check=True)
    return [ROOT / name for name in sorted(listed.stdout.split("\0"))
            if name and name not in FOLLOWS_IMPORTS]


def first_scripts() -> list[Path]:
    """List the scripts, without those that only extend the directory of their caller."""
    texts = {path: path.read_text() for path in tracked()}
    return [path for path in texts if separate(path)
            or not any(path.name in text for name, text in texts.items() if name != path)]


def check(paths: list[Path]) -> tuple[list[str], int, int]:
    """Return the faults, and how many scripts and Lean commands were read."""
    faults, scripts, sources = [], 0, 0
    for path in paths:
        script = Script(faults)
        script.follow(path, [])
        scripts, sources = scripts + bool(script.sources), sources + script.sources
    return sorted(set(faults)), scripts, sources


def unreached(root: Path) -> list[str]:
    """Name the proofs that no script of a workflow names, imports or finds by itself."""
    lean, suites = (runpy.run_path(str(ROOT / name)) for name in (UNRUN, SUITES))
    files = lean["repository_files"](root)
    graph = lean["imports"](root, {name for name in files if name.endswith(".lean")})
    found = UNRUN in suites["called_scripts"](root, suites["workflow_steps"](root))
    return [f"{name}: no script that a workflow runs compiles this proof"
            for name in lean["unrun"](root, graph)
            if name.startswith("proofs/") and (not found or name in lean["PREPARED"])]


def main() -> None:
    try:
        faults, scripts, sources = check([Path(name).resolve() for name in sys.argv[1:]]
                                         or first_scripts())
    except Unreadable as error:
        sys.exit(f"cannot read a script: {error}")
    if not sys.argv[1:]:
        faults += unreached(ROOT)
    if faults:
        sys.exit("\n".join(faults))
    if not sources:
        sys.exit("no script compiles a Lean file")
    print(f"{sources} Lean commands in {scripts} scripts find every module they import")


if __name__ == "__main__":
    main()
