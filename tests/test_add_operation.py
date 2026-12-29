import re
import subprocess
import sys
import unittest
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from code_rules.lean import blanked, spans
from rust_test_inventory import blank_literals

PAGE = ROOT / "docs/add-an-operation.md"
LINK = re.compile(r"\[([^\]]+)\]\(([^)]+)\)")
ROW = re.compile(r"^\| \[[^\]]+\]\(\.\./([^)]+)\) \| ([^|]+) \| (.+) \|$", re.M)
DECL = re.compile(
    r"^ *(?:(?:pub(?:\(\w+\))?|private|partial) +)*(?:def|inductive|theorem|fn|enum) +([\w.]+)"
    r"|^(?:local macro|scoped syntax)\b", re.M
)
OP = re.compile("counter_?less_?than", re.I)
RELATED = {
    "proofs/EffectCallCompile.lean": {"loadLess"},
    "proofs/EffectCallEffects.lean": {"less_run", "loadLess_agrees"},
    "runtime/src/preparation/cursor/records.rs": {"generated_preparation_records"},
}
SUPPORT = {
    "tests/CounterCompare.lean", "tests/SyntaxFormCoverage.lean", "tests/SourceFormCoverage.lean",
    "tests/NumberedMembers.lean", "tests/EffectCallLedger.lean", "scripts/code_rules/lean.py",
    "scripts/language_coverage.py", "scripts/proofs/replay-effect-calls.sh",
    "runtime/src/preparation/cursor/records.txt", "docs/review/registration-boundaries.md",
}


def inventory():
    files = subprocess.check_output([
        "git", "grep", "--threads=3", "-ilE", OP.pattern, "--", "Noctium/*.lean", "proofs/*.lean", "runtime/src/*.rs"
    ], cwd=ROOT, text=True).splitlines()
    result = {}
    for file in sorted(set(files) | RELATED.keys()):
        source = (ROOT / file).read_text()
        code = blanked(source, list(spans(source))) if file.endswith(".lean") else blank_literals(source)
        starts = list(DECL.finditer(code))
        names = set(RELATED.get(file, ()))
        for i, match in enumerate(starts):
            end = starts[i + 1].start() if i + 1 < len(starts) else len(code)
            if match[1] and OP.search(source[match.start():end]):
                names.add(match[1])
        declared = Counter(m[1] for m in starts)
        for name in names:
            if declared[name] != 1:
                raise ValueError(f"{file}: expected one declaration of {name}")
        if names:
            result[file] = names
    return result


def check(text, expected):
    if len(text.splitlines()) > 120:
        raise ValueError("over 120 lines")
    links = Counter()
    for label, target in LINK.findall(text):
        path = (PAGE.parent / target).resolve()
        file = str(path.relative_to(ROOT))
        if label != path.name or not path.is_file():
            raise ValueError(target)
        links[file] += 1
    required = Counter(set(expected) | SUPPORT)
    if links != required:
        raise ValueError(f"missing {required - links}, extra {links - required}")
    found = {}
    for file, names, decision in ROW.findall(text):
        entries = names.split(", ")
        if file in found or not decision.strip() or not all(re.fullmatch(r"`[\w.]+`", n) for n in entries):
            raise ValueError(file)
        found[file] = Counter(n.strip("`") for n in entries)
    wanted = {file: Counter(names) for file, names in expected.items()}
    if found != wanted:
        raise ValueError({f: (found.get(f), wanted.get(f)) for f in found.keys() | wanted.keys()
                          if found.get(f) != wanted.get(f)})
    example = "counterLessThan total against threshold as isBelow"
    if text.count(f"`{example}`") != 1 or example not in (ROOT / "tests/CounterCompare.lean").read_text():
        raise ValueError(example)
    for command in ("python3 -B scripts/check-unrun-lean.py tests/CounterCompare.lean",
                    "python3 -B tests/test_add_operation.py"):
        if text.count(f"`{command}`") != 1 or not (ROOT / command.split()[2]).is_file():
            raise ValueError(command)


class OperationGuide(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = PAGE.read_text()
        cls.expected = inventory()

    def test_guide(self):
        check(self.text, self.expected)

    def refuse(self, match, group, replacements):
        start, end = match.span(group)
        for replacement in replacements:
            with self.subTest(original=match[group], replacement=replacement):
                with self.assertRaises(ValueError):
                    check(self.text[:start] + replacement + self.text[end:], self.expected)

    def test_each_reference(self):
        for link in LINK.finditer(self.text):
            self.refuse(link, 0, ["", link[0] * 2])
            for group in (1, 2):
                self.refuse(link, group, ["", "missing", link[group] + "x"])
        for row in ROW.finditer(self.text):
            self.refuse(row, 0, ["", row[0] + "\n" + row[0]])
            names = row[2].split(", ")
            for i, name in enumerate(names):
                self.refuse(row, 2, [", ".join(names[:i] + replacement + names[i+1:])
                                     for replacement in ([], ["`missing`"], [name, name])])
            self.refuse(row, 3, ["", " "])
        for example in re.finditer(r"`counterLessThan [^`]+`", self.text):
            self.refuse(example, 0, ["", example[0] * 2, example[0].replace("total", "unknown")])
        for command in re.finditer(r"`python3 [^`]+`", self.text):
            self.refuse(command, 0, ["", command[0] * 2, command[0].replace(".py", ".other")])

    def test_directory_guides(self):
        for directory in (".scratch", ".github"):
            guide = ROOT / directory / "README.md"
            self.assertTrue(guide.read_text().strip(), directory)
            self.assertLessEqual(len(guide.read_text().splitlines()), 25, directory)

    def test_length(self):
        with self.assertRaisesRegex(ValueError, "120"):
            check(self.text + "\n" * 121, self.expected)


if __name__ == "__main__":
    unittest.main()
