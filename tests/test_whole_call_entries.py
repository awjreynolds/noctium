from collections import Counter
import hashlib
from pathlib import Path
import re
import shutil
import tempfile
import unittest

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
PAGE = ROOT / "docs/compatibility/whole-call-entries.md"
HEADER = "| Source | Contract | Entry | Check | First detected reason | Reasons | Check stops at |"
TABLE_SHA256 = "a661b6cf1afaad23279d0f76425fa1eb4bc183631ef5ad71e540692bca771c54"
NAME = r"(?:«[^»\n]+»|[\w.']+)"


def lean_code(text):
    output = []
    block = 0
    quoted = escaped = False
    line_comment = False
    i = 0
    while i < len(text):
        char, pair = text[i], text[i:i + 2]
        if line_comment:
            output.append("\n" if char == "\n" else " ")
            if char == "\n":
                line_comment = False
        elif block and pair in ("/-", "-/"):
            block += 1 if pair == "/-" else -1
            output.append("  ")
            i += 1
        elif block:
            output.append("\n" if char == "\n" else " ")
        elif quoted:
            output.append("\n" if char == "\n" else " ")
            if char == '"' and not escaped:
                quoted = False
            escaped = char == "\\" and not escaped
        elif pair in ("/-", "--"):
            block = int(pair == "/-")
            line_comment = pair == "--"
            output.append("  ")
            i += 1
        elif char == '"':
            output.append(" ")
            quoted = True
            escaped = False
        else:
            output.append(char)
        i += 1
    if block or quoted:
        raise ValueError("unterminated Lean comment or string")
    return "".join(output)


def example_files(root):
    return sorted(path for path in (root / "examples").rglob("*.lean")
                  if not any(part.startswith(".") or part == "build"
                             for part in path.relative_to(root / "examples").parts))


def source_entries(root):
    entries = Counter()
    for path in example_files(root):
        namespace = []
        contract = None
        for line in lean_code(path.read_text(encoding="utf-8")).splitlines():
            indentation = len(line) - len(line.lstrip())
            line = line.strip()
            if contract is not None:
                name, level = contract
                if line == "end" and indentation == level:
                    contract = None
                elif match := re.match(rf"entry\s+({NAME})(?:\s|$)", line):
                    if indentation > level:
                        entries[(path.relative_to(root).as_posix(), name,
                                 match[1].strip("«»"))] += 1
            elif match := re.fullmatch(rf"namespace\s+({NAME})", line):
                namespace.append(match[1].strip("«»"))
            elif match := re.fullmatch(rf"end\s+({NAME})", line):
                if namespace and namespace[-1] == match[1].strip("«»"):
                    namespace.pop()
            elif match := re.match(rf"noctium_contract\s+({NAME})(?:\s|$)", line):
                contract = (".".join([*namespace, match[1].strip("«»")]), indentation)
        if contract is not None:
            raise ValueError(f"unclosed contract in {path}")
    if not entries:
        raise ValueError("no example entry declarations found")
    return entries


def reported_table(page):
    if page.count(HEADER) != 1:
        raise ValueError("expected exactly one example table")
    return page[page.index(HEADER):]


def cells(line):
    result = [item.strip() for item in line.split("|")[1:-1]]
    if not line.startswith("|") or not line.endswith("|") or len(result) != 7:
        raise ValueError("invalid example table row")
    return result


def verify(root, page):
    table = reported_table(page)
    lines = table.splitlines()
    end = lines.index("")
    rows = [cells(line) for line in lines[2:end]]
    entries = Counter(tuple(row[:3]) for row in rows)
    if any(count != 1 for count in entries.values()):
        raise ValueError("repeated example entry in table")
    source = source_entries(root)
    if entries != source:
        raise ValueError(f"example entries differ: missing {list((source - entries).elements())}; "
                         f"extra {list((entries - source).elements())}")
    for row in rows:
        if row[3] not in ("true", "false") or not row[5].isdigit():
            raise ValueError("invalid verdict or reason count")
        if row[3] == "true" and (row[4] or int(row[5]) or row[6]):
            raise ValueError("true verdict carries refusal evidence")
        if row[3] == "false" and (not row[4] or not row[6]):
            raise ValueError("false verdict is missing its explanation")
    counts = Counter(row[3] for row in rows)
    unexplained = sum(row[3] == "false" and int(row[5]) == 0 for row in rows)
    summary = (f"{len(rows)} entries: {counts['true']} true, {counts['false']} false, "
               f"{unexplained} of them unexplained.")
    if lines[end + 1] != summary:
        raise ValueError("reported totals disagree with example table")
    if hashlib.sha256(table.encode("utf-8")).hexdigest() != TABLE_SHA256:
        raise ValueError("retained orchestrator table digest changed")
    return len(source), counts["true"], counts["false"]


class WholeCallEntries(unittest.TestCase):
    def setUp(self):
        self.page = PAGE.read_text(encoding="utf-8")
        self.table = reported_table(self.page)
        self.row = next(line for line in self.table.splitlines() if " | false | " in line)

    def reject(self, changed, reason, root=ROOT):
        with self.assertRaisesRegex(ValueError, reason):
            verify(root, changed)

    def test_present_sources_and_received_table(self):
        total, passed, refused = verify(ROOT, self.page)
        self.assertEqual(total, passed + refused)
        self.assertEqual(total, sum(source_entries(ROOT).values()))

    def test_removed_row(self):
        self.reject(self.page.replace(self.row + "\n", "", 1), "example entries differ")

    def test_repeated_row(self):
        self.reject(self.page.replace(self.row, self.row + "\n" + self.row, 1),
                    "repeated example entry")

    def test_changed_verdict(self):
        changed = self.row.replace(" | false | ", " | true | ", 1)
        self.reject(self.page.replace(self.row, changed, 1), "true verdict carries refusal evidence")

    def test_changed_verdict_with_consistent_totals(self):
        changed = "| " + " | ".join([*cells(self.row)[:3], "true", "", "0", ""]) + " |"
        page = self.page.replace(self.row, changed, 1)
        _, passed, refused = verify(ROOT, self.page)
        page = page.replace(f"{passed} true, {refused} false",
                            f"{passed + 1} true, {refused - 1} false", 1)
        self.reject(page, "retained orchestrator table digest changed")

    def test_changed_total(self):
        self.reject(re.sub(r"^\d+ entries:", "9 entries:", self.page, count=1, flags=re.MULTILINE),
                    "reported totals disagree")

    def test_added_source_entry(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for path in example_files(ROOT):
                target = root / path.relative_to(ROOT)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(path, target)
            path = root / "examples/EitherKey/Contract.lean"
            source = path.read_text(encoding="utf-8")
            added = "  entry extra uses stopInputs where\n  end\n"
            path.write_text(source.replace("  entry stop ", added + "  entry stop ", 1),
                            encoding="utf-8")
            self.reject(self.page, r"example entries differ: missing .*extra", root)

    def test_refusal_without_its_explanation(self):
        for place in (4, 6):
            row = cells(self.row)
            row[place] = ""
            with self.subTest(column=place):
                self.reject(self.page.replace(self.row, "| " + " | ".join(row) + " |", 1),
                            "false verdict is missing its explanation")

    def test_row_without_a_source_entry(self):
        invented = self.row.replace(cells(self.row)[2], "invented", 1)
        self.reject(self.page.replace(self.row, self.row + "\n" + invented, 1),
                    r"example entries differ: missing \[\]; extra .*invented")

    def test_unknown_verdict(self):
        self.reject(self.page.replace(self.row, self.row.replace("| false |", "| maybe |"), 1),
                    "invalid verdict")

    def test_interfaces_and_comments_hold_no_contract_entry(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "examples/Two.lean"
            path.parent.mkdir()
            path.write_text("noctium_interface Asked where\n  entry ask accepts [] yields []\nend\n"
                            "noctium_contract Own where\n/-\n  entry old uses inputs where\n-/\n"
                            "  entry run uses inputs where\n  end\nend\n",
                            encoding="utf-8")
            self.assertEqual(source_entries(Path(folder)),
                             Counter([("examples/Two.lean", "Own", "run")]))


if __name__ == "__main__":
    unittest.main()
