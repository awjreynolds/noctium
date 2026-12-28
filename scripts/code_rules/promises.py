from pathlib import Path
import re

from code_rules.lean import blanked, spans
from rust_test_inventory import blank_literals

LIST = "docs/review/core-promises.txt"


def check(root, base, citation, promise=False):
    file, name = citation.split("#")
    path = (base / file).resolve()
    if not path.is_relative_to(root) or not path.is_file():
        raise ValueError(f"missing file: {citation}")
    source = path.read_text()
    if file.endswith(".lean"):
        code = blanked(source, list(spans(source)))
        pattern = r"^(?:private )?(?:partial )?def " + re.escape(name) + r"(?=\s|$)"
        doc = r"/-- [^\n]+\. -/"
    else:
        code = blank_literals(source)
        pattern = r"^ *(?:pub(?:\(super\))? )?(?:async )?fn " + re.escape(name) + r"(?=\(|<)"
        doc = r" */// [^\n]+\."
    matches = list(re.finditer(pattern, code, re.M))
    if len(matches) != 1:
        raise ValueError(f"expected one declaration: {citation}, found {len(matches)}")
    if promise:
        line = code.count("\n", 0, matches[0].start())
        lines = source.splitlines()
        statement = lines[line - 1] if line else ""
        if not re.fullmatch(doc, statement) or len(statement) > 140 or re.search(
            r"[.!?]\s+[^-]|\b(?:TODO|FIXME)\b", statement
        ) or (line > 1 and lines[line - 2].strip().startswith(("/--", "///"))):
            raise ValueError(f"missing one-line promise: {citation}")
        return file, line


def promises(root: Path):
    names = (root / LIST).read_text().splitlines()
    if not names or len(set(names)) != len(names):
        raise ValueError("empty or repeated core promise entries")
    positions = set()
    for name in names:
        if not name.startswith(("Noctium/", "runtime/src/")) or ".." in name.split("/"):
            raise ValueError(f"outside trusted core: {name}")
        positions.add(check(root, root, name, True))
    return positions


def new_docs(diff, allowed):
    file = None
    line = 0
    for row in diff.splitlines():
        if row.startswith("+++ b/"):
            file = row[6:]
        elif row.startswith("@@ "):
            line = int(row.split()[2][1:].split(",")[0])
        elif file and row.startswith("+"):
            if row[1:].lstrip().startswith(("/--", "///", "/**")) and (file, line) not in allowed:
                yield file, line
            line += 1
