import ast
from collections import Counter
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


def diff_path(header):
    path = header.rstrip("\t")
    if path.startswith('"'):
        path = ast.literal_eval("b" + path).decode()
    return None if path == "/dev/null" else path[2:]


def block_text(lines, start):
    first = lines[start].lstrip()
    opening, closing = ("/*", "*/") if first.startswith("/**") else ("/-", "-/")
    edges = re.compile(re.escape(opening) + "|" + re.escape(closing))
    depth = 0
    for end in range(start, len(lines)):
        for edge in edges.finditer(lines[end]):
            depth += 1 if edge[0] == opening else -1
            if not depth:
                return "\n".join(lines[start:end + 1]).lstrip()
    return "\n".join(lines[start:]).lstrip()


def doc_edits(diff, source):
    paths = [None, None]
    lines = [0, 0]
    headers = True
    rows = diff.split("\n")
    for index, row in enumerate(rows):
        if row.startswith("diff --git "):
            paths = [None, None]
            headers = True
        elif headers and row.startswith(("--- ", "+++ ")):
            paths[row[0] == "+"] = diff_path(row[4:])
        elif row.startswith("@@ "):
            headers = not diff.startswith("diff --git ")
            lines = [int(item[1:].split(",")[0]) for item in row.split()[1:3]]
        elif row.startswith(("+", "-")):
            added = row[0] == "+"
            file, line = paths[added], lines[added]
            lines[added] += 1
            text = row[1:].lstrip()
            if file and file.endswith(".rs") and re.match(r"^#\s*!?\s*\[\s*doc\s*=", text):
                yield added, file, line, text
                continue
            if not file or not text.startswith(("/--", "///", "/**")):
                continue
            if not text.startswith("///"):
                if source:
                    text = block_text(source(file, not added), line - 1)
                else:
                    body = []
                    for part in rows[index:]:
                        if not part.startswith(row[0]):
                            break
                        body.append(part[1:])
                    text = block_text(body, 0)
            yield added, file, line, text


def new_docs(diff, allowed, generated=lambda file, old: False, source=None):
    removed = Counter()
    added = []
    for addition, file, line, text in doc_edits(diff, source):
        if addition:
            added.append((file, line, text))
        elif not generated(file, True):
            removed[file, line, text] += 1

    for file, line, text in added:
        if removed[file, line, text]:
            removed[file, line, text] -= 1
    moves = Counter()
    for (_, _, text), count in removed.items():
        moves[text] += count
    for file, line, text in sorted(added, key=lambda item: item[:2] not in allowed):
        if moves[text] and not generated(file, False):
            moves[text] -= 1
        elif (file, line) not in allowed:
            yield file, line
