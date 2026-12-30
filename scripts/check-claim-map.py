#!/usr/bin/env python3
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
CLAIM = "examples/EitherKey/CLAIM.md"
MAP = "docs/development/either-key-claim-map.json"
REPLAY = "scripts/proofs/replay-either-key.sh"

def require(condition, message):
    if not condition:
        raise ValueError(message)

def lean_code(text):
    depth = 0
    result = []
    index = 0
    while index < len(text):
        pair = text[index:index + 2]
        if pair == "/-":
            depth += 1
            index += 2
        elif pair == "-/" and depth:
            depth -= 1
            index += 2
        elif depth:
            result.append("\n" if text[index] == "\n" else " ")
            index += 1
        elif pair == "--":
            end = text.find("\n", index)
            index = len(text) if end < 0 else end
        elif text[index] == '"':
            end = re.match(r'"(?:\\.|[^"\\])*"', text[index:], re.S)
            require(end is not None, "unterminated Lean string")
            token = end[0]
            result.append("\n" * token.count("\n") + " ")
            index += len(token)
        else:
            result.append(text[index])
            index += 1
    require(depth == 0, "unterminated Lean block comment")
    return "".join(result)

def declaration_names(text):
    namespaces = []
    names = set()
    for line in lean_code(text).splitlines():
        match = re.match(r"^namespace\s+([\w.]+)\s*$", line)
        if match:
            namespaces.append(match[1])
        match = re.match(r"^end\s+([\w.]+)\s*$", line)
        if match and namespaces and match[1] == namespaces[-1]:
            namespaces.pop()
        match = re.match(r"^(?:private |protected )?theorem\s+([\w.]+)\b", line)
        if match:
            names.add(".".join([*namespaces, match[1]]))
    return names

def replay_files(root):
    text = (root / REPLAY).read_text().replace("\\\n", " ")
    gates = {}
    kernel = False
    closure = []

    def visit(module):
        if not module.startswith(("proofs.", "examples.")):
            return
        file = module.replace(".", "/") + ".lean"
        if file in gates:
            return
        gates[file] = "without --kernel"
        for imports in re.findall(r"^(?:public |private )?import\s+([^\n]+)",
                                  lean_code((root / file).read_text()), re.M):
            for dependency in imports.split():
                visit(dependency)

    for line in text.splitlines():
        line = line.strip()
        if line == "if [[ $kernel == 1 ]]; then":
            kernel = True
        elif line in {"else", "fi"}:
            kernel = False
        elif line.startswith("source scripts/proofs/mint-source-closure.sh --proof-only "):
            closure.extend(line.split()[3:])
        elif re.match(r"^(?:four_at_a_time )?(?:module|check) ", line):
            for file in re.findall(r"[\w./-]+\.lean\b", line):
                gates[file] = "with --kernel" if kernel else "without --kernel"
    direct = gates.copy()
    gates.clear()
    for module in closure:
        visit(module)
    gates.update(direct)
    return gates

def only_notes_added(page, digest):
    """Return whether the page is the one with this digest, or that page with more notes below the accepted text."""
    lines = page.splitlines(keepends=True)
    return any(hashlib.sha256(b"".join(lines[:end])).hexdigest() == digest
               for end in range(lines.index(b"---\n"), len(lines) + 1))

def verify(root=ROOT):
    claim = (root / CLAIM).read_bytes()
    mapping = json.loads((root / MAP).read_text())
    require(mapping["claim"] == CLAIM and mapping["replay"] == REPLAY, "map names other files")
    require(only_notes_added(claim, mapping["claimSha256"]), "claim SHA-256 changed")
    table = claim.decode().split("## What carries each sentence\n", 1)[1].split("\n## ", 1)[0]
    expected = dict(re.findall(r"^\| (\d+\..+?) \| (.+?) \|$", table, re.M))
    rows = mapping["rows"]
    counts = Counter(row["sentence"] for row in rows)
    require(not any(n != 1 for n in counts.values()), "repeated claim row")
    require(set(counts) == set(expected), "missing or unexpected claim row")
    gates = replay_files(root)
    for row in rows:
        sentence = row["sentence"]
        require(row["carrier"] == expected[sentence], f"wrong carrier: {sentence}")
        require(row["verdict"] in {"same", "weaker", "I cannot tell"}
                and isinstance(row["reason"], str) and bool(row["reason"].strip()),
                f"missing verdict or reason: {sentence}")
        references = row["lean"]
        network = row.get("network")
        require(bool(references) or network or row.get("finding") == "nothing found",
                f"no cited evidence or finding: {sentence}")
        for ref in references:
            file, name = ref["file"], ref["name"]
            require(file in gates, f"file not compiled by replay: {file}")
            require(ref["replay"] == gates[file], f"wrong replay mode: {file}")
            require(name in declaration_names((root / file).read_text()),
                    f"theorem not declared: {name} in {file}")
        if network:
            for key in ("script", "readback", "test"):
                path = root / network[key]
                require(path.is_file() and path.resolve().is_relative_to(root.resolve()),
                        f"missing network {key}: {network[key]}")
            require(bool(network["checks"]), f"missing network checks: {sentence}")
            source = (root / network["test"]).read_text()
            for name in network["checks"]:
                function = re.escape(name.rpartition("::")[2])
                require(re.search(rf"^\s*(?:pub(?:\(super\))? )?fn {function}\(", source, re.M),
                        f"network check not declared: {name}")
        require("network" not in row["carrier"] or network or row.get("finding") == "nothing found",
                f"missing network citation: {sentence}")
    return len(rows)

if __name__ == "__main__":
    try:
        print(f"PASS {verify()} claim rows")
    except (ValueError, KeyError, TypeError, OSError) as error:
        print(str(error), file=sys.stderr)
        sys.exit(1)
