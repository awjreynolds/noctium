#!/usr/bin/env python3
"""Check Lean modules, relative links and heading anchors in tracked Markdown files.

A target must be a tracked file or directory, with the same letter case. An
anchor on a Markdown page must match a heading as GitHub names it, or an HTML
id. A line number on a source file must lie inside that file. External links are
skipped.
"""

import html
from pathlib import Path
import posixpath
import re
import subprocess
import sys
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
CODE = re.compile(r"(?<!`)(`+)(?!`)(.+?)(?<!`)\1(?!`)", re.DOTALL)
HEADING = re.compile(r"^ {0,3}#{1,6}[ \t]+(.*?)(?:[ \t]+#+)?[ \t]*$", re.MULTILINE)
INLINE = re.compile(
    r"\]\(\s*(?:<([^>\n]*)>|([^\s()]*(?:\([^\s()]*\)[^\s()]*)*))(?:\s+[\"'(][^\n]*?)?\s*\)"
)
REFERENCE = re.compile(r"^ {0,3}\[[^\]\n]+\]:[ \t]*<?([^\s>]+)", re.MULTILINE)
ATTRIBUTE = re.compile(r"<[a-zA-Z][^>]*?\s(?:href|src)\s*=\s*[\"']([^\"']+)[\"']")
IDENTIFIER = re.compile(r"<[a-zA-Z][^>]*?\s(?:id|name)\s*=\s*[\"']([^\"']+)[\"']")
LINES = re.compile(r"L(\d+)(?:C\d+)?(?:-L(\d+)(?:C\d+)?)?")
EXTERNAL = re.compile(r"[a-zA-Z][a-zA-Z0-9+.-]*:|//")


def without_fences(text: str) -> str:
    """Blank fenced code and HTML comments, keeping the line numbers."""
    lines, fence = [], None
    for line in text.splitlines():
        found = FENCE.match(line)
        if fence:
            if found and found[1].startswith(fence) and not found[2].strip():
                fence = None
            line = ""
        elif found and not (found[1][0] == "`" and "`" in found[2]):
            fence, line = found[1], ""
        lines.append(line)
    return re.sub(
        r"<!--.*?-->", lambda part: "\n" * part[0].count("\n"), "\n".join(lines), flags=re.DOTALL
    )


def anchors(text: str) -> set[str]:
    """Name each heading as GitHub does, numbering the repeated ones."""
    text = without_fences(text)
    names = set(IDENTIFIER.findall(text))
    used: dict[str, int] = {}
    for heading in HEADING.findall(text):
        plain = re.sub(r"!?\[([^\]]*)\]\([^)]*\)", r"\1", heading)
        plain = html.unescape(re.sub(r"</?[a-zA-Z][^>]*>", "", plain))
        slug = re.sub(r"[^\w\- ]", "", plain.lower()).replace(" ", "-")
        name = slug
        while name in used:
            used[slug] += 1
            name = f"{slug}-{used[slug]}"
        used[name] = 0
        names.add(name)
    return names


def links(text: str) -> list[tuple[int, str]]:
    """List the line and target of every link outside code."""
    text = CODE.sub(lambda code: re.sub(r"[^\n]", " ", code[0]), without_fences(text))
    found = []
    for pattern in (INLINE, REFERENCE, ATTRIBUTE):
        for match in pattern.finditer(text):
            target = next((group for group in match.groups() if group is not None), "")
            found.append((text.count("\n", 0, match.start()) + 1, html.unescape(target)))
    return sorted(found)


MODULE = re.compile(r"\bNoctium(?:\.\w+)+")
NAMED_MODULE = re.compile(rf"\b(?:import|module|building)\s+`?({MODULE.pattern})")
MODULE_LABEL = re.compile(rf"`({MODULE.pattern})`\s+module\b")
BUILD = re.compile(r"\blake\s+build\s+([^`;&|]+)")
SOURCE = re.compile(r"\bNoctium/[\w/]+\.lean\b")
LOCAL_SOURCE = re.compile(r"`([\w.-]+\.lean)#")


def lean_references(page: str, text: str):
    for number, line in enumerate(text.splitlines(), 1):
        names = NAMED_MODULE.findall(line) + MODULE_LABEL.findall(line)
        for build in BUILD.finditer(line):
            names.extend(MODULE.findall(build[1]))
        for name in names:
            if not name.endswith(".lean"):
                yield number, name.replace(".", "/") + ".lean"
        for name in SOURCE.findall(line):
            yield number, name
        for name in LOCAL_SOURCE.findall(line):
            yield number, str(Path(page).parent / name)


def length(name: str) -> int:
    """Count the lines of a tracked file."""
    return len((ROOT / name).read_text(errors="replace").splitlines())


def check(pages: dict[str, str], tracked: set[str], length=length) -> list[str]:
    """Report missing Lean modules, link targets, anchors and line numbers by page and line."""
    directories = {"."} | {str(parent) for name in tracked for parent in Path(name).parents}
    named: dict[str, set[str]] = {}
    broken = []
    for page, text in sorted(pages.items()):
        for line, name in sorted(set(lean_references(page, text))):
            if name not in tracked:
                broken.append(f"{page}:{line}: missing Lean module: {name}")
        for line, target in links(text):
            if EXTERNAL.match(target):
                continue
            path, _, anchor = target.partition("#")
            path, anchor = unquote(path.partition("?")[0]), unquote(anchor)
            base = "" if path.startswith("/") else posixpath.dirname(page)
            name = posixpath.normpath(posixpath.join(base, path.lstrip("/"))) if path else page
            if name not in tracked and name not in directories:
                broken.append(f"{page}:{line}: missing file: {target}")
            elif anchor and name in pages:
                if name not in named:
                    named[name] = anchors(pages[name])
                if anchor not in named[name]:
                    broken.append(f"{page}:{line}: missing anchor: {target}")
            elif (place := LINES.fullmatch(anchor)) and name in tracked:
                last = length(name)
                if not all(1 <= int(number) <= last for number in place.groups() if number):
                    broken.append(f"{page}:{line}: {name} has {last} lines: {target}")
    return broken


def main() -> int:
    listed = subprocess.run(
        ["git", "ls-files", "-z"], cwd=ROOT, capture_output=True, text=True, check=True
    )
    tracked = {name for name in listed.stdout.split("\0") if name}
    tracked = {name for name in tracked if not name.endswith(".lean") or (ROOT / name).is_file()}
    pages = {
        name: (ROOT / name).read_text()
        for name in tracked
        if name.endswith(".md")
    }
    broken = check(pages, tracked)
    print("\n".join(broken) or f"Checked links and Lean modules in {len(pages)} Markdown files")
    return 1 if broken else 0


if __name__ == "__main__":
    sys.exit(main())
