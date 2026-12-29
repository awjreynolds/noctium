#!/usr/bin/env python3
import argparse
import re
from collections import Counter
from html.parser import HTMLParser
from pathlib import Path

REQUIRED = ('README.md', 'docs/ROADMAP.md', 'site/home.html')
STEMS = re.compile(r'\b(?:audit|review|approv|certif|verif|production|safe|sign(?:ed|ing)?[ -]+off)', re.I)
NO_AUDIT = re.compile(r'\b(?:no (?:independent )?audit)\b', re.I)
LEDGER = 'scripts/audit-sentences.txt'


class VisibleText(HTMLParser):
    def __init__(self):
        super().__init__()
        self.parts = []
        self.hidden = 0

    def handle_starttag(self, tag, attrs):
        if tag in ('script', 'style'):
            self.hidden += 1
        if tag in ('p', 'div', 'section', 'h1', 'h2', 'h3', 'li', 'br', 'footer', 'nav', 'td', 'th'):
            self.parts.append('\n')

    def handle_endtag(self, tag):
        if tag in ('script', 'style'):
            self.hidden -= 1
        if tag in ('p', 'div', 'section', 'h1', 'h2', 'h3', 'li', 'footer', 'nav', 'td', 'th'):
            self.parts.append('\n')

    def handle_data(self, data):
        if not self.hidden:
            self.parts.append(data)


def prose(path):
    raw = path.read_text(encoding='utf-8')
    if path.suffix == '.html':
        parser = VisibleText()
        parser.feed(raw)
        return ''.join(parser.parts)
    lines = []
    fence = None
    for line in raw.splitlines():
        marker = re.match(r'^\s*(`{3,}|~{3,})', line)
        if marker:
            token = marker[1]
            if fence is None:
                fence = token
            elif token[0] == fence[0] and len(token) >= len(fence):
                fence = None
            continue
        if fence is None:
            line = re.sub(r'\[([^]]+)\]\([^)]+\)', r'\1', line)
            lines.append(line.replace('**', '').strip(' -*#>\t'))
    return '\n'.join(lines)


def sentences(path):
    for line in prose(path).splitlines():
        for sentence in re.split(r'(?<=[.!?])\s+', ' '.join(line.split())):
            if sentence:
                yield sentence


def key(name, sentence):
    return f'{name}\t{sentence}'


def inspect(root):
    paths = {root / name for name in (*REQUIRED, 'SECURITY.md', 'docs/trust.md', 'docs/compiler.md')}
    for folder in ('docs/guide', 'site'):
        paths.update(p for p in (root / folder).rglob('*') if p.suffix in ('.md', '.html', '.txt') and not p.name.endswith('.license.txt'))
    errors = []
    observed = Counter()
    for path in sorted(paths):
        name = path.relative_to(root).as_posix()
        if not path.is_file():
            errors.append(f'{name}: required page missing')
            continue
        content = list(sentences(path))
        if name in REQUIRED and not any(NO_AUDIT.search(s) for s in content):
            errors.append(f'{name}: explicit no-audit sentence missing')
        observed.update(key(name, s) for s in content if STEMS.search(s))
    return errors, observed


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument('--list-sentences', action='store_true')
    args = parser.parse_args()
    errors, observed = inspect(args.root)
    if args.list_sentences:
        print('\n'.join(sorted(observed.elements())))
        return bool(errors)
    ledger = args.root / LEDGER
    if not ledger.is_file():
        errors.append(f'{LEDGER}: reviewed sentence list missing')
        reviewed = Counter()
    else:
        reviewed = Counter(ledger.read_text(encoding='utf-8').splitlines())
    unreviewed = observed - reviewed
    errors.extend(f'unreviewed sentence: {s}' for s in sorted(unreviewed))
    errors.extend(f'reviewed sentence absent: {s}' for s in sorted(reviewed - observed))
    for error in errors:
        print(error)
    if not errors:
        print(f'PASS audit status: {sum(observed.values())} reviewed sentences')
    return bool(errors)


if __name__ == '__main__':
    raise SystemExit(main())
