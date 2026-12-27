"""What the code rules report, and which text counts as a comment or an excuse."""

from __future__ import annotations

from dataclasses import dataclass
import re

ALLOWED_COMMENT = re.compile(
    r"\A(?:#!\s*/"
    r"|# shellcheck (?:source|shell)="
    r"|// swift-tools-version:"
    r"|(?://|#|--|/\*+|/-)\s*(?:SPDX-License-Identifier:|Copyright \(c\) ))",
    re.IGNORECASE,
)
ACTION_VERSION = re.compile(r"\A# v\d+(?:\.\d+)*\Z")
SUPPRESSION = re.compile(
    r"\A(?://|#|/\*+)\s*(?:noqa\b|(?:type|ty|zizmor): ignore|shellcheck disable="
    r"|@ts-(?:ignore|nocheck|expect-error)\b)"
)
EXPECTED_TYPE_ERROR = re.compile(r"\A(?://|/\*)\s*@ts-expect-error\b")
DOCUMENTATION = {
    "rust": re.compile(r"\A(?://[/!](?!/)|/\*[*!](?!/))"),
    "swift": re.compile(r"\A(?:///(?!/)|/\*\*(?!/))"),
    "kotlin": re.compile(r"\A/\*\*(?!/)"),
    "typescript": re.compile(r"\A/\*\*(?!/)"),
    "javascript": re.compile(r"\A/\*\*(?!/)"),
    "c": re.compile(r"\A/\*\*(?!/)"),
}
EXCUSE = re.compile(
    r"\b(?:TODO|FIXME|XXX|HACK)\b"
    r"|(?i:\bfor now\b|\bgood enough\b|\bquick fix\b|\bcannot yet\b|\bwork-?arounds?\b"
    r"|\b(?:do|does|did|is|are|has|have) not yet\b"
    r"|\bnot yet (?:implement|support|cover|check|prove|test|handle|wire|possible|complete)"
    r"|\btemporar(?:y|ily) (?:fix|hack|solution|measure|limit|exception|skip|disable|allow|ignore)"
    r"|\bsimplified (?:version|model|implementation|check|proof|for)\b"
    r"|\bplaceholder (?:until|for|value|implementation|proof)\b"
    r"|\bin a (?:later|future|follow-?up) (?:version|change|release|step|pr|commit)\b)"
)
TEST_PATH = re.compile(r"(?:^|[/_.-])tests?(?:[/_.-]|$)", re.IGNORECASE)


@dataclass(frozen=True)
class Hit:
    """One place that breaks a rule. A budget rule counts more than one per place."""

    rule: str
    path: str
    line: int
    text: str
    count: int = 1


def excuses(path: str, line: int, text: str) -> list[Hit]:
    """Report each excuse in kept documentation or in the reason field of a tool."""
    plain = re.sub(r"\s*\n\s*(?:///?|\*|#)?\s*", " ", text)
    return [Hit("excuse", path, line, found[0]) for found in EXCUSE.finditer(plain)]


def comment_hits(language: str, path: str, line: int, text: str) -> list[Hit]:
    """Classify one comment that a parser found."""
    text = text.strip()
    if ALLOWED_COMMENT.match(text) or (language == "yaml" and ACTION_VERSION.match(text)):
        return []
    if SUPPRESSION.match(text):
        if EXPECTED_TYPE_ERROR.match(text) and TEST_PATH.search(path):
            return []
        return [Hit("suppressed-check", path, line, text), *excuses(path, line, text)]
    documented = DOCUMENTATION.get(language)
    if documented and documented.match(text) and (language != "c" or path.endswith(".h")):
        return excuses(path, line, text)
    return [Hit("comment", path, line, text)]
