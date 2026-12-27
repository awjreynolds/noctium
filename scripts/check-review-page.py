"""Check backend citations and the short promises on the registration path."""

from pathlib import Path
import re

from code_rules.promises import check, promises

ROOT = Path(__file__).resolve().parents[1]
PAGE = ROOT / "Noctium/Backend/README.md"


def main():
    citations = re.findall(r"`([^`\n]+#[^`\n]+)`", PAGE.read_text())
    if not citations:
        raise ValueError("missing citations")
    for citation in citations:
        check(ROOT, PAGE.parent, citation)
    print(f"Resolved {len(citations)} citations and {len(promises(ROOT))} adjacent promises.")


if __name__ == "__main__":
    main()
