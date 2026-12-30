"""Tests for scripts/check-markdown-links.py."""

from pathlib import Path
import runpy
import unittest

EVERY_PULL_REQUEST = True
SCRIPT = Path(__file__).resolve().parents[1] / "scripts/check-markdown-links.py"
check = runpy.run_path(str(SCRIPT))["check"]


def broken(source, *files, **pages):
    """Check docs/page.md beside the named files and pages."""
    texts = {"docs/page.md": source} | {f"docs/{name}.md": text for name, text in pages.items()}
    return check(texts, set(texts) | set(files), lambda name: 3)


class MarkdownLinks(unittest.TestCase):
    def test_missing_lean_modules_in_examples_and_prose(self):
        source = """```lean
import Noctium.Backend.Removed
```
Run `lake build Noctium.Backend.Zkir Noctium.Missing`.
See `Gone.lean#lower` or `Noctium/Old.lean`.
The module `Noctium.Absent` moved.
Build the `Noctium.Old` module.
"""
        self.assertEqual(broken(source, "Noctium/Backend/Zkir.lean"), [
            "docs/page.md:2: missing Lean module: Noctium/Backend/Removed.lean",
            "docs/page.md:4: missing Lean module: Noctium/Missing.lean",
            "docs/page.md:5: missing Lean module: Noctium/Old.lean",
            "docs/page.md:5: missing Lean module: docs/Gone.lean",
            "docs/page.md:6: missing Lean module: Noctium/Absent.lean",
            "docs/page.md:7: missing Lean module: Noctium/Old.lean",
        ])

    def test_modules_are_distinct_from_declarations(self):
        self.assertEqual(broken("import Noctium.Compiler\nSee `Local.lean#lower` and `Noctium.Compiler.lower`.",
                                "Noctium/Compiler.lean", "docs/Local.lean"), [])

    def test_accepts_files_directories_and_other_sites(self):
        text = """[a](other.md) [b](../src/a.py#L3) [c](../src) [d](<../src/two words.py>)
[e](https://example.com/none.md) [f](mailto:a@example.com) ![g](../src/a.py "title")
[h][ref] [i](/docs/other.md) [j](../src/two%20words.py)

[ref]: other.md
"""
        self.assertEqual(broken(text, "src/a.py", "src/two words.py", other=""), [])

    def test_reports_each_kind_of_missing_file_with_its_line(self):
        text = """
[a](none.md)
[![image](none.png)](page.md)
<a href="none.html">x</a>
[ref]: none.txt
"""
        self.assertEqual(
            broken(text),
            [
                "docs/page.md:2: missing file: none.md",
                "docs/page.md:3: missing file: none.png",
                "docs/page.md:4: missing file: none.html",
                "docs/page.md:5: missing file: none.txt",
            ],
        )

    def test_a_line_number_lies_inside_its_file(self):
        def found(anchor):
            page = {"docs/page.md": f"[a](../a.lean#{anchor})"}
            return check(page, {"docs/page.md", "a.lean"}, lambda name: 3)

        for anchor in ("L1", "L3", "L1-L3", "L2C5-L3C1", "name"):
            with self.subTest(anchor):
                self.assertEqual(found(anchor), [])
        for anchor in ("L0", "L4", "L970", "L2-L4", "L3C1-L4C2"):
            with self.subTest(anchor):
                self.assertEqual(found(anchor), [f"docs/page.md:1: a.lean has 3 lines: ../a.lean#{anchor}"])

    def test_letter_case_must_match(self):
        self.assertEqual(
            broken("[a](Other.md)", other=""), ["docs/page.md:1: missing file: Other.md"]
        )

    def test_a_link_cannot_leave_the_repository(self):
        self.assertEqual(len(broken("[a](../../other.md)", "other.md")), 1)

    def test_anchors_follow_the_github_names(self):
        page = """# One `two_three` & four!
## Same
## Same
## A [link](page.md) here
## Closed ##
<a id="custom"></a>
"""
        good = "one-two_three--four same same-1 a-link-here closed custom".split()
        self.assertEqual(broken("".join(f"[a](other.md#{name}) " for name in good), other=page), [])
        for name in ("one", "same-2", "Same"):
            with self.subTest(name=name):
                self.assertEqual(
                    broken(f"[a](other.md#{name})", other=page),
                    [f"docs/page.md:1: missing anchor: other.md#{name}"],
                )

    def test_checks_anchors_on_the_same_page(self):
        self.assertEqual(broken("# Here\n[a](#here)"), [])
        self.assertEqual(broken("# Here\n[a](#there)"), ["docs/page.md:2: missing anchor: #there"])

    def test_code_and_comments_hold_no_links_or_headings(self):
        text = "`[a](none.md)`\n```sh\n# Fenced\n[b](none.md)\n```\n<!-- [c](none.md) -->\n"
        self.assertEqual(broken(text), [])
        self.assertEqual(len(broken("[a](other.md#fenced)", other=text)), 1)
        self.assertEqual(broken(text + "[d](none.md)"), ["docs/page.md:7: missing file: none.md"])


if __name__ == "__main__":
    unittest.main()
