import runpy
import unittest
from pathlib import Path
from unittest.mock import patch

BUILD = runpy.run_path(str(Path(__file__).resolve().parents[1] / "scripts/build-site.py"))["build"]
SITE = BUILD.__globals__


class Site(unittest.TestCase):
    def test_guide(self):
        files = BUILD()
        self.assertEqual(len(files), 18)
        self.assertIn("Only claims 1 and 5 get proofs", files["localnet.html"])
        self.assertIn("The node runs older development rules", files["status.html"])
        self.assertIn("NOT CHECKED", files["audit.html"])
        self.assertIn("theorem allClaims", files["proof.html"])
        self.assertIn("noctium_contract Token", files["index.html"])
        self.assertNotIn('class="sh"', files["index.html"])
        self.assertNotIn("trusted builder", files["README.html"])
        self.assertIn("undisclosed private", files["errors.html"])
        for name, html in files.items():
            if name == "404.html":
                self.assertIn('href="https://awjreynolds.github.io/noctium/"', html)
                self.assertNotRegex(html, r"<script|<link|<img")
            elif name.endswith(".html"):
                self.assertIn("Research preview · Local net only · No audit", html)
                self.assertNotRegex(html.replace(SITE["SOURCE"], ""), r"<script|https?://")

    def check_page_fault(self, fault, message):
        pages, commands = SITE["sources"]()
        pages["testing"] += "\n\n" + fault
        with patch.dict(SITE, sources=lambda: (pages, commands)):
            with self.assertRaisesRegex(ValueError, message):
                BUILD()

    def test_unmapped_prose(self):
        self.check_page_fault("Noctium supports every ledger operation.", "claim without reviewed row")

    def test_claim_without_row(self):
        rows = SITE["register"]()
        del rows["C-ADT-MAP-INSERT"]
        with patch.dict(SITE, register=lambda: rows):
            with self.assertRaisesRegex(ValueError, "claim without row .*C-ADT-MAP-INSERT"):
                BUILD()

    def test_open_row(self):
        rows = SITE["register"]()
        rows["C-ADT-MAP-INSERT"]["noctiumStatus"] = "open"
        with patch.dict(SITE, register=lambda: rows):
            with self.assertRaisesRegex(ValueError, "open row shown as working .*C-ADT-MAP-INSERT"):
                BUILD()

    def test_unknown_command(self):
        self.check_page_fault("```sh\nnoctium publish Faucet\n```", "untested command .*noctium publish")

    def test_command_added_inside_walkthrough(self):
        pages, commands = SITE["sources"]()
        pages["testing"] = pages["testing"].replace("noctium test\n", "noctium publish\n", 1)
        commands.add("noctium publish")
        with patch.dict(SITE, sources=lambda: (pages, commands)):
            with self.assertRaisesRegex(ValueError, "untested command change on testing"):
                BUILD()

    def test_inline_command(self):
        self.check_page_fault("Run `noctium publish Faucet`.", "untested command .*noctium publish")

    def test_root_relative(self):
        self.check_page_fault("[Next](/first.html)", "root-relative link .*first.html")

    def test_install_notice_before_commands(self):
        pages, commands = SITE["sources"]()
        pages["README"] = pages["README"].replace(SITE["NOTICE"], "") + "\n\n" + SITE["NOTICE"]
        with patch.dict(SITE, sources=lambda: (pages, commands)):
            with self.assertRaisesRegex(ValueError, "missing no-download notice before code on README"):
                BUILD()

    def test_home_claim(self):
        pages, commands = SITE["sources"]()
        pages["index"] += "\n\nNoctium supports every ledger operation."
        with patch.dict(SITE, sources=lambda: (pages, commands)):
            with self.assertRaisesRegex(ValueError, "claim without reviewed row on index.html"):
                BUILD()

    def test_dead_link(self):
        self.check_page_fault("[Next](first.md#missing)", "dead link .*first.html#missing")

    def test_banned_word(self):
        self.check_page_fault("This compiler is **audited**.", "banned wording .*audited")


if __name__ == "__main__":
    unittest.main()
