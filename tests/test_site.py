import json
import re
import runpy
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

BUILD = runpy.run_path(str(Path(__file__).resolve().parents[1] / "scripts/build-site.py"))["build"]
SITE = BUILD.__globals__


class Site(unittest.TestCase):
    def test_reviewed_guide_sources(self):
        root = SITE["ROOT"]
        inventory = json.loads((root / "docs/compatibility/pending-evidence.json").read_text())
        reviewed = inventory["reviewed"]
        evidence = runpy.run_path(str(root / "scripts/pending_evidence.py"))
        waiting = evidence["uncertain"](reviewed, evidence["records"](root)[1], evidence["pending"](inventory["pending"]))
        evidence["check_pages"](root, SITE["guide"]()[0], waiting)
        for name in SITE["guide"]()[0]:
            with self.subTest(name):
                self.assertEqual(reviewed[name], SITE["fingerprint"]((root / name).read_bytes()))

    def test_signed_install_path(self):
        pages, _ = SITE["sources"]()
        for page in ("index", "start"):
            self.assertIn(SITE["NOTICE"], pages[page])
        start = pages["start"]
        self.assertIn("built for macOS 13.5 or later", start)
        self.assertNotIn("tested on macOS 13.5", start)
        self.assertLess(start.index("signature and digest checks"), start.index("bash install.sh"))
        self.assertIn('bash install.sh install . /path/to/noctium-release.pub "$HOME/noctium-macos-arm64"', start)
        for command in SITE["TEST"]["PARAMETER_COMMANDS"]:
            self.assertIn(command, start)
        self.assertIn("Midnight’s server sees your IP address and requested path", start)
        self.assertIn("NOCTIUM_OFFLINE=1 noctium prove-one build/noctium", pages["owner"])
        self.assertIn('export PATH="$HOME/noctium-macos-arm64/bin:$PATH"', start)

    def test_counts_refuse_any_pending_accepted_evidence(self):
        rows = [{"id": str(i), "status": "needs evidence"} for i in range(220)]
        rows[0]["status"] = "paused"
        rows[1].update(status="accepted", evidence=["citation"], result={"record": "receipt"})
        reviewed = dict.fromkeys(("citation", "receipt", "docs/compatibility/native-220-replay.json"), "a" * 64)
        self.assertEqual(SITE["qualified_counts"](rows, reviewed, {}), {"accepted": 1, "paused": 1, "open": 218})
        for path in ("citation", "receipt", "docs/compatibility/native-220.json", "docs/compatibility/native-220-replay.json"):
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "needs evidence from R12"):
                SITE["qualified_counts"](rows, reviewed, {path: {"step": "R12"}})
        for path in reviewed:
            with self.subTest(unlisted=path), self.assertRaisesRegex(ValueError, "does not list as reviewed"):
                SITE["qualified_counts"](rows, {k: v for k, v in reviewed.items() if k != path}, {})
        rows[1]["id"] = rows[0]["id"]
        with self.assertRaisesRegex(ValueError, "review native evidence counts"):
            SITE["qualified_counts"](rows, reviewed, {})

    def test_recorded_counts_must_match_the_register(self):
        with tempfile.TemporaryDirectory() as folder:
            site = Path(folder) / "site"
            shutil.copytree(SITE["SITE"], site)
            counts = SITE["native_counts"]()
            (site / "native-counts.json").write_text(json.dumps({**counts, "accepted": counts["accepted"] + 1},
                                                               indent=2, sort_keys=True) + "\n")
            with patch.dict(SITE, SITE=site), self.assertRaisesRegex(ValueError, "site counts differ"):
                BUILD()

    def test_177_only_in_the_reviewed_current_sentence(self):
        with patch.dict(SITE, native_counts=lambda: {"accepted": 177, "open": 42, "paused": 1}):
            pages = SITE["render"]()
            for name in ("roadmap/index.html", "roadmap/index.md.txt"):
                self.assertNotRegex(re.sub("<[^>]+>", "", pages[name]), r"\d+ of \[?220")
            for name in ("index.html", "guarantees/index.html"):
                page = pages[name]
                self.assertIn("177 of 220", page)
                self.assertNotIn("accepted evidence for the current code", page)
                self.assertNotIn("failed tests", page)
                for target, bad in ((name, page.replace("177 of 220", "177 of 2200 unrelated items")),
                                    (name, page + page), (name, page + " 177 rows."), ("guide/index.html", page)):
                    with self.subTest(name=name, target=target), self.assertRaisesRegex(ValueError, "stale evidence count"):
                        SITE["check_wording"](target, bad)

    def test_disclosure_and_proof_claims_name_their_scope(self):
        pages, _ = SITE["sources"]()
        for name in ("index", "guarantees"):
            with self.subTest(name):
                self.assertRegex(pages[name], r"private values? (in an|through each) output expression")
                self.assertIn("An assertion can still reveal something about a private value", pages[name])
                self.assertNotRegex(pages[name], r"public output that depends on")
        hero = pages["index"].split("</section>", 1)[0]
        self.assertIn("exactly that rule, under its stated assumptions", hero)
        self.assertNotIn("every successful call", hero)

    def test_guide(self):
        files = BUILD()
        text = {name: re.sub("<[^>]+>", "", html) for name, html in files.items() if name.endswith(".html")}
        self.assertEqual(len(text), len(SITE["PAGES"]) + 1)
        self.assertIn("Only claims 1 and 5 get proofs", text["localnet/index.html"])
        self.assertIn("The node runs older development rules", text["localnet/index.html"])
        self.assertIn("history of claim calls from the initial state", text["audit/index.html"])
        self.assertIn("NOT CHECKED", text["audit/index.html"])
        self.assertIn("theorem allClaims", text["proof/index.html"])
        self.assertIn("import Noctium.Verification.Payout", text["proof/index.html"])
        self.assertIn("expected refusal:", text["localnet/index.html"])
        self.assertIn("noctium_circuit boundedRelation", text["index.html"])
        self.assertIn('<img src="../assets/compiler.svg"', files["how-it-works/index.html"])
        for name in ("how-it-works/index.html", "guarantees/index.html"):
            self.assertIn("noctium compile does not run this check. noctium test runs it.", text[name])
        self.assertIn("One row is one requirement for a contract or its host", text["guarantees/index.html"])
        for name in ("index.html", "guarantees/index.html"):
            self.assertIn(f"{SITE['native_counts']()['accepted']} of 220", text[name])
            phrase = ("count today." if SITE["native_counts"]()["accepted"] else "count today,") if name == "index.html" else "rows count today."
            self.assertIn(f"of 220 {phrase}", text[name])
        self.assertNotIn("Capability rows", text["index.html"])
        for key in SITE["claims"]("index", SITE["register"]()):
            self.assertNotIn(key, text["index.html"])
            self.assertIn(f'id="{key}"', files["guarantees/index.html"])
        self.assertNotIn('class="sh"', files["index.html"])
        self.assertNotIn("trusted builder", text["start/index.html"])
        self.assertIn("undisclosed private", text["errors/index.html"])
        self.assertIn("member balances[to] as known", text["errors/index.html"])
        self.assertIn("persistentHash32 expects Bytes32, found UInt 32.", text["errors/index.html"])
        self.assertIn("leanprover.lean4", text["errors/index.html"])
        for name, visible in text.items():
            if name == "404.html":
                self.assertIn('href="https://awjreynolds.github.io/noctium/"', files[name])
                self.assertNotRegex(files[name], r"<script|<link|<img")
            else:
                self.assertIn("Research preview · Local net only · No audit", visible)
                self.assertNotIn("http", files[name].replace(SITE["SOURCE"], ""))
                if name != "index.html":
                    self.assertIn(f"]({SITE['BASE']}{name[:-10]}index.md.txt)", files["llms.txt"])

    def check_page_fault(self, fault, message, page="testing"):
        pages, commands = SITE["sources"]()
        pages[page] += "\n\n" + fault
        with patch.dict(SITE, sources=lambda counts: (pages, commands)):
            with self.assertRaisesRegex(ValueError, message):
                BUILD()

    def check_file_fault(self, name, change, message):
        original = SITE["assets"]()
        with patch.dict(SITE, assets=lambda: {**original, name: change(original[name])}):
            with self.assertRaisesRegex(ValueError, message):
                BUILD()

    def check_layout_fault(self, old, new, message):
        with tempfile.TemporaryDirectory() as folder:
            site = Path(folder) / "site"
            shutil.copytree(SITE["SITE"], site)
            layout = (site / "layout.html").read_text()
            self.assertEqual(layout.count(old), 1)
            (site / "layout.html").write_text(layout.replace(old, new))
            with patch.dict(SITE, SITE=site):
                with self.assertRaisesRegex(ValueError, message):
                    BUILD()

    def test_unmapped_prose(self):
        self.check_page_fault("Noctium supports every ledger operation.", "claim without reviewed row")

    def test_every_changed_page_names_its_source_and_its_digest(self):
        pages, commands = SITE["sources"]()
        for name in ("first", "how-it-works"):
            pages[name] += "\n\nOne more sentence.\n"
        with patch.dict(SITE, sources=lambda counts: (pages, commands)):
            with self.assertRaisesRegex(ValueError, "claim without reviewed row on first/index.html") as caught:
                BUILD()
        text = str(caught.exception)
        self.assertRegex(text, r'how-it-works/index.html. Read the change of docs/compiler.md and run its '
                               r'changed commands, then write "how-it-works/index.html": "[0-9a-f]{64}" in site/reviewed.json')
        self.assertEqual(len(text.splitlines()), 2)

    def test_text_that_only_the_markdown_version_shows(self):
        pages, commands = SITE["sources"]()
        plain = SITE["render"]()
        pages["clients"] += "\n\n[unused]: https://example.invalid/claim\n"
        with patch.dict(SITE, sources=lambda counts: (pages, commands)):
            changed = SITE["render"]()
            shown = [re.sub(r"\?v=\w+", "", files["clients/index.html"]) for files in (changed, plain)]
            self.assertEqual(*shown)
            with self.assertRaisesRegex(ValueError, "claim without reviewed row on clients/index.html"):
                BUILD()

    def test_each_page_has_one_digest(self):
        record = json.loads((SITE["SITE"] / "reviewed.json").read_text())
        self.assertEqual([name for name in record if name.endswith((".sh", ".md.txt"))], [])
        self.assertEqual({name for name in SITE["render"]() if name.endswith(".html")},
                         {name for name in record if name.endswith(".html")})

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

    def test_compiler_command_outside_the_workflow(self):
        self.check_page_fault("```sh\nbash scripts/check-lean.sh\n```", "untested command on how-it-works",
                              "how-it-works")

    def test_missing_picture(self):
        with patch.dict(SITE, PICTURES=()):
            with self.assertRaisesRegex(ValueError, "dead (?:source )?link on how-it-works|unreviewed|without reviewed"):
                BUILD()

    def test_command_added_inside_walkthrough(self):
        pages, commands = SITE["sources"]()
        pages["testing"] = pages["testing"].replace("noctium test\n", "noctium publish\n", 1)
        commands.add("noctium publish")
        with patch.dict(SITE, sources=lambda counts: (pages, commands)):
            with self.assertRaisesRegex(ValueError, "claim without reviewed row on testing"):
                BUILD()

    def test_inline_command(self):
        self.check_page_fault("Run `noctium publish Faucet`.", "untested command .*noctium publish")

    def test_root_relative(self):
        self.check_page_fault("[Next](/first.html)", "root-relative link .*first.html")

    def test_install_notice_before_commands(self):
        pages, commands = SITE["sources"]()
        for name in ("start", "index"):
            changed = {**pages, name: pages[name].replace(SITE["NOTICE"], "") + "\n\n" + SITE["NOTICE"]}
            with self.subTest(name), patch.dict(SITE, sources=lambda counts, changed=changed: (changed, commands)):
                with self.assertRaisesRegex(ValueError, f"missing no-release notice before code on {name}"):
                    BUILD()

    def test_home_claim(self):
        self.check_page_fault("<p>Noctium supports every ledger operation.</p>",
                              "claim without reviewed row on index.html", "index")

    def test_dead_link(self):
        self.check_page_fault("[Next](first.md#missing)", "dead link .*first/#missing")
        self.check_page_fault("[Next](absent.md)", "dead link .*absent.md")

    def test_dead_source_link(self):
        for href in ("../../examples/BoundedScalars.lean#missing", "../review/README.md#missing"):
            self.check_page_fault(f"[Source]({href})", "dead source link .*missing")
        for path in ("blob/main/examples/Absent.lean", "issues/1"):
            self.check_page_fault(f"[Source]({SITE['SOURCE']}/{path})", "dead source link .*" + path)

    def test_old_evidence_count(self):
        self.check_page_fault("177 rows have current evidence.", "stale evidence count")

    def test_banned_word(self):
        self.check_page_fault("This compiler is **audited**.", "banned wording .*audited")

    def test_outdated_version(self):
        for text in ("ZKIR 3.2.1", "Ledger 9", "Compact 0.36.1", "a512693f7eab0ebe29754322b93d6e1ead671c50"):
            with self.subTest(text):
                self.check_page_fault(f"Built for {text}.", "outdated version or pin on testing")

    def test_paused_host(self):
        for text in ("Use the Swift client.", "## Kotlin", "Link the C/C++ library."):
            with self.subTest(text):
                self.check_page_fault(text, "paused host shown as active on clients", "clients")

    def test_audit_claim(self):
        for text in ("Noctium audits your contract.", "We carefully audit each call.", "Noctium certifies it."):
            with self.subTest(text):
                self.check_page_fault(text, "audit claim on audit", "audit")

    def test_published_address(self):
        for page in SITE["OLD_PAGES"]:
            self.assertIn(page, SITE["PAGES"])
        original = SITE["assets"]()
        del original["assets/mark.svg"]
        with patch.dict(SITE, assets=lambda: original):
            with self.assertRaisesRegex(ValueError, "missing published address: assets/mark.svg"):
                BUILD()
        kept = {key: value for key, value in SITE["PAGES"].items() if key != "clients"}
        with patch.dict(SITE, PAGES=kept):
            with self.assertRaisesRegex(ValueError, "missing published address: clients/index.html"):
                BUILD()

    def test_guide_page_left_out(self):
        kept = {key: value for key, value in SITE["PAGES"].items() if key != "calls"}
        with patch.dict(SITE, PAGES=kept):
            with self.assertRaisesRegex(ValueError, "guide page without a site page: docs/guide/calls.md"):
                BUILD()

    def test_script_limits(self):
        self.check_page_fault('<script src="https://example.org/a.js"></script>', "unexpected script|dead source",
                              "index")
        self.check_page_fault("<script>track()</script>", "unexpected script on index", "index")
        self.check_page_fault('<p onclick="track()">Read</p>', "unexpected script on index", "index")
        self.check_page_fault("<p hidden>Read this</p>", "text needs a script on index", "index")
        self.check_layout_fault("<script defer", "<script", "missing site script")

    def test_network_and_tracking(self):
        for name, code in (("site.js", "fetch('count')"), ("site.js", "localStorage.visits = 1"),
                           ("main.css", "@import 'fonts.css';"), ("main.css", "a{background:url(https://a.org/x)}")):
            with self.subTest(code):
                self.check_file_fault(f"assets/{name}", lambda text, code=code: text + code,
                                      f"network or tracking code in assets/{name}")
        self.check_file_fault("assets/main.css", lambda text: text + "a{background:url(gone.png)}",
                              "missing asset in assets/main.css: gone.png")

    def test_style_comment(self):
        self.check_file_fault("assets/main.css", lambda text: text + "/* later */", "comment in assets/main.css")

    def test_unreviewed_asset(self):
        self.check_file_fault("assets/glass-n.jpg", lambda data: data + b"0", "unreviewed file: assets/glass-n.jpg")

    def test_weight(self):
        self.check_file_fault("assets/glass-n.jpg", lambda data: data * 3, "heavy home page")
        self.check_page_fault("word " * 13000, "heavy page: testing/index.html")


class SiteCountReview(unittest.TestCase):
    def setUp(self):
        import sys
        with patch.object(sys, "path", [str(SITE["ROOT"] / "scripts"), *sys.path]):
            import review_site_counts
        self.review = review_site_counts
        self.enterContext(patch.object(self.review.evidence, "check"))
        self.enterContext(patch.dict(self.review.os.environ, NOCTIUM_REFRESH_SESSION="test",
                                     NOCTIUM_WAIT_FOR_SITE_REVIEW="0"))
        self.work = Path(self.enterContext(tempfile.TemporaryDirectory()))

    def test_sentence_changes_need_review_on_each_count_page(self):
        pages = SITE["render"]()
        for name in ("index.html", "guarantees/index.html", "guarantees/index.md.txt"):
            changed = pages | {name: pages[name] + "An extra sentence."}
            with self.subTest(name), patch.dict(self.review.SITE, render=lambda *args: changed), \
                    self.assertRaisesRegex(ValueError, "unreviewed site change"):
                self.review.main(self.work)

    def test_count_change_shows_the_reader_each_page(self):
        old = json.loads((SITE["SITE"] / "native-counts.json").read_bytes())
        new = dict(old, accepted=old["accepted"] + 1, open=old["open"] - 1)
        with patch.dict(self.review.SITE, native_counts=lambda: new):
            self.assertEqual(self.review.main(self.work), 78)
        diff = (self.work / "review-pins/proposed.patch").read_text()
        for name in ("index.html", "guarantees/index.html", "guarantees/index.md.txt"):
            section = diff.split("+++ b/" + name + "\n")[-1].split("--- a/")[0]
            self.assertIn("+++ b/" + name + "\n", diff)
            self.assertIn(f'{old["accepted"]} of 220', section)
            self.assertIn(f'{new["accepted"]} of 220', section)


if __name__ == "__main__":
    unittest.main()
