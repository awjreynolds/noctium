"""Exercise the generated recovery driver without a browser or a ledger."""
import runpy
import subprocess
import unittest

import replay_browser_exchanged as audit

RUNS = runpy.run_path(str(audit.worker.ROOT / "tests/synthetic_scalar_runs.py"))


class ExchangeTests(unittest.TestCase):
    def test_replacement_requires_one_match(self):
        self.assertEqual(audit.replace_once(b"ab", b"a", b"c"), b"cb")
        for source in (b"b", b"aa"):
            with self.assertRaisesRegex(ValueError, "^invalid browser process schedule: replacement count$"):
                audit.replace_once(source, b"a", b"c")

    def test_recovery(self):
        original = (audit.HERE.parents[1] / "web/tests/transaction-replay.mjs").read_bytes()
        files = audit.assets(original)
        page = files["browser-process.html"]
        self.assertIn(b'marker.stage !== "durableExchanged"', page)
        self.assertNotIn(b'marker.stage !== "durableAccepted"', page)
        self.assertIn(b'start("./exchange-reader.js", recoveryResult', page)
        self.assertIn(b"return parkExchanged(runId,", files["accepted-writer.js"])
        reader = files["exchange-reader.js"].decode()
        recovery = reader[reader.index("async function recoverFollowup("):reader.index("async function checkFollowupWorker(")]
        hook = reader[reader.index("async function checkExchanged("):]
        hook = hook.replace("await recoverFollowup(", "await recoverFollowupForWriter(")
        cases = (audit.HERE / "exchange-cases.mjs").read_text()
        subprocess.run(["node", "--input-type=module"], input=recovery + hook + cases, text=True, check=True)

    def test_report(self):
        rows, start = RUNS["continuation"]("exchanged"), RUNS["start"]("exchanged")
        second = rows["secondCall"]
        before = {"finalizedHeight": second["height"], "finalizedHash": second["blockHash"]}
        retry = {"finalizedHeight": "13", "finalizedHash": "d" * 64}
        build, assets = {"buildSha256": {"archive": "a" * 64}, "toolVersions": {}}, {"exchange-reader.js": "b" * 64}
        report = audit.report(start, rows, before, retry, assets, build)
        self.assertEqual((report["buildSha256"], report["assetsSha256"]), (build["buildSha256"], assets))
        for heads in ((audit.accepted.head(second), retry), (before, before)):
            with (
                self.subTest(heads=heads),
                self.assertRaisesRegex(ValueError, "accepted head order$" if heads[1] == retry else "head regression$"),
            ):
                audit.report(start, rows, *heads, assets, build)


if __name__ == "__main__":
    unittest.main()
