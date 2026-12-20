"""Exercise the generated recovery driver independently of the retained digest."""
import json
import subprocess
import unittest

import replay_browser_exchanged as audit


class ExchangeTests(unittest.TestCase):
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
        raw = audit.RECORD.read_bytes()
        data = audit.review(raw, audit.PIN)
        for key, value in (("parentSdkSha256", audit.worker.PARENT), ("before", "extra"),
                           ("privateRevisionBeforeKill", "r1"), ("freshPrivateExchangesDuringRecovery", 1),
                           ("cachedPrivateExchangesDuringRecovery", 0), ("assetsSha256", {}),
                           ("acceptedHead", audit.accepted.head(data["receipts"]["secondCall"])),
                           ("terminalHead", data["acceptedHead"]), ("releaseApproved", True)):
            changed = (json.dumps({**data, key: value}, sort_keys=True) + "\n").encode()
            with self.subTest(key=key), self.assertRaises(ValueError):
                audit.review(changed, audit.worker.sha(changed))
