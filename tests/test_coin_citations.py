import json
from pathlib import Path
import re
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from localnet10 import coin_citations as coins


class CoinCitationTests(unittest.TestCase):
    def test_driver_counts_every_verified_reference(self):
        driver = (ROOT / "scripts/evidence-steps.sh").read_text()
        pattern, = re.findall(r'measure "([^"]+)" python3 -B scripts/localnet10/coin_citations.py', driver)
        self.assertEqual(len(coins.COIN_ROWS), 20)
        self.assertEqual(len(coins.REQUIRED_ROWS), 18)
        self.assertRegex(coins.summary(), pattern)
        for wrong in ("19 Compact and 18", "20 Compact and 17", "20 Compact and 180"):
            self.assertNotRegex(f"Verified {wrong} native coin citations", pattern)

    def test_exact_native_ids(self):
        text = (ROOT / "docs/compatibility/native-220.json").read_text()
        expected = coins.REQUIRED_ROWS
        result = coins.citations(text, "rows", "evidence", expected)
        rows = json.loads(result)["rows"]
        cited = [row for row in rows if coins.RECORD in row["evidence"]]
        self.assertEqual({row["id"] for row in cited}, set(expected))
        for key in (None, "substitute"):
            data = json.loads(result)
            row = next(row for row in data["rows"] if row["id"] == "C-STDLIB-CREATEZSWAPINPUT")
            if key is None:
                row["evidence"].remove(coins.RECORD)
            else:
                row["id"] = key
            with self.assertRaisesRegex(ValueError, "coin citation inventory differs"):
                coins.citations(json.dumps(data), "rows", "evidence", expected)


if __name__ == "__main__":
    unittest.main()
