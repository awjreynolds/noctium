import copy
import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
RECORD = runpy.run_path(str(ROOT / "scripts/proofs/record-mint-replays.py"))
JOIN, CHECKER, DUST, CASE = (RECORD[name] for name in ("JOIN", "CHECKER", "DUST", "CASE"))
RETAINED = CHECKER["load_report"](JOIN["RECORD"])


def inputs(record):
    encode = DUST["canonical_bytes"]
    case = encode(record["nonfunded"]).decode() + "\n"
    funded = ("build output\n" + RECORD["MARKERS"][0] + encode(record["dust"]).decode() + "\n"
              + RECORD["MARKERS"][1] + encode(record["funded"]).decode() + "\n")
    return case, funded


class RecordMintReplays(unittest.TestCase):
    def join(self, case, funded, validate=None):
        live = validate or Mock()
        with patch.dict(CASE, validate_funded_public=live), \
                patch.dict(CHECKER["CURRENT_FILE_SHA256"], {}, clear=True):
            return RECORD["join"](case, funded, None, RETAINED["sourceSha256"]), live

    def test_the_outputs_of_the_retained_run_give_its_record_and_pins(self):
        case, funded = inputs(RETAINED)
        (record, pins), live = self.join(case, funded)
        self.assertEqual(record, RETAINED)
        self.assertEqual(pins, {"source": JOIN["SOURCE_PIN"], "nonfunded": JOIN["NONFUNDED_PIN"],
                                "funded": JOIN["FUNDED_PIN"]})
        self.assertEqual(live.call_args.args[:2], (funded, RETAINED["nonfunded"]["revision"]))

    def test_replays_of_two_revisions_are_refused(self):
        changed = copy.deepcopy(RETAINED)
        changed["funded"]["compilerRevision"] = "0" * 40
        digest = DUST["ADAPTER"]["canonical_report_sha256"](changed["funded"])
        changed["funded"]["canonicalReportSha256"] = changed["dust"]["reportSha256"] = digest
        with self.assertRaisesRegex(ValueError, "different replay revisions"):
            self.join(*inputs(changed))

    def test_a_missing_dust_line_and_a_refused_live_report_stop_the_record(self):
        case, funded = inputs(RETAINED)
        with self.assertRaisesRegex(DUST["ReplayError"], "expected one funded report and one DUST observation"):
            self.join(case, "\n".join(line for line in funded.splitlines() if "DUST" not in line))
        refusal = Mock(side_effect=CASE["ReplayError"]("funded_public_mint_does_not_match_fresh_artifacts"))
        with self.assertRaisesRegex(ValueError, "does_not_match_fresh_artifacts"):
            self.join(case, funded, refusal)

    def test_a_refused_join_leaves_the_record(self):
        before = JOIN["RECORD"].read_bytes()
        with patch("sys.argv", ["record", "--case", __file__, "--funded", __file__, "--artifacts", "."]), \
                self.assertRaisesRegex(SystemExit, "mint replays not recorded"):
            RECORD["main"]()
        self.assertEqual(JOIN["RECORD"].read_bytes(), before)
        self.assertEqual(json.loads(before), RETAINED)


if __name__ == "__main__":
    unittest.main()
