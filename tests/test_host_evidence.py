import copy
import json
from pathlib import Path
import runpy
import unittest
import tempfile
import shutil

from record_faults import refuse_every_change

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
M = runpy.run_path(str(ROOT / "scripts/check-host-evidence.py"))
TABLE = json.loads((ROOT / M["TABLE"]).read_text())


class HostEvidenceTests(unittest.TestCase):
    def changed(self, words, change):
        table = copy.deepcopy(TABLE)
        change(table["rows"])
        with self.assertRaisesRegex(ValueError, words):
            M["check"](ROOT, table)

    def test_accept(self):
        self.assertEqual(M["check"](ROOT), 48)

    def test_missing_record(self):
        self.changed("unknown or repeated row", lambda rows: rows[0].update(record=""))

    def test_missing_record_file(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in (M["STATES"], M["MANIFEST"], M["REBUILD"]):
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / name, root / name)
            with self.assertRaisesRegex(FileNotFoundError, "host-conformance/rust.json"):
                M["check"](root, TABLE)

    def test_unknown_field(self):
        self.changed("field mapping", lambda rows: rows[3].update(fields={"not.a.field": "0" * 64}))

    def test_changed_digest(self):
        self.changed("record/reference build changed", lambda rows: rows[3]["build"].update(bundle="0" * 64))

    def test_current_with_older_digest(self):
        self.changed("incorrect verdict", lambda rows: rows[3].update(verdict="current"))

    def test_missing_host(self):
        self.changed("missing host, demand or record", lambda rows: rows.__setitem__(slice(None), [r for r in rows if r["host"] != "chrome"]))

    def test_paused_host(self):
        self.changed("unknown or repeated row", lambda rows: rows[0].update(host="swift"))

    def test_repeat(self):
        self.changed("unknown or repeated row", lambda rows: rows.append(copy.deepcopy(rows[0])))

    def test_no_result_is_not_pass(self):
        self.changed("incorrect verdict", lambda rows: rows[0].update(verdict="current"))

    def test_missing_demand(self):
        self.changed("missing host, demand or record", lambda rows: rows.pop())

    def test_changed_evidence(self):
        self.changed("changed field statement.callbacks", lambda rows: rows[3]["fields"].update({"statement.callbacks": "0" * 64}))

    def test_remove_evidence(self):
        self.changed("field mapping", lambda rows: rows[3].update(fields={}, verdict="no result"))

    def test_empty(self):
        self.changed("missing host, demand or record", lambda rows: rows.clear())

    def test_every_change_of_a_row_is_refused(self):
        rows = TABLE["rows"]
        kinds = {}
        for index, row in enumerate(rows):
            kinds.setdefault((row["host"], row["record"], bool(row["fields"])), index)
        self.assertEqual(len(kinds), 8)
        for index in kinds.values():
            with self.subTest(row=index):
                refuse_every_change(
                    self, rows[index],
                    lambda row: M["check"](ROOT, {**TABLE, "rows": [*rows[:index], row, *rows[index + 1:]]}),
                    free={("changed", ("reason",)), ("changed", ("replay",))})

    def test_each_replay_names_a_script_that_exists(self):
        for replay in {row["replay"] for row in TABLE["rows"]}:
            with self.subTest(replay=replay):
                self.assertTrue((ROOT / replay.split()[2]).is_file())

    def test_current_needs_every_digest_and_a_finished_rebuild(self):
        build = {"bundle": "b", "circuit": "c", "key": "k", "source": "s",
                 "referenceBundle": "b", "referenceCircuit": "c", "referenceKey": "k"}
        self.assertEqual(M["verdict"](build, True, lambda: "s"), "current")
        self.assertEqual(M["verdict"](build, True, lambda: "t"), "older build")
        self.assertEqual(M["verdict"](build, False, lambda: "s"), "older build")
        self.assertEqual(M["verdict"]({**build, "source": None}, True, lambda: None), "older build")
        for name in ("circuit", "key"):
            self.assertEqual(M["verdict"]({**build, name: "x"}, True, lambda: "s"), "older build")
        self.assertEqual(M["verdict"]({**build, "bundle": "x"}, True, lambda: "s"),
                         "same circuit and key, older bundle")


if __name__ == "__main__":
    unittest.main()
