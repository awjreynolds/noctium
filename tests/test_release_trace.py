"""The check of the release's live record refuses each wrong record for its own reason."""
import copy
import re
import runpy
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from record_faults import refuse_every_change
from test_stop_trace import at, copied_over, leaves, put, refusal, replaced_everywhere

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
TRACE = runpy.run_path(str(ROOT / "scripts/proofs/release-trace.py"))
build, compare, read = (TRACE[name] for name in ("build", "compare", "read"))
FACTS, KEPT = TRACE["repository"](ROOT), read(ROOT / TRACE["TRACE"])
OTHER = "9" * 64
FREE_VALUES = (
    r"live\.manifestSha256|live\.commit|commit|"
    r"live\.runs\.(AB|BA)\.(address|(deploy|calls\.[25])\.(block|transaction|readAtBlock))|"
    r"live\.runs\.(AB|BA)\.(deploy|calls\.[25])\.(height|readAtHeight)|"
    r"live\.runs\.(AB|BA)\.calls\.[25]\.rival\.absent(From|To)")


class Records(unittest.TestCase):
    def refuses(self, reason, *changes):
        changed = copy.deepcopy(KEPT)
        for place, value in changes:
            put(changed, place.split("."), value)
        self.assertRegex(refusal(compare, FACTS, changed) or "accepted", reason)

    def test_every_single_change_is_refused(self):
        only_the_run_gives_it = {
            ("changed", ("live", "runs", order, "calls", place, "rival", "absentTo"))
            for order in TRACE["ORDERS"] for place in TRACE["ACCEPTED"]}
        refuse_every_change(self, KEPT, lambda changed: compare(FACTS, changed),
                            only_the_run_gives_it)

    def test_a_value_that_is_changed_everywhere_is_refused_or_named(self):
        for found, changed in replaced_everywhere(KEPT):
            if refusal(compare, FACTS, changed) is None:
                names = {".".join(map(str, place)) for place in found}
                unknown = {name for name in names if not re.fullmatch(FREE_VALUES, name)}
                self.assertEqual(unknown, set())

    def test_no_entry_of_the_run_takes_the_value_of_another(self):
        chosen = [place for place in leaves(KEPT) if place[0] == "live"]
        accepted = [(place, source) for place, source, changed in copied_over(KEPT, chosen)
                    if refusal(compare, FACTS, changed) is None]
        self.assertEqual(accepted, [])

    def test_a_release_after_one_code_is_refused(self):
        released = at(KEPT, "live.runs.AB.calls.5.stateSha256".split("."))
        self.refuses("run AB with A code approved: another state than the rules give",
                     ("live.runs.AB.calls.2.stateSha256", released),
                     ("live.runs.AB.calls.2.rival.stateSha256", released))

    def test_a_late_call_that_changed_the_state_is_refused(self):
        self.refuses("run BA with B code approved: the late call changed the state",
                     ("live.runs.BA.calls.2.rival.stateSha256",
                      at(KEPT, "live.runs.BA.calls.5.stateSha256".split("."))))

    def test_exchanged_fingerprints_are_refused(self):
        changed = copy.deepcopy(KEPT)
        prints = changed["live"]["fingerprints"]
        prints["A"], prints["B"] = prints["B"], prints["A"]
        self.assertEqual(refusal(compare, FACTS, changed),
                         "release trace: the expected key or first state is another one")

    def test_a_state_is_read_before_the_late_call_and_not_in_a_later_run(self):
        late = KEPT["live"]["runs"]["BA"]["calls"]["2"]
        self.refuses("AB code approved: the late call was sent before the state was read",
                     ("live.runs.AB.calls.5.readAtHeight", late["height"]),
                     ("live.runs.AB.calls.5.readAtBlock", late["block"]))
        after = KEPT["live"]["runs"]["AB"]["calls"]["2"]["rival"]["absentTo"] + 1
        self.refuses("A code approved: the late call was sent before the state was read",
                     ("live.runs.AB.calls.2.readAtHeight", after),
                     ("live.runs.AB.calls.2.readAtBlock", OTHER))

    def test_the_circuit_follows_the_definition_that_joins_its_parts(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        for name in ("proofs", "tests/fixtures/whole-call"):
            shutil.copytree(ROOT / name, root / name, ignore=shutil.ignore_patterns("[!CT]*"))
        self.assertEqual(TRACE["proved"](root), TRACE["proved"](ROOT))
        for name, old, new in (("CircuitBytes", "part0 ++ part1 ++", "part1 ++ part0 ++"),
                               ("CircuitBytes", " ++ part63", ""),
                               ("CircuitBytesFront", "[\n  123", "[\n  124")):
            with self.subTest(name=name, new=new):
                path = root / f"proofs/{name}.lean"
                text = path.read_text()
                self.assertIn(old, text)
                path.write_text(text.replace(old, new, 1))
                self.assertRegex(refusal(TRACE["proved"], root) or "accepted",
                                 f"proofs/{name}.lean holds another circuit")
                path.write_text(text)

    def test_each_link_has_its_own_reason(self):
        for reason, place, value in (
                ("another circuit", "circuitSha256", OTHER), ("another circuit", "circuitBytes", 1),
                ("another contract", "contractSha256", OTHER), ("another plan", "planSha256", OTHER),
                ("no published version", "node", f"{TRACE['NODE']}@sha256:{OTHER}"),
                ("expected key or first state", "expected.verifierSha256", OTHER),
                ("expected key or first state", "expected.stateSha256", OTHER),
                ("no code approved: another installed key", "runs.AB.deploy.verifierSha256", OTHER),
                ("no code approved: another state", "runs.BA.deploy.stateSha256", OTHER),
                ("AB code approved: another state", "runs.BA.calls.5.stateSha256", OTHER),
                ("a read before its block", "runs.AB.calls.2.readAtHeight", 1),
                ("not followed for 2 to 20 blocks", "runs.AB.calls.2.rival.absentTo", 1),
                ("not followed for 2 to 20 blocks", "runs.AB.calls.2.rival.absentTo", 40),
                ("sent before the state was read", "runs.AB.calls.2.rival.absentFrom", 1),
                ("the readback is not before the first call", "runs.AB.deploy.readAtHeight", 10**6),
                ("a height names two blocks", "runs.AB.deploy.readAtBlock", OTHER),
                ("a height names two blocks", "runs.BA.calls.5.block", OTHER),
                ("the calls overlap", "runs.AB.calls.2.rival.absentTo", 20),
                ("the two runs overlap", "runs.AB.calls.5.rival.absentTo", 30),
                ("refused has another text", "runs.AB.calls.3.refused", TRACE["BY_NODE"]),
                ("code has another text", "runs.AB.calls.1.code", "A")):
            with self.subTest(place=place, value=value):
                self.refuses(reason, (f"live.{place}", value))

    def test_the_other_ledger_of_the_node_is_said(self):
        self.assertIn("10.1.0.0-rc.0, not the target 10.1.0.0-rc.2", KEPT["meaning"][-1])
        facts = FACTS | {"nodes": {node: row | {"ledger": "10.1.0.0-rc.2"}
                                   for node, row in FACTS["nodes"].items()}}
        self.assertEqual(build(facts, KEPT["live"])["meaning"], [*TRACE["MEANING"]])
        self.assertIn("record.meaning", refusal(compare, facts, KEPT))


if __name__ == "__main__":
    unittest.main()
