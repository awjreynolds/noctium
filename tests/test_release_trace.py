"""The check of the release's live record refuses each wrong record for its own reason."""
import copy
from hashlib import sha256
import re
import runpy
from pathlib import Path
import unittest

from record_faults import refuse_every_change
from test_stop_trace import at, copied_over, leaves, put, refusal, replaced_everywhere

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
TRACE = runpy.run_path(str(ROOT / "scripts/proofs/release-trace.py"))
build, compare, read = (TRACE[name] for name in ("build", "compare", "read"))
FACTS = TRACE["repository"](ROOT)
OTHER = "9" * 64
FREE_VALUES = (
    r"live\.manifestSha256|live\.commit|commit|"
    r"live\.runs\.(AB|BA)\.(address|(deploy|calls\.[25])\.(block|transaction|readAtBlock))|"
    r"live\.runs\.(AB|BA)\.(deploy|calls\.[25])\.(height|readAtHeight)|"
    r"live\.runs\.(AB|BA)\.calls\.[25]\.rival\.absent(From|To)")


def named(text):
    return sha256(text.encode()).hexdigest()


def made_up():
    """Return a record of a run that never happened, in the form of a real one."""
    fixed, key = FACTS["fixed"], FACTS["key"]
    prints = {name: named(f"code {name}") for name in "AB"}
    verifier = TRACE["digest"](key)

    def entry(height, approved):
        return {"height": height, "block": named(f"block {height}"),
                "transaction": named(f"transaction {height}"), "readAtHeight": height,
                "readAtBlock": named(f"block {height}"), "verifierSha256": verifier,
                "stateSha256": TRACE["state"](key, prints, approved)}

    def run(order, start):
        one, two, rivals = TRACE["ORDERS"][order]
        calls = {str(place): {"code": code, "refused": TRACE["LOCAL"]} for place, code in enumerate(
            ("wrong", one, one, "wrong", two, one, two, "wrong"), start=1)}
        for place, code, rival, height, approved in zip(
                TRACE["ACCEPTED"], (one, two), rivals, (start + 4, start + 10), (one, "AB"), strict=True):
            found = entry(height, approved)
            calls[place] = {"code": code} | found | {"rival": {
                "code": rival, "refused": TRACE["BY_NODE"], "stateSha256": found["stateSha256"],
                "absentFrom": height, "absentTo": height + 2}}
        return {"address": named(order), "calls": calls,
                "deploy": entry(start, "") | {"refused": TRACE["refusals"]()}}

    [node] = [node for node, row in FACTS["nodes"].items() if row["ledger"] == "10.1.0.0-rc.0"]
    live = {"commit": "7" * 40, "node": node, "profile": TRACE["PROFILE"],
            "contractSha256": fixed["files"][TRACE["CONTRACT"]],
            "circuitSha256": fixed["circuit"]["sha256"], "circuitBytes": fixed["circuit"]["bytes"],
            "planSha256": fixed["files"][TRACE["PLAN_FILE"]], "manifestSha256": named("manifest"),
            "fingerprints": prints, "runs": {"AB": run("AB", 5), "BA": run("BA", 24)},
            "expected": {"verifierSha256": verifier, "stateSha256": TRACE["state"](key, prints, "")}}
    return build(FACTS, live)


class Records(unittest.TestCase):
    def setUp(self):
        self.records = [made_up()]
        if (ROOT / TRACE["TRACE"]).is_file():
            self.records.append(read(ROOT / TRACE["TRACE"]))

    def refuses(self, reason, *changes):
        for record in self.records:
            changed = copy.deepcopy(record)
            for place, value in changes:
                put(changed, place.split("."), value(changed) if callable(value) else value)
            self.assertRegex(refusal(compare, FACTS, changed) or "accepted", reason)

    def test_every_single_change_is_refused(self):
        for record in self.records:
            only_the_run_gives_it = {
                ("changed", ("live", "runs", order, "calls", place, "rival", "absentTo"))
                for order in TRACE["ORDERS"] for place in TRACE["ACCEPTED"]}
            refuse_every_change(self, record, lambda changed: compare(FACTS, changed),
                                only_the_run_gives_it)

    def test_a_value_that_is_changed_everywhere_is_refused_or_named(self):
        for record in self.records:
            for found, changed in replaced_everywhere(record):
                if refusal(compare, FACTS, changed) is None:
                    names = {".".join(map(str, place)) for place in found}
                    unknown = {name for name in names if not re.fullmatch(FREE_VALUES, name)}
                    self.assertEqual(unknown, set())

    def test_no_entry_of_the_run_takes_the_value_of_another(self):
        for record in self.records:
            chosen = [place for place in leaves(record) if place[0] == "live"]
            accepted = [(place, source) for place, source, changed in copied_over(record, chosen)
                        if refusal(compare, FACTS, changed) is None]
            self.assertEqual(accepted, [])

    def test_a_release_after_one_code_is_refused(self):
        end = "live.runs.AB.calls.5.stateSha256"

        def released(record):
            return at(record, end.split("."))

        self.refuses("run AB with A code approved: another state than the rules give",
                     ("live.runs.AB.calls.2.stateSha256", released),
                     ("live.runs.AB.calls.2.rival.stateSha256", released))

    def test_a_late_call_that_changed_the_state_is_refused(self):
        self.refuses("run BA with B code approved: the late call changed the state",
                     ("live.runs.BA.calls.2.rival.stateSha256",
                      lambda record: at(record, "live.runs.BA.calls.5.stateSha256".split("."))))

    def test_exchanged_fingerprints_are_refused(self):
        for record in self.records:
            changed = copy.deepcopy(record)
            prints = changed["live"]["fingerprints"]
            prints["A"], prints["B"] = prints["B"], prints["A"]
            self.assertEqual(refusal(compare, FACTS, changed),
                             "release trace: the expected key or first state is another one")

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
                ("sent before the first one landed", "runs.AB.calls.2.rival.absentFrom", 1),
                ("the readback is not before the first call", "runs.AB.deploy.readAtHeight", 10**6),
                ("a height names two blocks", "runs.AB.deploy.readAtBlock", OTHER),
                ("a height names two blocks", "runs.BA.calls.5.block", OTHER),
                ("the calls overlap", "runs.AB.calls.2.readAtHeight", 10**6),
                ("the two runs overlap", "runs.AB.calls.5.rival.absentTo", 30),
                ("refused has another text", "runs.AB.calls.3.refused", TRACE["BY_NODE"]),
                ("code has another text", "runs.AB.calls.1.code", "A")):
            with self.subTest(place=place, value=value):
                self.refuses(reason, (f"live.{place}", value))

    def test_the_other_ledger_of_the_node_is_said(self):
        for record in self.records:
            self.assertIn("10.1.0.0-rc.0, not the target 10.1.0.0-rc.2", record["meaning"][-1])
        facts = FACTS | {"nodes": {node: row | {"ledger": "10.1.0.0-rc.2"}
                                   for node, row in FACTS["nodes"].items()}}
        self.assertEqual(build(facts, self.records[0]["live"])["meaning"], [*TRACE["MEANING"]])
        self.assertIn("record.meaning", refusal(compare, facts, self.records[0]))


if __name__ == "__main__":
    unittest.main()
