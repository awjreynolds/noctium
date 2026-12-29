import copy
from functools import reduce
import json
from pathlib import Path
import re
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
TRACE = runpy.run_path(str(ROOT / "scripts/proofs/stop-trace.py"))
build, check, digest = TRACE["build"], TRACE["check"], TRACE["digest"]
PROOF, VERIFIER, SIGNED = TRACE["PROOF"], TRACE["VERIFIER"], TRACE["LITERAL"]["SIGNED"]
HOSTILE_TEST = "tests/EitherKey/Hostile.lean"
COPIED = (*TRACE["FILES"], HOSTILE_TEST, "midnight-releases.json",
          f"profiles/{TRACE['PROFILE']}-target.json")
NOT_COMPARED = re.compile(
    r"live\.(planSha256|manifestSha256|stops\.(B\.stop\.readAtHeight|.\.(address|(deploy|stop)\."
    r"(block|transaction|readAtBlock))))")
CLAIM = f"""# A synthetic claim
One exact file: `EitherKey.stop.zkir`, 13,698 bytes, SHA-256 {SIGNED}, for a test.
- 5,329 changed values for this contract were tried.
## What you trust
The model. The hash of Midnight.
## What is not promised
- A lost code cannot be replaced.
"""


def readback(height, state):
    return {"height": height, "block": "c" * 64, "transaction": "d" * 64, "readAtHeight": height + 1,
            "readAtBlock": "e" * 64, "stateSha256": state * 64, "verifierSha256": VERIFIER}


def given_live(commit, node, form=TRACE["STOP"]):
    return {"commit": commit, "node": node, "profile": TRACE["PROFILE"],
            "contractSha256": digest((ROOT / TRACE["CONTRACT"]).read_bytes()), "circuitSha256": SIGNED,
            "circuitBytes": 13698, "planSha256": "1" * 64, "manifestSha256": "2" * 64,
            "expected": {"verifierSha256": VERIFIER, "stateSha256": "a" * 64},
            "stops": {code: {"address": address * 64, "secondStop": form["secondStop"],
                             "deploy": readback(height, "a") | {"refused": form["deploy"]["refused"]},
                             "stop": readback(height + 4, "b")}
                      for code, address, height in (("A", "3", 5), ("B", "4", 15))}}


def faults(value):
    """Yield every value with one entry or one leaf changed, removed or added."""
    items = value.items() if isinstance(value, dict) else enumerate(value) if isinstance(
        value, list) else ()
    for key, item in items:
        smaller = copy.copy(value)
        del smaller[key]
        yield f"{key} removed", smaller
        for place, changed in faults(item):
            other = copy.copy(value)
            other[key] = changed
            yield f"{key}.{place}", other
    if isinstance(value, dict):
        yield "added", value | {"added": True}
    elif isinstance(value, list):
        yield "added", [*value, value[0] if value else True]
    elif isinstance(value, str) and re.fullmatch("[0-9a-f]{40,}", value):
        yield "changed", ("e" if value[0] != "e" else "d") + value[1:]
    else:
        yield "changed", value + 1000 if type(value) is int else f"{value}, changed"


class KeptRecord(unittest.TestCase):
    def test_passes(self):
        self.assertIn("planSha256", check(ROOT, TRACE["read"](ROOT, TRACE["TRACE"]))[0])


class StopTrace(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        for name in COPIED:
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, self.root / name)
        self.commit = self.save()
        self.kernel = {"commit": self.commit, "theorem": "EitherKeyProof.rules",
                       "axioms": "Classical.choice Quot.sound propext"}
        self.hostile = {"commit": self.commit, "circuitSha256": SIGNED, "changedCases": 5329,
                        "testFiles": {HOSTILE_TEST: digest((ROOT / HOSTILE_TEST).read_bytes())},
                        "differences": 0}
        self.records()
        [images] = [row["images"] for row in TRACE["read"](ROOT, "midnight-releases.json")["releases"]
                    if row["name"] == "node"]
        self.live = given_live(self.commit, "@".join(next(iter(images.items()))))
        self.enterContext(mock.patch.dict(build.__globals__, {"CLAIM": digest(CLAIM.encode())}))
        self.trace = build(self.root, self.live, CLAIM)

    def save(self):
        for words in ("init --quiet", "add .", "-c user.name=t -c user.email=t@localhost commit "
                      "--quiet --no-verify -m state", "rev-parse HEAD"):
            done = subprocess.run(["git", "-C", str(self.root), *words.split()], check=True,
                                  text=True, capture_output=True)
        return done.stdout.strip()

    def records(self):
        (self.root / "docs/development").mkdir(parents=True, exist_ok=True)
        for name, record in ((TRACE["KERNEL"], self.kernel), (TRACE["HOSTILE"], self.hostile)):
            (self.root / name).write_text(json.dumps(record))

    def refuses(self, reason, trace=None):
        with self.assertRaisesRegex(SystemExit, "stop trace: .*" + reason):
            check(self.root, trace or self.trace)

    def edit(self, name, old, new):
        path = self.root / name
        self.assertIn(old, path.read_text())
        path.write_text(path.read_text().replace(old, new, 1))

    def test_accepts_the_record_and_names_what_it_did_not_check(self):
        self.assertEqual(check(self.root, self.trace), list(TRACE["UNCHECKED"]))
        self.assertEqual(self.trace["assumptions"], [
            "The model.", "The hash of Midnight.", "A lost code cannot be replaced."])
        self.assertEqual([self.trace[key]["ledger"] for key in ("node", "target")],
                         ["10.1.0.0-rc.0", "10.1.0.0-rc.2"])

    def test_every_other_change_of_the_record_is_refused(self):
        accepted = set()
        for place, changed in faults(self.trace):
            try:
                check(self.root, changed)
            except SystemExit as reason:
                self.assertRegex(str(reason), "^stop trace: ")
            else:
                accepted.add(place.removesuffix(".changed"))
        self.assertGreater(len(accepted), 10)
        self.assertEqual([place for place in accepted if not NOT_COMPARED.fullmatch(place)], [])

    def test_each_link_is_refused_for_its_own_reason(self):
        for reason, place, value in (
                ("another circuit than the claim", "circuitSha256", "9" * 64),
                ("another contract", "contractSha256", "9" * 64),
                ("not the key of the circuit", "expected.verifierSha256", "9" * 64),
                ("stop A: the installed key", "stops.A.deploy.verifierSha256", "9" * 64),
                ("stop A: the first state is not", "expected.stateSha256", "9" * 64),
                ("live.stops.A.deploy is missing", "stops.A.deploy", None),
                ("live.stops.B.deploy.verifierSha256 is", "stops.B.deploy.verifierSha256", None),
                ("live.stops.A.stop.height is no positive", "stops.A.stop.height", "9"),
                ("stop A: the stop changed nothing", "stops.A.stop.stateSha256", "a" * 64),
                ("both codes stopped one contract", "stops.B.address", "3" * 64),
                ("stop A: the readback is not before", "stops.A.deploy.readAtHeight", 9),
                ("live.stops.A.secondStop is missing", "stops.A.secondStop", None),
                ("no published version", "node", "another/node@sha256:" + "9" * 64)):
            live = copy.deepcopy(self.live)
            *path, last = place.split(".")
            item = reduce(dict.__getitem__, path, live)
            item[last] = value
            if value is None:
                del item[last]
            with self.subTest(place=place), self.assertRaisesRegex(SystemExit, reason):
                build(self.root, live, CLAIM)

    def test_another_claim_or_theorem_is_refused(self):
        self.refuses("not the signed claim", self.trace | {"claim": CLAIM + "More."})
        self.edit(PROOF, "theorem rules : Rules EitherKey", "theorem rules : Rules EitherKeyLeak")
        self.refuses("states another theorem")
        shutil.copyfile(ROOT / PROOF, self.root / PROOF)
        self.kernel["theorem"] = "EitherKeyProof.one_outcome_per_code"
        self.records()
        self.refuses("second checker read another theorem")
        self.kernel |= {"theorem": "EitherKeyProof.rules", "axioms": "propext sorryAx"}
        self.records()
        self.refuses("other axioms")
        self.edit("proofs/EitherKeyBytesFront.lean", "[\n  123", "[\n  124")
        self.refuses("theorem names another circuit")

    def test_another_hostile_test_is_refused(self):
        for key, value, reason in (("circuitSha256", "9" * 64, "values met another circuit"),
                                   ("changedCases", 5328, "another result"),
                                   ("differences", 1, "another result")):
            with self.subTest(key=key), mock.patch.dict(self.hostile, {key: value}):
                self.records()
                self.refuses(reason)
        self.records()
        self.edit(HOSTILE_TEST, "namespace", "namespace ")
        self.refuses("another hostile test")
        self.hostile["testFiles"][HOSTILE_TEST] = digest((self.root / HOSTILE_TEST).read_bytes())
        self.records()
        self.refuses("Hostile.lean is another file than", build(self.root, self.live, CLAIM))

    def test_files_of_another_commit_are_refused(self):
        absent = build(self.root, self.live | {"commit": "8" * 40}, CLAIM)
        self.assertIn(f"commit {'8' * 40}, which this clone does not have", check(self.root, absent))
        self.edit("proofs/EitherKeyView.lean", "namespace", "namespace ")
        self.refuses("differs from this repository in files.proofs/EitherKeyView.lean")
        later = self.save()
        for self.live["commit"] in (self.commit, later):
            with self.assertRaisesRegex(SystemExit, "another file than in commit " + self.commit[:9]):
                check(self.root, build(self.root, self.live, CLAIM))


if __name__ == "__main__":
    unittest.main()
