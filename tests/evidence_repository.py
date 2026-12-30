"""A small repository with evidence steps, for the tests of the pins and of the records."""
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import evidence_pins as pins
import pending_evidence

GRAPH = {
    "R1": {"after": [], "outputs": ["out/fixture.json"], "seconds": "10", "overlap": ["lake"]},
    "R2": {"after": ["R1"], "outputs": [], "seconds": "20", "products": ["model"], "overlap": []},
    "R3": {"after": ["R2"], "outputs": [], "seconds": "30", "overlap": []},
    "R4": {"after": ["R1"], "outputs": [], "seconds": "400"},
    "R6-core": {"after": ["R1"], "outputs": [], "seconds": "5"},
    "R9b": {"after": ["R1"], "outputs": ["scripts/record-pins/live.json"], "seconds": "50", "port": 41944},
    "R16-quick": {"after": ["R4"], "outputs": []},
}
DRIVER = '''  R1)
    proof emit ;;
  R2)
    bash "$P/build.sh" "$work/model" ;;
  R3)
    proof compare --model "$work/../R2.current/model" ;;
  R4)
    true ;;
  R6-core)
    proof core ;;
  R9b)
    proof live
    record_pins write live ;;
  R16-quick)
    true ;;
'''


class Repository(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        for name, text in {"proofs/A.lean": "a", "proofs/B.lean": "b", "proofs/Case.lean": "case",
                           "Noctium/Core.lean": "import Noctium.Base\n",
                           "Noctium/Base.lean": "base", "out/fixture.json": "{}", "docs/result.json": "{\"run\": 1}",
                           "scripts/localnet10/stack.mjs": "", "scripts/noctium-dev-env.sh": "",
                           pins.GRAPH: json.dumps(GRAPH), pins.DRIVER: DRIVER}.items():
            self.write(name, text)
        self.write("scripts/proofs/emit.py", 'MODEL = "' + "e" * 64 + '"\n')
        self.write("scripts/proofs/build.sh", f"echo '{self.sha('out/fixture.json')}'\n")
        self.write("scripts/proofs/compare.py", f'''SOURCES = {{"proofs/A.lean": "{self.sha('proofs/A.lean')}"}}
RETAINED = "docs/result.json"
REPORT = "{self.sha('docs/result.json')}"
LONE = "{self.sha('proofs/B.lean')}"
''')
        self.write("scripts/proofs/core.py", "")
        self.write("scripts/proofs/live.py", "")
        self.write("scripts/record-pins/live.json", json.dumps({"docs/result.json": self.sha("docs/result.json")}))
        self.write(pins.CORE, json.dumps({name: self.sha(name) for name in ("Noctium/Base.lean", "Noctium/Core.lean")}))
        self.write(pins.INPUTS, json.dumps(
            [["R3", "proofs/A.lean", self.sha("proofs/A.lean"), "scripts/proofs/compare.py"]]))
        self.write(pending_evidence.LIST, json.dumps({"sources": "same", "reviewed": {}, "pending": []}))
        self.write("scripts/evidence-keep.json", json.dumps({"port": ["out/fixture.json"]}))
        self.write("scripts/proofs/unchecked-assumptions.json", "{ }")
        self.write(pins.EMISSIONS, json.dumps({"case": {"source": "proofs/Case.lean", "pins": {"emitted": {
            "sha256": "e" * 64, "holders": ["scripts/proofs/emit.py"]}}}}))
        self.git("init", "-q")
        self.commit()

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def sha(self, name):
        return pins.sha((self.root / name).read_bytes())

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args], cwd=self.root,
                       check=True, capture_output=True)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-qm", "state")

    def found(self, **options):
        return sorted(pins.scan(self.root, **options).wrong.values())

    def wrong(self, **options):
        return {(pin.step, pin.holder, pin.path) for pin in self.found(**options)}

    def gate(self, base=None, sources=True):
        """Run the check of the pull request on this small repository, without its other inventories."""
        with patch.object(pending_evidence, "source_digest", return_value="same" if sources else "other"), \
                patch.object(pending_evidence, "records", side_effect=StopIteration):
            try:
                pending_evidence.check(self.root, base)
            except StopIteration:
                return ""
            except ValueError as error:
                return str(error)

    def quiet(self, call, *args):
        with redirect_stdout(io.StringIO()):
            return call(*args)

    def head(self):
        return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=self.root, text=True).strip()

    def passed(self, step, last=None):
        folder = self.root / "build/experiments/evidence-touch"
        self.write(f"build/experiments/evidence-touch/{step}.run/step.log", last or f"completed {step}\n")
        log = folder / f"{step}.run/step.log"
        digest = pins.sha(log.read_bytes())
        (folder / f"{step}.json").write_text(json.dumps({
            "proofHead": self.head(), "log": f"{step}.run/step.log", "sha256": digest,
            "pass": pins.pass_receipt(step, self.head(), digest)}))
