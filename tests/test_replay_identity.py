import json
import subprocess
import unittest

from test_guide_examples import CAPTURE, REFUSED, ROOT, linked_repository, shell


class ReplayIdentity(unittest.TestCase):
    def test_same_entry_name(self):
        with linked_repository("identity-") as work:
            (work / "Contract.lean").write_text("""import Noctium
open scoped Noctium
noctium_circuit noArgs where end
noctium_contract First where
  counter total
  entry go uses noArgs where increment total by 1 end
end
noctium_contract Second where
  counter total
  entry go uses noArgs where increment total by 2 end
end
""")
            (work / "Tests.lean").write_text("""import Contract
import Noctium.Testing
open Noctium.Testing
test_interface First
test_interface Second
def tests := [unit "each go has its own counter" do
  discard (call (← First.deploy) First.go)
  let s ← call (← Second.deploy) Second.go
  discard (call s Second.go)]
""" + CAPTURE.replace("·.json", "·.replayJson"))
            result = shell("noctium compile Contract.lean --output out && noctium test", work)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, output)
            self.assertIn("First.go compiled replay: 1 accepted", output)
            self.assertIn("Second.go compiled replay: 2 accepted", output)
            self.assertIn("PASS compiled circuit replay (3 calls)", output)

            rows = next(json.loads(line[6:]) for line in output.splitlines() if line.startswith("TRACE "))
            first = rows[0]
            self.assertEqual([row["contract"] for row in rows], ["First", "Second", "Second"])
            for changed, message in [
                ({k: v for k, v in first.items() if k != "contract"}, "ambiguous operation"),
                (dict(first, contract="Missing"), "unknown operation"),
                (dict(first, contract="Second"), "state after call"),
                (dict(first, other="First"), "invalid replay input"),
            ]:
                with self.subTest(message=message):
                    result = subprocess.run([ROOT / "runtime/target/debug/noctium-replay", "replay", work / "out"],
                                            input=json.dumps([changed]), text=True, capture_output=True)
                    self.assertTrue(REFUSED(result), result.stdout)
                    self.assertIn(message, result.stdout)
