import json
import subprocess
import unittest

from test_guide_examples import REFUSED, ROOT, linked_repository, shell


RUNNER = ROOT / "runtime/target/debug/noctium-replay"
REVISION = "e95ea686c5c586be7607af360b24f8e296cf6114"
MODULUS = "52435875175126190479447740508185965837690552500527637822603658699938581184513"
CONTRACT = """import Noctium
open scoped Noctium
noctium_circuit hashCheck where
  public expected : Native
  private left : Native
  private right : Native
  assert eq(poseidon2(7, left, right), expected), "domain or input mismatch"
  assert eq(transientHashNativeVector([7, left, right]), expected), "vector mismatch"
end
noctium_contract Digest where
  entry verify uses hashCheck where
  end
end
"""
TESTS = """import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Digest
#guard ["", "other 7", "PIN 07", "PIN LIMIT", "PIN 7 extra", "PIN 7\\n"].all fun reply =>
  match Hash.decode reply with
  | .error message => message == "missing or incompatible native test hash implementation"
  | .ok _ => false
#guard match (Hash.supply context {}).poseidon2 LIMIT 3 4 with
  | .error message => message == "noncanonical test hash input"
  | .ok _ => false
def tests : List Test := [
  unit "domain and input order" do
    let s ← Digest.deploy
    discard (call s (Digest.verify 49029619118962517423108609609061622815171779096023006576232678941130772806892 3 4))
    discard (refuse s "domain or input mismatch" (Digest.verify 36150157785270244043974066293502837213220963864218093918652747597353492188707 3 4))
    discard (refuse s "domain or input mismatch" (Digest.verify 49029619118962517423108609609061622815171779096023006576232678941130772806892 4 3))
    discard (refuse s "domain or input mismatch" (Digest.verify 49029619118962517423108609609061622815171779096023006576232678941130772806892 3 5))
]
"""


def request(fields):
    return subprocess.run([RUNNER, "test-hash"], text=True, input=json.dumps(fields), capture_output=True)


class ReplayHash(unittest.TestCase):
    def test_native_encoding(self):
        for fields, reason in [
            (["7", "3", MODULUS], "Native input out of range"),
            (["07"], "canonical decimal string"),
            (["-1"], "canonical decimal string"),
            ([7], "invalid type"),
            (["0"] * 1025, "too many test hash inputs"),
        ]:
            with self.subTest(reason=reason):
                result = request(fields)
                self.assertTrue(REFUSED(result), result.stdout)
                self.assertIn(reason, result.stdout)

    def test_source_and_replay(self):
        with linked_repository("hash-") as work:
            (work / "Contract.lean").write_text(CONTRACT)
            (work / "Tests.lean").write_text(TESTS.replace("PIN", REVISION).replace("LIMIT", MODULUS))
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, output)
            self.assertIn("PASS unit domain and input order", output)
            self.assertIn("Digest.verify compiled replay: 1 accepted, 3 refused by the circuit", output)
            self.assertIn("PASS compiled circuit replay (4 calls)", output)
            (work / "Tests.lean").write_text(TESTS.replace("PIN", REVISION).replace("LIMIT", MODULUS).replace("3 4))", "3 " + MODULUS + "))", 1))
            result = shell("noctium test", work)
            self.assertTrue(REFUSED(result), result.stdout)
            self.assertIn(f"call input 3 'right': use a Native from 0 through {int(MODULUS) - 1}.", result.stdout)
            self.assertNotIn(MODULUS, result.stdout + result.stderr)
            self.assertNotIn("PASS compiled circuit replay", result.stdout)

    def test_no_native_result_is_not_a_pass(self):
        with linked_repository("missing-runner-", "runtime") as work:
            path = work / "runtime/target/debug/noctium-replay"
            path.parent.mkdir(parents=True)
            (work / "Contract.lean").write_text(CONTRACT)
            (work / "Tests.lean").write_text(TESTS.replace("PIN", REVISION).replace("LIMIT", MODULUS))
            missing = shell("noctium test", work)
            self.assertTrue(REFUSED(missing), missing.stdout)
            self.assertNotIn("PASS compiled circuit replay", missing.stdout)
            path.symlink_to("/usr/bin/true")
            result = shell("noctium test", work)
            self.assertTrue(REFUSED(result), result.stdout)
            self.assertIn("missing or incompatible native test hash implementation", result.stdout + result.stderr)
            (work / "Contract.lean").write_text("""import Noctium
open scoped Noctium
noctium_circuit emptyArgs where end
noctium_contract Plain where entry go uses emptyArgs where end end
""")
            (work / "Tests.lean").write_text("""import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Plain
def tests := [unit "must replay" do discard (call (← Plain.deploy) Plain.go)]
""")
            result = shell("noctium test", work)
            self.assertTrue(REFUSED(result), result.stdout)
            self.assertIn("missing or mismatched compiled replay result", result.stdout + result.stderr)

    def test_hash_without_io(self):
        with linked_repository("offline-") as work:
            (work / "Contract.lean").write_text(CONTRACT)
            (work / "Tests.lean").write_text(TESTS.split("#guard")[0] + """
def action := Digest.verify 49029619118962517423108609609061622815171779096023006576232678941130772806892 3 4
def direct := unit "direct" do discard (call (← Digest.deploy) action)
#guard match direct.check.run #[] with
  | .error message => message.startsWith "sequences and localnet cannot compute poseidon2"
  | .ok _ => false
def tests := [sequences "hash" Digest.deploy {
  seed := 1
  runs := 1
  depth := 1
  calls := [fun _ => action]
  invariants := [("always", fun _ => true)]
}]
""")
            result = shell("noctium test", work)
            self.assertTrue(REFUSED(result), result.stdout)
            self.assertIn("FAIL sequences hash", result.stdout)
            self.assertIn("sequences and localnet cannot compute poseidon2 or transientHash", result.stdout)
            self.assertNotIn("missing or incompatible", result.stdout)

    def test_guide_names_independent_checks(self):
        guide = (ROOT / "docs/guide/testing.md").read_text()
        self.assertIn("examples/PrivateClaim.lean", guide)
        self.assertIn("Name/Tests.lean", guide)
        for link, expected in [("../../runtime/tests/validation.rs", "official_poseidon_matches_qualified_public_fixture_vector"),
                               ("../development/transient-hash.md", "Compact oracle")]:
            self.assertIn("](" + link, guide)
            self.assertIn(expected, (ROOT / "docs/guide" / link).read_text())

    def test_suite_fetches_each_vector_once(self):
        with linked_repository("hash-cache-", "runtime") as work:
            path = work / "runtime/target/debug/noctium-replay"
            path.parent.mkdir(parents=True)
            path.write_text(f'''#!/bin/sh
if [ "$1" = test-hash ]; then
  payload=$(cat)
  printf '%s\\n' "$payload" >> requests
  printf '%s' "$payload" | "{RUNNER}" "$@"
else
  exec "{RUNNER}" "$@"
fi
''')
            path.chmod(0o755)
            (work / "Contract.lean").write_text(CONTRACT)
            source = TESTS.replace("PIN", REVISION).replace("LIMIT", MODULUS)
            (work / "Tests.lean").write_text(source.replace("def tests", "def cases") + "def tests := cases ++ cases\n")
            result = shell("noctium test", work)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("PASS compiled circuit replay (8 calls)", result.stdout)
            requests = (work / "requests").read_text().splitlines()
            self.assertGreater(len(requests), 3)
            self.assertEqual(len(requests), len(set(requests)))


if __name__ == "__main__":
    unittest.main()
