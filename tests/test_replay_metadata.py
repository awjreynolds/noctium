import unittest

from test_guide_examples import REFUSED, linked_repository, shell


SOURCE = """import Noctium
open scoped Noctium
noctium_circuit checkMetadata where
  public enabled : Bool
  assert enabled, "disabled"
end
noctium_contract Metadata where
  sealed cell name : OpaqueString
  sealed cell ticker : OpaqueString
  constructor(label : OpaqueString) where
    initialize name := label
    initialize ticker := "CRD"
  end
  entry verify uses checkMetadata where end
end
"""
SUITE = """import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Metadata
def tests := [unit "constructor text round trips" do
  let s ← Metadata.deploy "Crédit"
  let v ← call s (Metadata.verify true)
  unless Metadata.name v == some "Crédit" && Metadata.ticker v == some "CRD" do
    throw "unexpected metadata"
  discard (refuse v "disabled" (Metadata.verify false))]
"""


class ReplayMetadata(unittest.TestCase):
    def test_constructor(self):
        with linked_repository("metadata-") as work:
            (work / "Contract.lean").write_text(SOURCE)
            suite = work / "Tests.lean"
            suite.write_text(SUITE)
            result = shell("noctium test", work)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("PASS compiled circuit replay (2 calls)", result.stdout)
            for modified, reason in [
                (SUITE.replace('some "CRD"', 'some "BAD"'), "unexpected metadata"),
                (SUITE.replace('deploy "Crédit"', 'deploy "Crédit\\x00"'),
                 "Midnight refuses a text that ends with a zero byte"),
            ]:
                suite.write_text(modified)
                result = shell("noctium test", work)
                self.assertTrue(REFUSED(result), result.stdout)
                self.assertIn(reason, result.stdout + result.stderr)
                self.assertNotIn("PASS compiled circuit replay", result.stdout)
            (work / "Changed.lean").write_text(SOURCE.replace("initialize name := label", 'initialize name := "BAD"'))
            result = shell("noctium compile Changed.lean --output changed", work)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            suite.write_text(SUITE + '\n#eval Noctium.Testing.run tests "changed" "runtime/target/debug/noctium-replay"\n')
            result = shell("noctium test", work)
            self.assertTrue(REFUSED(result), result.stdout)
            self.assertIn("deployment 1: constructor state", result.stdout + result.stderr)
            (work / "Changed.lean").write_text(SOURCE.replace('"CRD"', '"BAD"'))
            result = shell("noctium compile Changed.lean --output other", work)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            suite.write_text(SUITE + '\n#eval Noctium.Testing.run tests "other" "runtime/target/debug/noctium-replay"\n')
            result = shell("noctium test", work)
            self.assertTrue(REFUSED(result), result.stdout)
            self.assertIn("constructor state", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
