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
  assert poseidon2(7, left, right) == expected, "domain or input mismatch"
  assert transientHashNativeVector([7, left, right]) == expected, "vector mismatch"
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


TYPED_LAYOUTS = """import Noctium
open Noctium Noctium.Types
open scoped Noctium
private def layouts : CompositeEnv := {
  enumerations := [{id := "Color", variants := [
    {name := "red"}, {name := "green"}, {name := "blue"}]}]
  structures := [
    {id := "Item", fields := [{name := "number", type := .scalar (.uint 65535)},
      {name := "bytes", type := .bytes 3}, {name := "flag", type := .scalar .bool}]},
    {id := "Outer", fields := [{name := "marker", type := .bytes 1},
      {name := "inside", type := .structure "Item"},
      {name := "tail", type := .scalar (.uint 255)}]},
    {id := "MaybeWord", fields := [{name := "is_some", type := .scalar .bool},
      {name := "value", type := .bytes 32}]}]
}
"""
WORD = bytes(range(32))
SHIFTED = bytes(range(1, 32)) + b"\0"
OPENING = bytes(range(1, 31)) + b"\0\0"
ITEM = [0x1234, b"\x00\xab\x00", True]
FAB = "persistentHashFab(layouts, {name}Type, [{leaves}])"
WRAPPED = "persistentHashFab(layouts, {name}Tuple, [{leaves}])"
TYPED_VALUES = [
    ("boolean", '.scalar .bool', ["Bool"], WRAPPED, [
        ([True],
         "4bf5122f344554c53bde2ebb8cd2b7e3d1600ad631c385a5d7cce23c7785459a",
         "2d9b6f755b33d88e11a066758b3873d142cc74568c6b4fe9c1110a618aad4637"),
        ([False],
         "6e340b9cffb37a989ca544e6bb780a2c78901d3fb33738768511a30617afa01d",
         "76565bb6bdacb47aed352b1507fcbc31a22f530d4c98e42c2c70d3e8c4d86381"),
    ]),
    ("byte", '.scalar (.uint 255)', ["UInt 8"], WRAPPED, [
        ([255],
         "a8100ae6aa1940d0b663bb31cd466142ebbdbd5187131b92d93818987832eb89",
         "4f60b1e21f019abff94ad54c0631f9d157dafd3dd196c56a5e166d69f89c203a"),
    ]),
    ("long", '.scalar (.uint (2 ^ 64 - 1))', ["UInt 64"], WRAPPED, [
        ([2**64 - 1],
         "12a3ae445661ce5dee78d0650d33362dec29c4f82af05e7e57fb595bbbacf0ca",
         "de5b7f14da90a2a48e91991f48c84b7bfccdd98bd6edd728aeb1b0b3c4137f68"),
    ]),
    ("word", '.bytes 32', ["Bytes32"], "persistentHash32(a)", [
        ([WORD],
         "630dcd2966c4336691125448bbb25b4ff412a49c732db2c8abc1b8581bd710dd",
         "4140fc7273b4975f84d3dfce8edee288fa821c670e8b50ea3294ba0df07e8b99"),
        ([SHIFTED],
         "0401d918e1a6a7a396a7377635829e0c449804aa6d428d2cb68a20fef7e0683b",
         "dc51f67ba4ba2b9e29511c2d6b957d24b64a390f5f12087034df32956deddd86"),
    ]),
    ("octet", '.bytes 1', ["Bytes 1"], "sha256(a)", [
        ([b"\xab"],
         "087d80f7f182dd44f184aa86ca34488853ebcc04f0c60d5294919a466b463831",
         "4dfd33725ccadc9523920f802b4825d361dd4c9ab8b502915298d3efa25c083b"),
    ]),
    ("wide", '.bytes 33', ["Bytes 33"], "sha256(a)", [
        ([b"\x80" + SHIFTED],
         "b43b8dc50bb9cff1c002945a8b600272f16cda89c3dd2ca9364f6ad41124c911",
         "68ab269197d2359b0d9dd684d4d9c56f345145e68d535b5bc5e128aad877fbd2"),
    ]),
    ("field", '.scalar .native', ["Native"], "persistentHashNative(a)", [
        ([int(MODULUS) - 1],
         "703fd1716e0fa27868750bba8bcf17dfabf46a2e0f7dfa7496d0a52ac3d9520c",
         "f8838ede5f1f2fabd20be362ff3dbb4e7cf71fbb90b769085572b3a4c0cd1d42"),
    ]),
    ("words", '.vector 3 (.bytes 32)', ["Bytes32"] * 3, "persistentHashVector32([a, b, c])", [
        ([WORD, SHIFTED, bytes(32)],
         "353b1e1a9e7dc93546ce620f40490998c5044186563e48f3a87e101608f41aa6",
         "dc4060aa45b1a2a109a9306f5f2aa275d6b0b715528fffc0817b6872b8a63145"),
    ]),
    ("pair", '.tuple [.scalar .bool, .scalar (.uint 65535)]', ["Bool", "UInt 16"], FAB, [
        ([True, 0x1234],
         "1f81c6b66e94e38dc183b7464887a42a054ec90b256c063b5cb243e64db78699",
         "94d7991e02154fb10ac9720433fae84b3761de87bb9f91b66e3728ba46a24654"),
    ]),
    ("item", '.structure "Item"', ["UInt 16", "Bytes 3", "Bool"], FAB, [
        (ITEM,
         "cd7420cd4bc2225e03037567e39c5fee6ec0467df1cb0084ad70e4ce8c3fc23f",
         "881d9e3a8ee1ee6b9d42f478d5d0283a3ce83e2e3ed010d7a4cd9581e9d11eee"),
    ]),
    ("outer", '.structure "Outer"', ["Bytes 1", "UInt 16", "Bytes 3", "Bool", "UInt 8"], FAB, [
        ([b"\x9a", *ITEM, 0x56],
         "754fafae58fb79e1b027b40c1e635f8be35228222a5362f8d2dfefcdb9329af4",
         "3987bb5a7ba895319b2f26e467fc29371c0c35fc8ea8498524610b59611d7fa7"),
    ]),
    ("color", '.enumeration "Color"', ["UIntRange 3"], WRAPPED, [
        ([2],
         "dbc1b4c900ffe48d575b5da5c638040125f65db0fe3e24494b76ea986457d986",
         "932f2c0a0230590b774e81f113265d06b876ecdffd1808e3cd1ff728694d3f24"),
    ]),
    ("maybe", '.structure "MaybeWord"', ["Bool", "Bytes32"], FAB, [
        ([True, WORD],
         "491176b0f443c65a7c7d72df47d6cbc0d04e111fb5a619f60d3e77677ab6f919",
         "a95d22f283caf8e9a36f991304c061696484429122a4e31ada2b19bb67797505"),
        ([False, bytes(32)],
         "7f9c9e31ac8256ca2f258583df262dbc7d6f68f2a03043d5c99a4ae5a7396ce9",
         "50912ac485944f77e2fd81637125a9bb303d53affb6e56032c4b5a569c82632a"),
    ]),
    ("items", '.vector 2 (.structure "Item")', ["UInt 16", "Bytes 3", "Bool"] * 2, FAB, [
        ([*ITEM, 0x5678, b"\xff\x00\x01", False],
         "bace5018363864dbdcd95947d321665d61193b5e739633eb3974445546dfcb72",
         "da5e2cf2a452cabeee58ff64095482456d725aeaefbe47ea07cdbc842625cb9f"),
    ]),
]


def typed_contract():
    """Return a contract with one entry for each typed value: its hash and its commitment."""
    source, entries = TYPED_LAYOUTS, []
    for name, layout, types, digest, _ in TYPED_VALUES:
        leaves = "abcdef"[:len(types)]
        hashed = digest.format(name=name, leaves=", ".join(leaves))
        inputs = "".join(f"  private {leaf} : {kind}\n" for leaf, kind in zip(leaves, types))
        source += f"""private def {name}Type : CompositeType := {layout}
private def {name}Tuple : CompositeType := .tuple [{name}Type]
noctium_circuit {name}Inputs where
{inputs}  private opening : Bytes32
  output hashed : Bytes32 := disclose({hashed})
  output committed : Bytes32 := assumeFreshOpening(persistentCommitFab(
    layouts, {name}Type, opening, [{", ".join(leaves)}]))
end
"""
        entries.append(f"""  entry {name} uses {name}Inputs where
    return digest : Bytes32 := hashed
    return commitment : Bytes32 := committed
  end
""")
    return source + "noctium_contract Typed where\n" + "".join(entries) + "end\n"


def lean_value(value):
    """Return a test argument: bytes as a list of numbers, a truth value or a number."""
    if isinstance(value, bytes):
        return str(list(value))
    return str(value).lower()


def typed_tests():
    """Return a suite that compares each hash and commitment with its fixed value."""
    checks = []
    for name, _, _, _, cases in TYPED_VALUES:
        for index, (values, digest, commitment) in enumerate(cases):
            arguments = " ".join(map(lean_value, [*values, OPENING]))
            checks.append(f"""  unit "{name} {index}" do
    let s ← call (← Typed.deploy) (Typed.{name} {arguments})
    unless Typed.{name}.digest s == some {list(bytes.fromhex(digest))} do throw "wrong hash"
    unless Typed.{name}.commitment s == some {list(bytes.fromhex(commitment))} do
      throw "wrong commitment"
""")
    return ("import Contract\nimport Noctium.Testing\nopen Noctium.Testing\ntest_interface Typed\n"
            "def tests : List Test := [\n" + ",\n".join(checks) + "]\n")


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

    def test_typed_values(self):
        with linked_repository("typed-hash-") as work:
            (work / "Contract.lean").write_text(typed_contract())
            (work / "Tests.lean").write_text(typed_tests())
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, output)
            self.assertIn("PASS compiled circuit replay (17 calls)", output)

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
