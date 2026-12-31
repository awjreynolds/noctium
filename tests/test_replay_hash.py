import json
import re
import subprocess
import unittest

from test_guide_examples import REFUSED, ROOT, check, linked_repository, shell


RUNNER = ROOT / "runtime/target/debug/noctium-replay"
SECONDS = 300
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
    ("boolean", ".scalar .bool", ["Bool"], WRAPPED, [
        ([True],
         "4bf5122f344554c53bde2ebb8cd2b7e3d1600ad631c385a5d7cce23c7785459a",
         "2d9b6f755b33d88e11a066758b3873d142cc74568c6b4fe9c1110a618aad4637"),
        ([False],
         "6e340b9cffb37a989ca544e6bb780a2c78901d3fb33738768511a30617afa01d",
         "76565bb6bdacb47aed352b1507fcbc31a22f530d4c98e42c2c70d3e8c4d86381"),
    ]),
    ("byte", ".scalar (.uint 255)", ["UInt 8"], WRAPPED, [
        ([255],
         "a8100ae6aa1940d0b663bb31cd466142ebbdbd5187131b92d93818987832eb89",
         "4f60b1e21f019abff94ad54c0631f9d157dafd3dd196c56a5e166d69f89c203a"),
    ]),
    ("long", ".scalar (.uint (2 ^ 64 - 1))", ["UInt 64"], WRAPPED, [
        ([2**64 - 1],
         "12a3ae445661ce5dee78d0650d33362dec29c4f82af05e7e57fb595bbbacf0ca",
         "de5b7f14da90a2a48e91991f48c84b7bfccdd98bd6edd728aeb1b0b3c4137f68"),
    ]),
    ("word", ".bytes 32", ["Bytes32"], "persistentHash32(a)", [
        ([WORD],
         "630dcd2966c4336691125448bbb25b4ff412a49c732db2c8abc1b8581bd710dd",
         "4140fc7273b4975f84d3dfce8edee288fa821c670e8b50ea3294ba0df07e8b99"),
        ([SHIFTED],
         "0401d918e1a6a7a396a7377635829e0c449804aa6d428d2cb68a20fef7e0683b",
         "dc51f67ba4ba2b9e29511c2d6b957d24b64a390f5f12087034df32956deddd86"),
    ]),
    ("octet", ".bytes 1", ["Bytes 1"], "sha256(a)", [
        ([b"\xab"],
         "087d80f7f182dd44f184aa86ca34488853ebcc04f0c60d5294919a466b463831",
         "4dfd33725ccadc9523920f802b4825d361dd4c9ab8b502915298d3efa25c083b"),
    ]),
    ("wide", ".bytes 33", ["Bytes 33"], "sha256(a)", [
        ([b"\x80" + SHIFTED],
         "b43b8dc50bb9cff1c002945a8b600272f16cda89c3dd2ca9364f6ad41124c911",
         "68ab269197d2359b0d9dd684d4d9c56f345145e68d535b5bc5e128aad877fbd2"),
    ]),
    ("field", ".scalar .native", ["Native"], "persistentHashNative(a)", [
        ([int(MODULUS) - 1],
         "703fd1716e0fa27868750bba8bcf17dfabf46a2e0f7dfa7496d0a52ac3d9520c",
         "f8838ede5f1f2fabd20be362ff3dbb4e7cf71fbb90b769085572b3a4c0cd1d42"),
    ]),
    ("words", ".vector 3 (.bytes 32)", ["Bytes32"] * 3, "persistentHashVector32([a, b, c])", [
        ([WORD, SHIFTED, bytes(32)],
         "353b1e1a9e7dc93546ce620f40490998c5044186563e48f3a87e101608f41aa6",
         "dc4060aa45b1a2a109a9306f5f2aa275d6b0b715528fffc0817b6872b8a63145"),
    ]),
    ("pair", ".tuple [.scalar .bool, .scalar (.uint 65535)]", ["Bool", "UInt 16"], FAB, [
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


DECLARED_TYPES = {"boolean": "Bool", "byte": "UInt 8", "long": "UInt 64", "word": "Bytes32", "octet": "Bytes 1",
                  "wide": "Bytes 33", "field": "Native"}
FRAMES = {"pair": 3, "item": 6, "outer": 8, "color": 1, "items": 12}
DECLARED = """noctium_witness_circuit {name}Declared{using} where
  private value : {kind}
  private opening : Bytes32
  output hashed : Bytes32 := disclose(persistentHash(value))
  output committed : Bytes32 := disclose(persistentCommit(value, opening))
end
"""
LEAVES = """noctium_enum Paint where red green blue end
noctium_circuit scalarForms where
  private flag : Bool
  private small : UInt 8
  private block : Bytes32
  private wide : Bytes 33
  private number : Native
  private paint : Paint
  private opening : Bytes32
  output flagHash : Bytes32 := disclose(persistentHash(flag))
  output smallHash : Bytes32 := disclose(persistentHash(small))
  output blockHash : Bytes32 := disclose(persistentHash(block))
  output wideHash : Bytes32 := disclose(persistentHash(wide))
  output numberHash : Bytes32 := disclose(persistentHash(number))
  output paintHash : Bytes32 := disclose(persistentHash(paint))
  output paintLeaf : Bytes32 := disclose(persistentHashFab(layouts, colorTuple, [paint]))
  output committed : Bytes32 := assumeFreshOpening(persistentCommit(paint, opening))
end
"""
LEAF_RESULTS = [("flagHash", "boolean", 1), ("smallHash", "byte", 1), ("blockHash", "word", 1),
                ("wideHash", "wide", 1), ("numberHash", "field", 1), ("paintHash", "color", 1),
                ("paintLeaf", "color", 1), ("committed", "color", 2)]
LEAF_INPUTS = ["boolean", "byte", "word", "wide", "field", "color"]
WHOLE = ("A tuple, Vector, Maybe or Either type is not supported here.\nhelp: For a whole value, declare its type "
         "in a codec. Then write 'noctium_witness_circuit name using codecName where' and "
         "'private value : Payload codecName'.")
CORE, READABLE = "noctium_circuit", "noctium_witness_circuit"
HASH, COMMIT = "disclose(persistentHash(value))", "assumeFreshOpening(persistentCommit(value, opening))"
BARE = "disclose(persistentCommit(value, opening))"
DIRECT = "fresh opening requires a direct private input"
EXACT = "fresh opening requires the exact opening type without coercion"
REFUSED_VALUES = [
    *((circuit, f"private value : {kind}", HASH, WHOLE) for circuit, kind in [
        (CORE, "Vector(2, Bytes32)"), (CORE, "Maybe(Bytes32)"), (CORE, "Either(Bool, Bytes32)"),
        (READABLE, "Vector(2, Bytes32)"), (READABLE, "Maybe(Bytes32)"), (READABLE, "[Bool, UInt 8]")]),
    (CORE, "private value : [Bool, UInt 8]", "disclose(persistentHash32(value))",
     "tuple input 'value' requires an index.\nhelp: Write 'tupleAt(value, 0)' for one member. For a whole value, "),
    *((circuit, f"private value : {kind}\n  private opening : Bytes32", output,
       f"{operation} does not accept OpaqueBytes or OpaqueString.\n"
       "help: Declare the value as 'Bytes n' with a fixed length.")
      for circuit in (CORE, READABLE) for kind in ("OpaqueBytes", "OpaqueString")
      for operation, output in [("persistentHash", HASH), ("persistentCommit", BARE)]),
    *((circuit, "private opening : Bytes32", output.replace("value", "7"),
       "a literal here needs its leaf type, for example cast(Native, 7)")
      for circuit in (CORE, READABLE) for output in (HASH, BARE)),
    *((circuit, "private value : Amount\n  private opening : Bytes32", output,
       "nominal UInt values require an explicit cast before")
      for circuit in (CORE, READABLE) for output in (HASH, BARE)),
    *((READABLE, "private value : Key\n  private opening : Bytes32", output,
       "nominal Field values require an explicit cast to Native before")
      for output in (HASH, BARE)),
    *((CORE, f"private value : Bool\n  private opening : {kind}\n"
       f"  let mixed : Native := transientCommitFab(layouts, flagType, {opening}, [value])",
       "disclose(upgradeFromNative(mixed))",
       "nominal UInt values require an explicit cast before this operation")
      for kind, opening in (("Paint", "opening"), ("Paint", "cast(Native, opening)"),
                            ("Amount", "cast(UInt 64, opening)"))),
    *((CORE, f"private value : {kind}\n  private opening : Bytes32",
       output.replace("value", "tuple(true, tuple(value, false))"),
       f"{operation} does not accept OpaqueBytes or OpaqueString.\n"
       "help: Declare the value as 'Bytes n' with a fixed length.")
      for kind in ("OpaqueBytes", "OpaqueString")
      for operation, output in [("persistentHash", HASH), ("persistentCommit", BARE)]),
    (CORE, "private value : Amount", HASH.replace("value", "tuple(true, value)"),
     "nominal UInt values require an explicit cast before"),
    (CORE, "private value : Bool", HASH.replace("value", "tuple(value, 7)"),
     "a literal here needs its leaf type, for example cast(Native, 7)"),
    (CORE, "private value : Bool", "persistentHash(tuple(true, value))",
     "undisclosed private parameter 'value'"),
    (CORE, "private value : Bool", HASH.replace("value", "tuple()"),
     "persistentHash needs at least one tuple member"),
    (CORE, "private value : Bool", HASH.replace("value", "tuple(..value)"),
     "persistentHash needs explicit tuple members"),
    (READABLE, "private opening : Bytes32", HASH.replace("value", "default(Unit)"),
     "persistentHash requires a value, and Unit has none"),
]
COIN_MEMBERS = [("nonce", "Bytes32", 'bytes32("x")'), ("color", "Bytes32", 'bytes32("x")'), ("value", "UInt 128", "7")]
REFUSED_OPENINGS = [
    ("private opening : Bytes32", "persistentCommit(value, opening)", "undisclosed private parameter 'opening'"),
    ("public opening : Bytes32", COMMIT, DIRECT),
    ("private opening : Bytes32\n  let copy : Bytes32 := opening", COMMIT.replace("opening)", "copy)"), DIRECT),
    ("private opening : Bytes 31", COMMIT, EXACT),
    ("private opening : Bytes32", COMMIT + "\n  output leak : Bytes32 := disclose(opening)",
     "fresh opening must have a single use in the circuit"),
    ("private opening : Bytes32\n  let copy : Bool := value", COMMIT.replace("(value", "(copy"),
     "fresh commitment payload requires direct circuit inputs"),
    *((f"private coin : OfferedCoin\n  let coin_{member} : {kind} := {value}",
       COMMIT.replace("opening)", f"coin_{member})"), f"duplicate Noctium value 'coin_{member}'")
      for member, kind, value in COIN_MEMBERS),
    *((f"let coin_{member} : {kind} := {value}\n  private coin : OfferedCoin",
       COMMIT.replace("opening)", f"coin_{member})"), f"duplicate Noctium input 'coin_{member}'")
      for member, kind, value in COIN_MEMBERS),
    ("private coin_nonce : [Native, Bool]\n  private coin : OfferedCoin",
     "disclose(persistentHash(value))", "duplicate Noctium input 'coin_nonce'"),
]
UNSUPPORTED = "unsupported readable witness expression"
READABLE_OPENINGS = f"""/-- error: {UNSUPPORTED} -/
#guard_msgs in
noctium_function sealed_value(value : Native, opening : Bytes32) : Bytes32 where
  return {COMMIT}
end
/-- error: {UNSUPPORTED} -/
#guard_msgs in
noctium_witness_circuit library where
  private value : Native
  private opening : Bytes32
  output digest : Bytes32 := {COMMIT}
end
/-- error: {UNSUPPORTED} -/
#guard_msgs in
noctium_witness_circuit renamed where
  private value : Native
  private opening : Bytes32 as other
  output digest : Bytes32 := {COMMIT}
end
noctium_circuit literal where
  output digest : Bytes32 := persistentHash(true)
end
noctium_witness_circuit disclosed where
  private value : Native
  private opening : Bytes32
  output digest : Bytes32 := {BARE}
end
"""


TUPLES = """import Noctium
open scoped Noctium
noctium_enum Paint where red green blue end
noctium_circuit mixedArgs where
  private flag : Bool
  private small : UInt 8
  private large : UInt 64
  private word : Bytes32
  private wide : Bytes 33
  private number : Native
  private paint : Paint
  output hashed : Bytes32 := disclose(persistentHash(tuple(flag, small, large, word, wide, number, paint)))
end
noctium_circuit nestedArgs where
  private marker : Bytes 1
  private number : UInt 16
  private octets : Bytes 3
  private flag : Bool
  private tail : UInt 8
  output hashed : Bytes32 := disclose(persistentHash(tuple(marker, tuple(number, octets, flag), tail)))
end
noctium_circuit pairArgs where
  private pair : [Bool, UInt 16]
  private opening : Bytes32
  output hashed : Bytes32 := disclose(persistentHash(pair))
  output committed : Bytes32 := disclose(persistentCommit(pair, opening))
end
noctium_circuit voteArgs where
  private voter : Bytes32
  private salt : Bytes32
  private choice : UInt 8
  output hashed : Bytes32 := disclose(persistentHash(tuple(voter, salt, toBytes(choice, 32))))
end
noctium_contract Tuples where
  entry mixed uses mixedArgs where
    return digest : Bytes32 := hashed
  end
  entry nested uses nestedArgs where
    return digest : Bytes32 := hashed
  end
  entry pair uses pairArgs where
    return digest : Bytes32 := hashed
    return commitment : Bytes32 := committed
  end
  entry vote uses voteArgs where
    return digest : Bytes32 := hashed
  end
end
"""


def tuple_tests():
    """Compare with Compact 0.38.0, including the padded choice from Ballot.opening."""
    first = {name: cases[0] for name, _, _, _, cases in TYPED_VALUES}
    mixed = [first[name][0][0] for name in ("boolean", "byte", "long", "word", "wide", "field", "color")]
    cases = [
        ("mixed", mixed, "0319ab02a6d984f0cf5e9595539fff90fe3c7c58c52bbff068fc582010a172da"),
        ("nested", first["outer"][0], first["outer"][1]),
        ("vote", [WORD, SHIFTED, 1], "1f42e6dff28dd61dbf3cd8fc38218f8dd1677f357b5ea4f7da7e1d17e62ec803"),
        ("pair", [*first["pair"][0], OPENING], first["pair"][1]),
    ]
    checks = []
    for entry, values, digest in cases:
        arguments = " ".join(map(lean_value, values))
        checks.append(f"""  unit "{entry}" do
    let s ← call (← Tuples.deploy) (Tuples.{entry} {arguments})
    unless Tuples.{entry}.digest s == some {list(bytes.fromhex(digest))} do throw "wrong {entry} hash"
""")
        if entry == "pair":
            checks[-1] += f"""    unless Tuples.pair.commitment s == some {list(bytes.fromhex(first["pair"][2]))} do
      throw "wrong pair commitment"
"""
    return ("import Contract\nimport Noctium.Testing\nopen Noctium.Testing\ntest_interface Tuples\n"
            "def tests : List Test := [\n" + ",\n".join(checks) + "]\n")


def typed_contract():
    """Return a contract that hashes and commits each typed value from its leaves and from its declaration."""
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
        if name not in DECLARED_TYPES and name not in FRAMES:
            continue
        kind = DECLARED_TYPES.get(name, f"Payload {name}Wire")
        if name in FRAMES:
            source += (f"private def {name}Wire : Helpers.Wire.Codec := {{\n  payload := {name}Type\n"
                       f"  frameBytes := {FRAMES[name]}\n  composites := layouts}}\n")
        using = f" using {name}Wire" if name in FRAMES else ""
        source += DECLARED.format(name=name, using=using, kind=kind)
        entries.append(f"""  entry {name}Whole uses {name}Declared where
    return digest : Bytes32 := hashed
    return commitment : Bytes32 := committed
  end
""")
    source += LEAVES
    entries.append("  entry leaves uses scalarForms where\n" + "".join(
        f"    return {result}Value : Bytes32 := {result}\n" for result, _, _ in LEAF_RESULTS) + "  end\n")
    return source + "noctium_contract Typed where\n" + "".join(entries) + "end\n"


def lean_value(value):
    """Return a test argument: bytes as a list of numbers, a truth value or a number."""
    if isinstance(value, bytes):
        return str(list(value))
    return str(value).lower()


def payload_values(value):
    """Return the numbers that a call supplies for one leaf of a payload: one for each byte."""
    return list(value) if isinstance(value, bytes) else [int(value)]


def typed_tests():
    """Return a suite that compares each hash and commitment with its fixed value."""
    checks = []
    for name, _, _, _, cases in TYPED_VALUES:
        for index, (values, digest, commitment) in enumerate(cases):
            arguments = " ".join(map(lean_value, [*values, OPENING]))
            whole = arguments
            if name in FRAMES:
                fields = [number for value in values for number in payload_values(value)]
                whole = " ".join(map(lean_value, [OPENING, *fields]))
            entries = [(name, arguments)]
            if name in DECLARED_TYPES or name in FRAMES:
                entries.append((f"{name}Whole", whole))
            for entry, arguments in entries:
                checks.append(f"""  unit "{entry} {index}" do
    let s ← call (← Typed.deploy) (Typed.{entry} {arguments})
    unless Typed.{entry}.digest s == some {list(bytes.fromhex(digest))} do throw "wrong hash"
    unless Typed.{entry}.commitment s == some {list(bytes.fromhex(commitment))} do
      throw "wrong commitment"
""")
    first = {name: cases[0] for name, _, _, _, cases in TYPED_VALUES}
    arguments = " ".join(map(lean_value, [first[name][0][0] for name in LEAF_INPUTS] + [OPENING]))
    checks.append(f"""  unit "leaves" do
    let s ← call (← Typed.deploy) (Typed.leaves {arguments})
""" + "".join(f"""    unless Typed.leaves.{result}Value s == some {list(bytes.fromhex(first[name][place]))} do
      throw "wrong {result}"
""" for result, name, place in LEAF_RESULTS))
    return ("import Contract\nimport Noctium.Testing\nopen Noctium.Testing\ntest_interface Typed\n"
            "def tests : List Test := [\n" + ",\n".join(checks) + "]\n")


def refused_source():
    """Return Lean source in which each circuit must fail with its fixed message."""
    source = TYPED_LAYOUTS + """noctium_uint_type Amount := UInt 64
noctium_field_type Key := Field
noctium_enum Paint where red green blue end
private def flagType : CompositeType := .scalar .bool
noctium_circuit accepted where end
private def codecName : Helpers.Wire.Codec := {payload := .vector 2 (.bytes 32), frameBytes := 64}
"""
    opening, declaration = re.findall(r"'([^']+)'", WHOLE)
    source += f"{opening}\n  {declaration}\n  output digest : Bytes32 := {HASH}\nend\n"
    cases = [*REFUSED_VALUES, *((CORE, f"private value : Bool\n  {inputs}", output, message)
                                for inputs, output, message in REFUSED_OPENINGS)]
    for index, (circuit, inputs, output, message) in enumerate(cases):
        source += f"""/-- {message} -/
#guard_msgs (substring := true) in
{circuit} refused{index} where
  {inputs}
  output digest : Bytes32 := {output}
end
"""
    return source + READABLE_OPENINGS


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
            result = shell(f"ulimit -t {SECONDS}; noctium test", work)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, output)
            self.assertIn("PASS compiled circuit replay (32 calls)", output)

    def test_tuple_values(self):
        with linked_repository("tuple-hash-") as work:
            (work / "Contract.lean").write_text(TUPLES)
            (work / "Tests.lean").write_text(tuple_tests())
            result = shell(f"ulimit -t {SECONDS}; noctium test", work)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, output)
            self.assertIn("PASS compiled circuit replay (4 calls)", output)

    def test_typed_value_refusals(self):
        code, output = check(refused_source())
        self.assertEqual(code, 0, output)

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
