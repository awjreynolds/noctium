"""Check inspect readback against an independent exhaustive UInt16 fixture."""
from hashlib import sha256
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-inspect-readback.py"))
COUNT = 65_536
SOURCE = "proofs/SDKInspectConformance.lean"
PROOF_REPORT = "docs/development/sdk-inspect-conformance.json"
REPORT = "docs/development/sdk-inspect-readback.json"
CONSTRUCTOR_REPORT = "docs/development/sdk-constructor-readback.json"
CLIENT_PATHS = (
    "package.json",
    "dist/ConstructorPreflight.inspect.js",
    "node_modules/@noctium/sdk/package.json",
    "node_modules/@noctium/sdk/dist/index.js",
    "node_modules/@noctium/sdk/dist/binding.js",
)
ROW = b'[{"amountResult":"19"},{"initialAmount":"19","spent":true}]\n'


class InspectReadback(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.path = Path(directory.name) / "readback.ndjson"
        cls.canonical = b"".join(
            f'[{{"amountResult":"{amount}"}},{{"initialAmount":"{amount}","spent":true}}]\n'.encode()
            for amount in range(COUNT)
        )
        cls.path.write_bytes(cls.canonical)

    def assert_rejected(self, altered):
        self.path.write_bytes(altered)
        try:
            with self.assertRaises(ValueError):
                CHECK["check_results"](self.path)
        finally:
            self.path.write_bytes(self.canonical)

    def test_reviewed_support_pins(self):
        support = set(CHECK["CTOR"]["SUPPORT"]) | {
            "proofs/SDKConstructorConformance.lean",
            "docs/development/sdk-constructor-conformance.json",
            CONSTRUCTOR_REPORT,
            "scripts/proofs/sdk-inspect-readback.mjs",
            "runtime/tests/sdk_inspect_readback.rs",
        }
        self.assertEqual(set(CHECK["SUPPORT"]), support)
        pins = {**CHECK["SUPPORT"], SOURCE: CHECK["SOURCE_SHA256"],
                PROOF_REPORT: CHECK["REPORT"], REPORT: CHECK["READBACK"]}
        for name, pin in pins.items():
            self.assertEqual(sha256((ROOT / name).read_bytes()).hexdigest(), pin, name)
        scratch = self.path.parent
        with patch.dict(CHECK["VERIFY"]) as verify:
            checked = {}
            verify["check"] = checked.__setitem__
            CHECK["check_inputs"](scratch, runtime=True)
        for name, pin in pins.items():
            self.assertEqual(checked[ROOT / name], pin, name)
        self.assertEqual(checked[scratch / "inspect-abi/lean.jsonl"], CHECK["INSPECTION_FRAMES"])
        self.assertEqual(checked[scratch / "inspect-abi/sdk.jsonl"], CHECK["INSPECTION_FRAMES"])
        constructor = json.loads((ROOT / CONSTRUCTOR_REPORT).read_bytes())
        self.assertEqual(checked[scratch / "inspect-abi/constructor.ndjson"],
                         constructor["framesSha256"])
        self.assertEqual(
            tuple(path.relative_to(scratch / "inspect-abi/client").as_posix()
                  for path in checked if (scratch / "inspect-abi/client") in path.parents),
            CLIENT_PATHS,
        )

    def test_retained_reports(self):
        proof_bytes = (ROOT / PROOF_REPORT).read_bytes()
        proof = json.loads(proof_bytes)
        self.assertEqual(proof["schemaVersion"], 1)
        self.assertEqual(tuple(row["declaration"] for row in proof["evidence"]), tuple(
            "Noctium.SDKInspectConformance." + name for name in (
                "successor_readback", "no_private_witnesses", "native_readback",
                "agreement", "refused",
            )
        ))
        runtime = json.loads((ROOT / REPORT).read_bytes())
        self.assertEqual(runtime, {
            "schemaVersion": 1,
            "operation": "ConstructorPreflight.inspect",
            "releaseCredit": False,
            "proofReportSha256": sha256(proof_bytes).hexdigest(),
            "rustTest": "generated_inspect_abi_readback",
            "clientSha256": CHECK["CTOR"]["CLIENT"],
            "artifactSha256": CHECK["CTOR"]["INSPECT"]["ARTIFACTS"],
            "framesSha256": CHECK["INSPECTION_FRAMES"],
            "constructorReadbackSha256": sha256((ROOT / CONSTRUCTOR_REPORT).read_bytes()).hexdigest(),
            "count": COUNT,
            "resultsSha256": sha256(self.canonical).hexdigest(),
        })
        self.assertEqual(tuple(runtime["clientSha256"]), tuple(sorted(CLIENT_PATHS)))

    def test_exhaustive_canonical_stream(self):
        self.assertEqual(CHECK["check_results"](self.path), {
            "count": COUNT,
            "resultsSha256": sha256(self.canonical).hexdigest(),
        })

    def test_crossed_result_and_successor(self):
        for field, replacement in (
            (b'"amountResult":"19"', b'"amountResult":"20"'),
            (b'"initialAmount":"19"', b'"initialAmount":"20"'),
            (b'"spent":true', b'"spent":false'),
        ):
            with self.subTest(field=field):
                self.assert_rejected(self.canonical.replace(
                    ROW, ROW.replace(field, replacement), 1
                ))

    def test_noncanonical_types_width_and_order(self):
        for replacement in (
            b'[{"amountResult":19},{"initialAmount":"19","spent":true}]\n',
            b'[{"amountResult":"19"},{"initialAmount":19,"spent":true}]\n',
            b'[{"amountResult":"19"},{"initialAmount":"19","spent":1}]\n',
            b'[{"amountResult":"019"},{"initialAmount":"019","spent":true}]\n',
            b'[{"amountResult":"65536"},{"initialAmount":"65536","spent":true}]\n',
            b'[{"initialAmount":"19","spent":true},{"amountResult":"19"}]\n',
            b'[{"amountResult":"19"},{"spent":true,"initialAmount":"19"}]\n',
            ROW.replace(b"\n", b"\r\n"),
        ):
            with self.subTest(replacement=replacement):
                self.assert_rejected(self.canonical.replace(ROW, replacement, 1))

    def test_reordered_rows(self):
        next_row = b'[{"amountResult":"20"},{"initialAmount":"20","spent":true}]\n'
        self.assert_rejected(self.canonical.replace(ROW + next_row, next_row + ROW, 1))

    def test_exact_end_of_file(self):
        before_last, last = self.canonical[:-1].rsplit(b"\n", 1)
        for change, altered in (
            ("missing row", before_last + b"\n"),
            ("missing LF", self.canonical[:-1]),
            ("extra row", self.canonical + last + b"\n"),
            ("blank line", self.canonical + b"\n"),
            ("trailing space", self.canonical + b" "),
        ):
            with self.subTest(change=change):
                self.assert_rejected(altered)


if __name__ == "__main__":
    unittest.main()
