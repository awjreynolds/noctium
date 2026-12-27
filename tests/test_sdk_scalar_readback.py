"""Check scalar readback against an independent exhaustive UInt8 pair fixture."""

from hashlib import sha256
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar-readback.py"))
COUNT = 65_536
ROW = b'{"expected":19,"seed":23,"result":null,"state":{"total":"19"}}\n'
NEXT_ROW = b'{"expected":19,"seed":24,"result":null,"state":{"total":"19"}}\n'
REPLAY_PATHS = {
    "runtime/tests/common/cell_snapshot.rs",
    "runtime/tests/sdk_scalar_readback.rs",
    "scripts/proofs/sdk-scalar-readback.mjs",
    "scripts/proofs/SDKScalarFrames.lean",
}


class ScalarReadback(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.path = Path(directory.name) / "readback.ndjson"
        cls.canonical = b"".join(
            (json.dumps(
                {"expected": expected, "seed": seed, "result": None,
                 "state": {"total": str(expected)}},
                separators=(",", ":"),
            ) + "\n").encode("ascii")
            for expected in range(256)
            for seed in range(256)
        )
        cls.path.write_bytes(cls.canonical)

    def setUp(self):
        CHECK["check_results"](self.path)

    def assert_rejected(self, altered, text="wrong scalar result or successor for 19, 23"):
        self.path.write_bytes(altered)
        try:
            with self.assertRaisesRegex(ValueError, text):
                CHECK["check_results"](self.path)
        finally:
            self.path.write_bytes(self.canonical)

    def test_reviewed_support_pins(self):
        host = CHECK["HOST"]
        expected = set(host["SUPPORT"]) | {host["SOURCE"], host["RETAINED"]} | REPLAY_PATHS
        self.assertEqual(set(CHECK["SUPPORT"]), expected)
        for name, pin in CHECK["SUPPORT"].items():
            with self.subTest(name=name):
                self.assertEqual(sha256((ROOT / name).read_bytes()).hexdigest(), pin)

        scratch = self.path.parent
        checked = {}
        tape_inputs = []
        with (patch.dict(CHECK["VERIFY"], check=checked.__setitem__),
              patch.dict(CHECK["TAPE"], check_inputs=tape_inputs.append)):
            CHECK["check_inputs"](scratch, runtime=True)
        self.assertEqual(tape_inputs, [scratch / "first"])
        for name, pin in CHECK["SUPPORT"].items():
            self.assertEqual(checked[ROOT / name], pin, name)
        self.assertEqual(sha256((ROOT / host["FRAME"]).read_bytes()).hexdigest(),
                         host["FRAME_SHA256"])
        directory = scratch / "scalar-conformance"
        self.assertEqual(checked[directory / "lean.jsonl"], CHECK["FRAMES"])
        for name, pin in CHECK["CLIENT"].items():
            self.assertEqual(checked[directory / "client" / name], pin, name)

    def test_retained_report(self):
        docs = ROOT / "docs/development"
        proof = (docs / "sdk-scalar-conformance.json").read_bytes()
        receipt = json.loads((docs / "sdk-scalar-registration-replay.json").read_bytes())
        report = CHECK["NAMED"]["retained"](ROOT / CHECK["RUNTIME"], CHECK, ROOT)
        self.assertEqual(report, {
            "schemaVersion": CHECK["NAMED"]["SCHEMA"],
            **{key: report[key] for key in CHECK["NAMED"]["IDENTITY"]},
            "operation": "TypedWitness.ScalarWitness.claim",
            "releaseCredit": False,
            "proofReportSha256": sha256(proof).hexdigest(),
            "rustTest": "generated_scalar_claim_abi_readback",
            "refusalTest": "generated_scalar_claim_rejects_each_wrong_witness",
            "clientSha256": CHECK["CLIENT"],
            "artifactSha256": receipt["artifactSha256"],
            "framesSha256": CHECK["FRAMES"],
            "count": COUNT,
            "resultsSha256": sha256(self.canonical).hexdigest(),
        })

    def test_exhaustive_canonical_stream(self):
        self.assertEqual(CHECK["check_results"](self.path), {
            "count": COUNT,
            "resultsSha256": sha256(self.canonical).hexdigest(),
        })

    def test_crossed_fields(self):
        for field, replacement in (
            (b'"expected":19', b'"expected":23'),
            (b'"seed":23', b'"seed":19'),
            (b'"result":null', b'"result":"19"'),
            (b'"total":"19"', b'"total":"23"'),
        ):
            with self.subTest(field=field):
                self.assert_rejected(self.canonical.replace(
                    ROW, ROW.replace(field, replacement), 1
                ))

    def test_noncanonical_types_and_encoding(self):
        for field, replacement in (
            (b'"expected":19', b'"expected":"19"'),
            (b'"seed":23', b'"seed":256'),
            (b'"total":"19"', b'"total":19'),
            (b'"total":"19"', b'"total":"019"'),
            (b'":19,"', b'":19, "'),
            (b"\n", b"\r\n"),
        ):
            with self.subTest(field=field, replacement=replacement):
                self.assert_rejected(self.canonical.replace(
                    ROW, ROW.replace(field, replacement), 1
                ))

    def test_reordered_rows(self):
        self.assert_rejected(self.canonical.replace(
            ROW + NEXT_ROW, NEXT_ROW + ROW, 1
        ))

    def test_exact_end_of_file(self):
        before_last, last = self.canonical[:-1].rsplit(b"\n", 1)
        incomplete = "incomplete run: wrong scalar result or successor for 255, 255"
        for change, altered, text in (
            ("missing row", before_last + b"\n", incomplete),
            ("missing LF", self.canonical[:-1], incomplete),
            ("extra row", self.canonical + last + b"\n", "extra scalar records"),
            ("blank line", self.canonical + b"\n", "extra scalar records"),
            ("trailing space", self.canonical + b" ", "extra scalar records"),
        ):
            with self.subTest(change=change):
                self.assert_rejected(altered, text)


if __name__ == "__main__":
    unittest.main()
