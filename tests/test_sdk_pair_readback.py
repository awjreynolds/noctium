"""Check both SDK pair routes against independent exhaustive byte fixtures."""

from hashlib import sha256
import json
from pathlib import Path
import runpy
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-pair-readback.py"))
COUNT = 131_072
TAGS = ("witness", "arguments")
WITNESS_ROW = (
    b'{"expected":14,"amount":7,"okay":false,"result":null,'
    b'"state":{"total":"14"},"callArguments":[]}\n'
)
ARGUMENTS_ROW = (
    b'{"expected":14,"amount":7,"okay":false,"result":{"amount":"14"},'
    b'"state":{"total":"14"},"callArguments":["7","0"]}\n'
)
ROWS = {"witness": WITNESS_ROW, "arguments": ARGUMENTS_ROW}


class PairReadback(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.path = Path(directory.name) / "readback.jsonl"
        cls.canonical = {}
        for tag in TAGS:
            witness = tag == "witness"
            cls.canonical[tag] = b"".join(
                (json.dumps({
                    "expected": expected,
                    "amount": amount,
                    "okay": okay,
                    "result": None if witness else {"amount": str(expected)},
                    "state": {"total": str(expected)},
                    "callArguments": [] if witness else [str(amount), str(int(okay))],
                }, separators=(",", ":")) + "\n").encode("ascii")
                for expected in range(256)
                for amount in range(256)
                for okay in (False, True)
            )

    def assert_rejected(self, tag, data, text):
        if tag in self.canonical:
            self.path.write_bytes(self.canonical[tag])
            CHECK["check_results"](self.path, tag)
        self.path.write_bytes(data)
        with self.assertRaisesRegex(ValueError, text):
            CHECK["check_results"](self.path, tag)

    def assert_row_rejected(self, tag, field, replacement):
        row = ROWS[tag]
        self.assertIn(field, row)
        self.assertIn(row, self.canonical[tag])
        self.assert_rejected(
            tag, self.canonical[tag].replace(row, row.replace(field, replacement), 1),
            f"wrong {tag} readback at 14, 7, 0",
        )

    def test_retained_reports(self):
        for tag, op in (("witness", "TypedWitness.PairWitness.claim"),
                        ("arguments", "TypedWitness.PairCallArguments.claim")):
            with self.subTest(tag=tag):
                spec = CHECK["PROFILES"][tag]
                report = CHECK["NAMED"]["retained"](ROOT / spec["RUNTIME"], spec, ROOT)
                self.assertEqual(report["operation"], op)
                self.assertIs(report["releaseCredit"], False)
                self.assertEqual(report["count"], COUNT)
                self.assertEqual(report["proofReportSha256"], sha256((ROOT / spec["RETAINED"]).read_bytes()).hexdigest())
                self.assertEqual(report["framesSha256"], CHECK["FRAMES"])
                self.assertEqual(report["resultsSha256"], sha256(self.canonical[tag]).hexdigest())
                self.assertEqual(report["clientSha256"], CHECK["CLIENT"])
                self.assertEqual(report["rustTests"], CHECK["CASES"])
                self.assertEqual(set(report["artifactSha256"]), {
                    "noctium.json", f"bindings/typescript/{op}.ts", f"{op}.impact.json",
                    f"{op}.witness.json", f"{op}.witness.control.json", f"{op}.zkir"})

    def test_common_support(self):
        for path in ("runtime/tests/sdk_pair_cell.rs", "runtime/tests/sdk_pair_readback.rs",
                     "runtime/src/collection_ffi.rs", "runtime/src/ledger_schema/record_values.rs",
                     "runtime/src/collection_ffi/opaque_marker_tests.rs",
                     "runtime/tests/common/cell_snapshot.rs",
                     "scripts/proofs/SDKPairFrames.lean", "scripts/proofs/sdk-pair-readback.mjs",
                     "scripts/proofs/build-sdk-pair-client.sh", "sdk/typescript/src/binding.ts",
                     "sdk/typescript/src/index.ts"):
            with self.subTest(path=path):
                self.assertEqual(CHECK["SUPPORT"][path], sha256((ROOT / path).read_bytes()).hexdigest())
        self.assertEqual(set(CHECK["CASES"]["sdk_pair_cell"]), {
            "reads_pair_claims_initial_and_written_uint8_bounds",
            "rejects_out_of_range_uint8_and_digest_mismatches",
            "rejects_malformed_pair_plan_bindings_and_schema_versions",
            "collection_size_requires_schema_two_without_shared_bindings"})
        self.assertEqual(set(CHECK["CASES"]["sdk_pair_readback"]), {
            "generated_pair_claims_abi_readback", "generated_pair_claims_reject_each_wrong_reply"})

    def test_exhaustive_canonical_streams(self):
        for tag in TAGS:
            with self.subTest(tag=tag):
                data = self.canonical[tag]
                self.path.write_bytes(data)
                self.assertEqual(CHECK["check_results"](self.path, tag), {
                    "count": COUNT,
                    "resultsSha256": sha256(data).hexdigest(),
                })

    def test_crossed_inputs_results_and_state(self):
        for tag in TAGS:
            for field, replacement in (
                (b'"expected":14', b'"expected":7'),
                (b'"amount":7', b'"amount":14'),
                (b'"total":"14"', b'"total":"7"'),
            ):
                with self.subTest(tag=tag, field=field):
                    self.assert_row_rejected(tag, field, replacement)
        self.assert_row_rejected("witness", b'"result":null', b'"result":{"amount":"14"}')
        self.assert_row_rejected("arguments", b'"amount":"14"', b'"amount":"7"')
        self.assert_row_rejected("arguments", b'"result":{"amount":"14"}', b'"result":null')

    def test_swapped_arguments_and_flags(self):
        for replacement in (b'["0","7"]', b'["7","1"]', b'["14","0"]', b'[7,0]', b'[]'):
            with self.subTest(replacement=replacement):
                self.assert_row_rejected("arguments", b'["7","0"]', replacement)
        self.assert_row_rejected("witness", b'"callArguments":[]', b'"callArguments":["7","0"]')
        for tag in TAGS:
            with self.subTest(tag=tag):
                self.assert_row_rejected(tag, b'"okay":false', b'"okay":true')

    def test_unexpected_route_or_tag(self):
        self.assert_rejected("arguments", self.canonical["witness"],
                             "wrong arguments readback at 0, 0, 0")
        self.assert_rejected("witness", self.canonical["arguments"],
                             "wrong witness readback at 0, 0, 0")
        self.assert_rejected("unknown", self.canonical["witness"], "unknown pair operation")
        self.assert_row_rejected("witness", b'"result":null', b'"route":"witness","result":null')

    def test_reordered_rows(self):
        for tag, row in ROWS.items():
            with self.subTest(tag=tag):
                next_row = row.replace(b'"okay":false', b'"okay":true').replace(
                    b'["7","0"]', b'["7","1"]'
                )
                self.assertIn(row + next_row, self.canonical[tag])
                altered = self.canonical[tag].replace(row + next_row, next_row + row, 1)
                self.assert_rejected(tag, altered, f"wrong {tag} readback at 14, 7, 0")

    def test_exact_end_of_file(self):
        for tag, data in self.canonical.items():
            before_last, last = data[:-1].rsplit(b"\n", 1)
            wrong_last = f"incomplete run: wrong {tag} readback at 255, 255, 1"
            for change, altered, text in (
                ("missing row", before_last + b"\n", wrong_last),
                ("missing LF", data[:-1], wrong_last),
                ("extra row", data + last + b"\n", f"extra {tag} records"),
                ("blank line", data + b"\n", f"extra {tag} records"),
                ("trailing space", data + b" ", f"extra {tag} records"),
            ):
                with self.subTest(tag=tag, change=change):
                    self.assert_rejected(tag, altered, text)


if __name__ == "__main__":
    unittest.main()
