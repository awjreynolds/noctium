import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[1] / "scripts/proofs/check-sdk-inspect-frames.py"
SPEC = importlib.util.spec_from_file_location("check_sdk_inspect_frames", SCRIPT)
CHECKER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CHECKER)


class InspectFramesTests(unittest.TestCase):
    def write(self, directory, name, data):
        path = Path(directory) / name
        path.write_bytes(data)
        return path

    def check_small_stream(self, contents):
        frames = [
            b'[{"allowCall":false},{},{"initialAmount":"0","spent":false},{"amountResult":"0"}]\n',
            b'[{"allowCall":false},{},{"initialAmount":"0","spent":true},{"amountResult":"0"}]\n',
        ]
        with tempfile.TemporaryDirectory() as directory:
            path = self.write(directory, "trace.jsonl", contents)
            with patch.object(CHECKER, "expected_frames", return_value=iter(frames)):
                CHECKER.check(path)

    def test_accepts_canonical_stream(self):
        self.check_small_stream(
            b'[{"allowCall":false},{},{"initialAmount":"0","spent":false},{"amountResult":"0"}]\n'
            b'[{"allowCall":false},{},{"initialAmount":"0","spent":true},{"amountResult":"0"}]\n'
        )

    def test_expected_frames_follow_amount_allow_call_spent_order(self):
        frames = iter(CHECKER.expected_frames())
        self.assertEqual(next(frames), b'[{"allowCall":false},{},{"initialAmount":"0","spent":false},{"amountResult":"0"}]\n')
        self.assertEqual(next(frames), b'[{"allowCall":false},{},{"initialAmount":"0","spent":true},{"amountResult":"0"}]\n')
        self.assertEqual(next(frames), b'[{"allowCall":true},{},{"initialAmount":"0","spent":false},{"amountResult":"0"}]\n')
        self.assertEqual(next(frames), b'[{"allowCall":true},{},{"initialAmount":"0","spent":true},{"amountResult":"0"}]\n')

    def test_rejects_missing_second_stream_content(self):
        with tempfile.TemporaryDirectory() as directory:
            first = self.write(directory, "lean.jsonl", b"ok\n")
            second = self.write(directory, "sdk.jsonl", b"")
            with patch.object(CHECKER, "expected_frames", return_value=[b"ok\n"]):
                with self.assertRaisesRegex(SystemExit, "sdk.jsonl: line 1"):
                    CHECKER.main([first, second])

    def test_rejects_crossed_frames(self):
        with self.assertRaisesRegex(ValueError, "line 1"):
            self.check_small_stream(
                b'[{"allowCall":false},{},{"initialAmount":"0","spent":true},{"amountResult":"0"}]\n'
                b'[{"allowCall":false},{},{"initialAmount":"0","spent":false},{"amountResult":"0"}]\n'
            )

    def test_rejects_malformed_frame(self):
        with self.assertRaisesRegex(ValueError, "line 1"):
            self.check_small_stream(b'{"allowCall":false}\n')

    def test_rejects_missing_frame(self):
        with self.assertRaisesRegex(ValueError, "line 2"):
            self.check_small_stream(
                b'[{"allowCall":false},{},{"initialAmount":"0","spent":false},{"amountResult":"0"}]\n'
            )

    def test_rejects_extra_frame(self):
        with self.assertRaisesRegex(ValueError, "extra frame"):
            self.check_small_stream(
                b'[{"allowCall":false},{},{"initialAmount":"0","spent":false},{"amountResult":"0"}]\n'
                b'[{"allowCall":false},{},{"initialAmount":"0","spent":true},{"amountResult":"0"}]\n'
                b'[]\n'
            )


if __name__ == "__main__":
    unittest.main()
