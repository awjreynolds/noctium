import contextlib
import hashlib
import io
from pathlib import Path
import runpy
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/check-development-node.py"))
METADATA = b"\x01\x00\x00\x00runtime metadata meta\x10"
RUNTIME = {"code": "ab" * 32, "metadata": hashlib.sha256(METADATA).hexdigest()}


def node(heights=("0x0", "0x1"), **changed):
    heights = iter(heights)
    answers = {
        "chain_getBlockHash": "0x" + CHECK["CHAIN"]["GENESIS"],
        "chain_getFinalizedHead": "0xhead",
        "state_getStorageHash": "0x" + RUNTIME["code"],
        "state_call": "0x01fecf0900" + (b"meta\x10" + METADATA).hex(),
        **changed,
    }

    def call(method, *params):
        calls.append((method, *params))
        if method == "chain_getHeader":
            return {"number": next(heights)}
        if isinstance(answers[method], Exception):
            raise answers[method]
        return answers[method]
    calls = call.calls = []
    return call


class DevelopmentNode(unittest.TestCase):
    def setUp(self):
        clock = patch.object(CHECK["time"], "sleep")
        self.sleep = clock.start()
        self.addCleanup(clock.stop)
        runtime = patch.dict(CHECK["CHAIN"], {"RUNTIME": RUNTIME})
        runtime.start()
        self.addCleanup(runtime.stop)

    def test_the_listed_node_with_a_finalized_block_is_accepted(self):
        call = node()
        self.assertEqual(CHECK["check"](call), 1)
        finalized = [("chain_getFinalizedHead",), ("chain_getHeader", "0xhead")]
        self.assertEqual(call.calls, [
            ("chain_getBlockHash", 0),
            ("chain_getFinalizedHead",),
            ("state_getStorageHash", "0x3a636f6465", "0xhead"),
            ("state_call", "Metadata_metadata_at_version", "0x10000000", "0xhead"),
            *finalized, *finalized,
        ])
        self.sleep.assert_called_once_with(2)

    def test_each_difference_names_its_stage(self):
        other = "0x" + "cd" * 32
        old_metadata = "0x" + (b"meta\x0f" + METADATA).hex()
        changed_metadata = "0x" + (b"meta\x10" + METADATA + b"\x00").hex()
        for method, answer, message in (
            ("chain_getBlockHash", other, "^genesis: expected 0x1a98.*found 0xcdcd"),
            ("chain_getBlockHash", None, "^genesis: .*found None"),
            ("chain_getBlockHash", TimeoutError(), "^genesis: the node gave no usable answer"),
            ("state_getStorageHash", other, "^runtime code: expected 0xabab.*found 0xcdcd"),
            ("state_getStorageHash", KeyError("result"), "^runtime code: the node gave no"),
            ("state_call", changed_metadata, "^metadata: expected "),
            ("state_call", old_metadata, "^metadata: .*no version 16 metadata"),
            ("state_call", None, "^metadata: the node gave no usable answer"),
        ):
            with self.subTest(method=method, answer=answer):
                call = node(**{method: answer})
                with self.assertRaisesRegex(CHECK["Refused"], message):
                    CHECK["check"](call)
                self.assertNotIn("chain_getHeader", [item[0] for item in call.calls])

    def test_a_node_that_finalizes_nothing_is_stopped_at_the_limit(self):
        with patch.object(CHECK["time"], "monotonic", side_effect=[0, 179, 180]):
            with self.assertRaisesRegex(
                    CHECK["Refused"], "^finalized block: none after 180 seconds$"):
                CHECK["check"](node(heights=["0x0"] * 3))
        self.sleep.assert_called_once_with(2)

    def test_the_program_fails_with_the_stage_of_the_started_node(self):
        def started(error=None):
            @contextlib.contextmanager
            def disposable_node():
                if error:
                    raise error
                yield "endpoint"
            return disposable_node
        genesis = RuntimeError("disposable node returned an unexpected genesis")
        for start, call, message in (
            (started(genesis), node(), "refused before compiling. .*unexpected genesis"),
            (started(), node(state_getStorageHash="0x00"), "refused.* runtime code: expected"),
        ):
            with self.subTest(message=message), patch.object(sys, "argv", ["check"]), \
                    patch.dict(CHECK["main"].__globals__,
                               {"disposable_node": start, "caller": lambda _, call=call: call}):
                with self.assertRaisesRegex(SystemExit, message):
                    CHECK["main"]()

    def test_a_failed_node_shows_its_state_and_the_end_of_its_log(self):
        started = {}

        @contextlib.contextmanager
        def node_of_the_replay(prefix, **options):
            started.update(options)
            yield "endpoint"
        with patch.object(CHECK["runpy"], "run_path",
                          return_value={"disposable_node": node_of_the_replay}):
            with CHECK["disposable_node"]() as endpoint:
                self.assertEqual(endpoint, "endpoint")
        self.assertIs(started["separate_relay_bridge"], True)
        with patch.object(CHECK["subprocess"], "run") as run:
            started["on_failure"]("container")
        state, log = [call.args[0] for call in run.call_args_list]
        self.assertEqual((state[:3], state[-1]), (["docker", "inspect", "--format"], "container"))
        self.assertIn("{{.State.ExitCode}}", state[3])
        self.assertEqual(log, ["docker", "logs", "--tail", "200", "container"])

    def test_the_program_reports_the_finalized_block(self):
        @contextlib.contextmanager
        def disposable_node():
            yield "endpoint"
        output = io.StringIO()
        with patch.object(sys, "argv", ["check"]), contextlib.redirect_stdout(output), \
                patch.dict(CHECK["main"].__globals__,
                           {"disposable_node": disposable_node, "caller": lambda _: node()}):
            CHECK["main"]()
        self.assertIn("block 1 finalized", output.getvalue())


if __name__ == "__main__":
    unittest.main()
