"""Check that a stale or new SDK bundle pin fails, without building a bundle."""
from pathlib import Path
import runpy
from types import SimpleNamespace
import unittest

CHECK = runpy.run_path(str(Path(__file__).with_name("check-bundle-pins.py")))
BUILT = {("replay_graph", "LIVE_GRAPH_OUTPUTS", "web/app.js"): "a" * 64,
         ("replay_corpus", "REPLAY_NODE_ADAPTER"): "b" * 64}


class BundlePins(unittest.TestCase):
    def test_equal_pins_pass(self):
        self.assertEqual(CHECK["differences"](dict(BUILT), BUILT), [])

    def test_each_stale_pin_is_named_with_the_built_value(self):
        for pin in BUILT:
            with self.subTest(pin=pin):
                line, = CHECK["differences"](BUILT | {pin: "c" * 64}, BUILT)
                self.assertIn(pin[1], line)
                self.assertIn(f"pinned {'c' * 64}, built {BUILT[pin]}", line)

    def test_a_new_output_without_a_pin_fails(self):
        chunk = ("replay_graph", "LIVE_GRAPH_OUTPUTS", "web/chunk-ABCDEFGH.js")
        line, = CHECK["differences"](BUILT, BUILT | {chunk: "d" * 64})
        self.assertIn("web/chunk-ABCDEFGH.js]: pinned nothing", line)

    def test_a_new_pin_fails_until_the_check_builds_it(self):
        corpus = SimpleNamespace(__name__="replay_corpus", REPLAY_NODE_ADAPTER="b" * 64,
                                 REPLAY_WASM="e" * 64, AUDIT_ARCHIVE="f" * 64)
        graph = SimpleNamespace(__name__="replay_graph", LIVE_GRAPH_NEW={"x": "9" * 64},
                                LIVE_GRAPH_OUTPUTS={"web/app.js": "a" * 64}, shared_graph=len)
        lines = CHECK["differences"](CHECK["pins"]((graph, corpus)), BUILT)
        self.assertEqual(len(lines), 2)
        self.assertIn("replay_corpus.REPLAY_WASM", lines[0])
        self.assertIn("replay_graph.LIVE_GRAPH_NEW[x]", lines[1])

    def test_only_the_exact_pending_difference_is_reported(self):
        line = "replay_graph.LIVE_GRAPH_SDK[binding]: pinned a, built b"
        changed = line + "c"
        waiting = {"sdk/typescript/test/replay_graph.py": {"step": "R5", "reason": line}}
        self.assertEqual(CHECK["unresolved"]([line, changed], waiting), [changed])
        self.assertEqual(CHECK["unresolved"]([line], {}), [line])

    def test_the_current_pins_are_read(self):
        current = CHECK["pins"]()
        self.assertIn(("replay_corpus", "REPLAY_BROWSER_ADAPTER"), current)
        self.assertIn(("replay_graph", "LIVE_GRAPH_SOURCES", "binding"), current)
        self.assertTrue(all(len(value) == 64 for value in current.values()))


if __name__ == "__main__":
    unittest.main()
