import re
import shlex
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class GuideClient(unittest.TestCase):
    def setUp(self):
        self.guide = (ROOT / "docs/guide/README.md").read_text()
        sdk = (ROOT / "sdk/typescript/README.md").read_text()
        self.example = sdk.partition("## Try the generated TypeScript client\n")[2].split("\n## ", 1)[0]

    def test_package_boundary(self):
        self.assertIn("does not pin another project", self.guide)
        self.assertIn("add an entry to an imported contract", self.guide)

    def test_owned_generation(self):
        self.assertIn("../../sdk/typescript/README.md#try-the-generated-typescript-client", self.guide)
        self.assertIn("../sdk/typescript/README.md#try-the-generated-typescript-client",
                      (ROOT / "docs/README.md").read_text())
        commands = [shlex.split(line) for line in self.example.splitlines()
                    if line.startswith(".lake/build/bin/noctium compile ")]
        self.assertIn([".lake/build/bin/noctium", "compile", "examples/Owned/Contract.lean",
                       "--bindings", "typescript", "--emit", "ledger", "--emit", "witness",
                       "--output", "build/experiments/owned-client"], commands)
        self.assertIn("build/experiments/owned-client/bindings/typescript", self.example)

    def test_offline_example(self):
        blocks = re.findall(r"```ts\n(.*?)\n```", self.example, re.S)
        self.assertEqual(len(blocks), 1)
        self.assertIn("beside `Mine.mint.ts`", self.example)
        code = blocks[0]
        self.assertIn('from "./Mine.mint.ts"', code)
        self.assertIn("schema.public.encode(", code)
        self.assertIn("connected.submit(input)", code)
        self.assertIn("encodeMint(new Uint8Array(32), -1n)", code)
        self.assertIn('error.code === "invalid_value"', code)
        self.assertIn("throw error", code)
        self.assertIn("client.ledger(runtime, bytes).balances.get(to)", code)
        self.assertIn("without Docker", self.guide)
        self.assertIn("serialized `ContractState`", self.example)
