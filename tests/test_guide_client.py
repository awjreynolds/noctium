import json
import shlex
import shutil
import subprocess
import tempfile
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

    @classmethod
    def setUpClass(cls):
        work = ROOT / "build/experiments"
        work.mkdir(parents=True, exist_ok=True)
        output = Path(cls.enterClassContext(tempfile.TemporaryDirectory(dir=work)))
        subprocess.run([ROOT / ".lake/build/bin/noctium", "compile", "examples/Owned/Contract.lean",
                        "--bindings", "typescript", "--emit", "ledger", "--emit", "witness",
                        "--output", output], cwd=ROOT, check=True)
        modules = output / "node_modules/@noctium"
        modules.mkdir(parents=True)
        (modules / "sdk").symlink_to(ROOT / "sdk/typescript")
        cls.folder = output / "bindings/typescript"

    def test_owned_generation(self):
        self.assertIn("../../sdk/typescript/README.md#try-the-generated-typescript-client", self.guide)
        self.assertIn("../sdk/typescript/README.md#try-the-generated-typescript-client",
                      (ROOT / "docs/README.md").read_text())
        self.assertTrue((self.folder / "Mine.mint.ts").is_file())
        compile_lines = [shlex.split(line) for line in self.example.splitlines()
                         if line.startswith(".lake/build/bin/noctium compile ")]
        self.assertEqual(compile_lines, [[".lake/build/bin/noctium", "compile", "examples/Owned/Contract.lean",
                                         "--bindings", "typescript", "--emit", "ledger", "--emit", "witness",
                                         "--output", "build/experiments/owned-client"]])
        commands = [shlex.split(line) for line in self.example.splitlines() if line.startswith(("cp ", "node "))]
        destination = "build/experiments/owned-client/bindings/typescript/"
        self.assertEqual(commands, [["cp", "sdk/typescript/examples/owner.mts", destination],
                                    ["node", destination + "owner.mts"]])

    def test_offline_example(self):
        sdk = ROOT / "sdk/typescript"
        tsc = sdk / "node_modules/.bin/tsc"
        folder = self.folder
        source = shutil.copy(sdk / "examples/owner.mts", folder)
        subprocess.run([tsc, "-p", sdk], check=True)
        subprocess.run([tsc, "--module", "NodeNext", "--target", "ES2022", "--noEmit",
                        "--allowImportingTsExtensions", "--strict", "--typeRoots",
                        sdk / "node_modules/@types", source], cwd=folder, check=True)
        answer = subprocess.check_output(["node", source], cwd=folder, text=True)
        self.assertEqual(json.loads(answer), {"code": "invalid_value"})
        subprocess.run(["node", "--input-type=module", "-e", """
            import assert from "node:assert/strict"
            import {SdkError, protocolVersions} from "@noctium/sdk"
            import {binding, client} from "./Mine.mint.ts"
            import {ContractRefusal, mint} from "./owner.mts"
            const to = new Uint8Array(32)
            const input = {public: {to, amount: 1n}, private: {secret: to}, witnesses: {}}
            let calls = 0
            let error = new SdkError("uncertain", "a".repeat(64))
            const capabilities = ["transact"]
            const app = client({...protocolVersions, binding, capabilities}, capabilities, {
              deploy: () => assert.fail("unexpected deployment"),
              async submit() { calls++; throw error }
            })
            assert.deepEqual(await mint(app, {...input, public: {to, amount: -1n}}), {code: "invalid_value"})
            assert.equal(calls, 0)
            assert.deepEqual(await mint(app, input), {code: "uncertain", attemptId: error.attemptId})
            assert.equal(calls, 1)
            error = new ContractRefusal("supply overflow")
            assert.deepEqual(await mint(app, input), {code: "contract_refused", message: "supply overflow"})
            for (error of [new SdkError("provider_failed"), new SdkError("invalid_value"), Error("not the owner")])
              await assert.rejects(mint(app, input), reason => reason === error)
        """], cwd=folder, check=True)



if __name__ == "__main__":
    unittest.main()
