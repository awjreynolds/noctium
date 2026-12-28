#!/usr/bin/env python3
"""Check how scripts/localnet10/runtime.mjs builds, binds and records a run, without a node."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
PROGRAM = "scripts/localnet10/runtime.mjs"
BUNDLER = "scripts/localnet10/bundle.mjs"
COINS = "scripts/localnet10/coins.mjs"
NODE_REASONS = "scripts/localnet10/node-reasons.mjs"
IDENTITY = "scripts/compiler_identity.py"
LIVE_TEST = "localnet::tests::real_rust_only_funded_deploy_and_call"
PROFILE = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
STACK = """import { spawnSync } from 'node:child_process';
import { appendFileSync } from 'node:fs';
export const checkout = process.env.CASE_CHECKOUT;
export const params = '/pinned/parameters';
const [mode, command, ...words] = process.argv.slice(2);
if (mode === 'run' && process.env.CASE_KILLED) {
  appendFileSync(process.env.CASE_LOG, '{"tool": "stack"}\\n');
  process.kill(process.pid, 'SIGKILL');
}
if (mode === 'run') process.exitCode = spawnSync(command, words, { stdio: 'inherit' }).status;
"""
TOOL = """#!{python}
import hashlib, json, os, pathlib, sys
name, words = pathlib.Path(sys.argv[0]).name, sys.argv[1:]
digest = lambda data: hashlib.sha256(data).hexdigest()
call = {{"tool": name, "words": words, "MIDNIGHT_PP": os.environ.get("MIDNIGHT_PP"),
        **{{k: v for k, v in os.environ.items() if k.startswith("NOCTIUM_TEST_")}}}}
if name == "lake":
    output = pathlib.Path(words[words.index("--output") + 1])
    output.mkdir()
    for file in ("noctium.json", "Counter.increment.zkir", "Counter.increment.impact.json",
                 "PrivateClaim.claim.zkir", "PrivateClaim.claim.impact.json"):
        (output / file).write_text(file)
elif "assemble" in words:
    recipe = json.loads(pathlib.Path(words[-2]).read_text())
    call["files"] = {{f["role"]: [f["name"], f["input"]] for f in recipe["files"]}}
    entries = [{{"role": f["role"], "sha256": digest(pathlib.Path(f["input"]).read_bytes())}}
               for f in recipe["files"]]
    for entry in entries:
        if entry["role"] == os.environ.get("CASE_CHANGED_ROLE"):
            entry["sha256"] = "0" * 64
    call["compiler"] = [recipe["schemaVersion"], recipe["compilerDigest"]]
    manifest = json.dumps({{"entries": entries}}).encode()
    bundle = pathlib.Path(words[-1])
    bundle.mkdir()
    (bundle / "manifest.json").write_bytes(manifest)
    print(json.dumps({{"manifestSha256": digest(manifest)}}))
elif "--no-run" in words:
    print(json.dumps({{"reason": "compiler-artifact", "target": {{"name": "noctium_runtime"}},
                      "profile": {{"test": True}},
                      "executable": os.environ.get("CASE_TEST_BINARY", "/tmp/noctium-runtime-tests")}}))
elif "--ignored" in words:
    call["private"] = json.loads(pathlib.Path(call["NOCTIUM_TEST_PRIVATE_CONFIG"]).read_text())
    call["manifest"] = digest(
        (pathlib.Path(call["NOCTIUM_TEST_BUNDLE"]) / "manifest.json").read_bytes())
    if "CASE_NO_EVIDENCE" not in os.environ:
        evidence = {{"blocks": 2, "source": "x", "sourceSha256": "x", "circuitSha256": "x",
                    "commit": "x", "compilerDigest": "x"}}
        pathlib.Path(call["NOCTIUM_TEST_EVIDENCE"]).write_text(json.dumps(evidence))
with open(os.environ["CASE_LOG"], "a") as log:
    print(json.dumps(call), file=log)
if os.environ.get("CASE_FAILS", "no step") in " ".join([name, *words]):
    sys.exit(3)
"""
SCRIPT = """import { mkdirSync, writeFileSync } from 'node:fs';
const [, , output] = process.argv;
"""
FILES = {
    "scripts/localnet10/stack.mjs": STACK,
    "scripts/compiler_identity.py":
        "import json, sys\nprint('a' * 64 if sys.argv[1:2] == ['bundled'] else json.dumps({'compilerDigest': ' '.join(sys.argv[1:])}))\n",
    "scripts/zkir/bootstrap-native.mjs":
        SCRIPT + "mkdirSync(output); writeFileSync(`${output}/build-manifest.json`, 'zkir');\n",
    "scripts/zkir/claim-config.mjs": SCRIPT + "writeFileSync(output, '{\"secret\": \"claim\"}');\n",
    "examples/midnight/Counter.lean": "counter source",
    "examples/PrivateClaim.lean": "claim source",
    PROFILE: "profile",
    "runtime/include/noctium_native.h": "header",
    ".gitignore": "build/\n",
}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


class CostTables(unittest.TestCase):
    def test_localnet_executions_use_chain_parameters(self):
        suites = sorted((ROOT / "runtime/tests").glob("*_localnet.rs"))
        self.assertIn(ROOT / "runtime/tests/private_record_stage_localnet.rs", suites)
        for suite in suites:
            with self.subTest(suite=suite.name):
                self.assertNotRegex(suite.read_text(), r"\bINITIAL_PARAMETERS\b")


class Runtime(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        folder = Path(directory.name).resolve()
        self.root, self.tools, self.log = folder / "root", folder / "tools", folder / "log"
        for name, text in FILES.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        for name in (PROGRAM, BUNDLER, "scripts/cargo_target.py", "runtime/Cargo.toml"):
            shutil.copy(ROOT / name, self.root / name)
        self.tools.mkdir()
        for name in ("lake", "cargo"):
            (self.tools / name).write_text(TOOL.format(python=sys.executable))
            (self.tools / name).chmod(0o755)
        self.git("init", "--quiet")
        self.git("add", ".")
        self.git("-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c",
                 "commit.gpgsign=false", "commit", "--quiet", "--no-verify", "-m", "one")

    def git(self, *words):
        return subprocess.run(["git", *words], cwd=self.root, check=True, capture_output=True,
                              text=True).stdout.strip()

    def run_program(self, *words, **case):
        environment = {**os.environ, "PATH": f"{self.tools}:{os.environ['PATH']}",
                       "CASE_CHECKOUT": str(self.root), "CASE_LOG": str(self.log), **case}
        return subprocess.run(["node", str(self.root / PROGRAM), *words], env=environment,
                              capture_output=True, text=True, check=False, timeout=60)

    def calls(self):
        return [json.loads(line) for line in self.log.read_text().splitlines()]

    def assert_refused(self, reason, result):
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(reason, result.stderr)
        self.assertEqual(result.stdout, "")

    def assert_no_work_left(self):
        self.assertEqual(list((self.root / "build/experiments/l10").iterdir()), [])

    def test_a_run_records_the_commit_the_source_and_the_circuit_of_the_compiler(self):
        for words, source, entry, private in (
                ([], "examples/midnight/Counter.lean", "Counter.increment",
                 {"inputs": {}, "state": {}}),
                (["counter"], "examples/midnight/Counter.lean", "Counter.increment",
                 {"inputs": {}, "state": {}}),
                (["claim"], "examples/PrivateClaim.lean", "PrivateClaim.claim",
                 {"secret": "claim"})):
            with self.subTest(words=words):
                self.log.unlink(missing_ok=True)
                result = self.run_program(*words)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(json.loads(result.stdout), {
                    "source": source, "sourceSha256": sha256((self.root / source).read_bytes()),
                    "circuitSha256": sha256(f"{entry}.zkir".encode()),
                    "commit": self.git("rev-parse", "HEAD"), "blocks": 2,
                    "compilerDigest": f"built {source} {PROFILE}"})
                compiled, *cargo = self.calls()
                for call in cargo:
                    self.assertIn("--features localnet", " ".join(call["words"]))
                *_, assembled, live = cargo
                self.assertIn(source, compiled["words"])
                self.assert_bundle(assembled, source, entry)
                self.assertEqual(live["private"], private)
                self.assertEqual(live["NOCTIUM_TEST_MANIFEST_SHA256"], live["manifest"])
                self.assert_no_work_left()

    def assert_bundle(self, call, source, entry):
        work = call["words"][-1].removesuffix("/bundle")
        header = "noctium_native.h"
        self.assertEqual(call["compiler"], [2, f"built {source} {PROFILE}"])
        self.assertEqual(call["files"], {
            "source": [source, f"{self.root}/{source}"],
            "profile": ["target.json", f"{self.root}/{PROFILE}"],
            "metadata": ["noctium.json", f"{work}/compiled/noctium.json"],
            "abi": [header, f"{self.root}/runtime/include/{header}"],
            "toolchain": ["native-zkir.json", f"{work}/zkir/build-manifest.json"],
            "circuit": [f"{entry}.zkir", f"{work}/compiled/{entry}.zkir"],
            "plan": [f"{entry}.impact.json", f"{work}/compiled/{entry}.impact.json"]})

    def test_the_live_test_and_the_bundler_use_the_pinned_parameters(self):
        self.assertEqual(self.run_program().returncode, 0)
        *_, assembled, live = self.calls()
        self.assertEqual(live["words"][-5:],
                         [LIVE_TEST, "--", "--ignored", "--exact", "--nocapture"])
        for value in (assembled["MIDNIGHT_PP"], live["MIDNIGHT_PP"],
                      live["NOCTIUM_TEST_PARAMETER_CACHE"]):
            self.assertEqual(value, "/pinned/parameters")

    def test_profile_override_stops_standalone_recording_before_build(self):
        for words in ([], ["prepare", str(self.root / "build")]):
            with self.subTest(words=words):
                result = self.run_program(*words, CARGO_PROFILE_DEV_OPT_LEVEL="0")
                self.assert_refused("CARGO_PROFILE_DEV_OPT_LEVEL", result)
                self.assertFalse(self.log.exists())

    def test_a_changed_tracked_file_is_refused_before_anything_is_built(self):
        source = self.root / "examples/PrivateClaim.lean"
        source.write_text("changed")
        self.assert_refused("Commit these changes before a recorded run", self.run_program())
        self.assertFalse(self.log.exists())
        self.assert_no_work_left()

    def test_a_file_that_changes_after_the_build_is_refused(self):
        self.prepared("counter")
        (self.root / "examples/PrivateClaim.lean").write_text("changed")
        self.assert_refused("Commit these changes before a recorded run",
                            self.run_program("submit", str(self.work), "counter"))
        self.assertEqual(self.calls(), [])

    def prepared(self, name):
        self.work = self.root / "build/work"
        self.work.mkdir(parents=True)
        self.assertEqual(self.run_program("prepare", str(self.work), name).returncode, 0)
        self.assertEqual([call["tool"] for call in self.calls()], ["lake", "cargo", "cargo"])
        self.log.write_text("")

    def test_prepare_and_submit_are_separate_steps_on_one_folder(self):
        self.prepared("claim")
        result = self.run_program("submit", str(self.work), "claim")
        self.assertEqual(json.loads(result.stdout)["source"], "examples/PrivateClaim.lean")
        self.assertEqual(len(self.calls()), 2)

    def test_a_bundle_with_another_circuit_gives_no_record(self):
        self.assert_refused("The circuit in the bundle is not the output of the compiler",
                            self.run_program(CASE_CHANGED_ROLE="circuit"))
        self.assert_no_work_left()

    def test_a_failed_step_fails_the_run_without_a_record(self):
        for step in ("lake exe", "build --locked", "--no-run", "assemble", LIVE_TEST):
            with self.subTest(step=step):
                self.assert_refused("Command failed", self.run_program(CASE_FAILS=step))
                self.assertIn(step, " ".join([self.calls()[-1]["tool"],
                                              *self.calls()[-1]["words"]]))
                self.assert_no_work_left()

    def test_a_killed_run_fails_without_a_record(self):
        result = self.run_program(CASE_KILLED="1")
        self.assertEqual((result.returncode, result.stdout, result.stderr), (1, "", ""))
        self.assertEqual([call["tool"] for call in self.calls()],
                         ["lake", "cargo", "cargo", "stack"])
        self.assert_no_work_left()

    def test_a_live_test_that_ran_nothing_gives_no_record(self):
        self.assert_refused("evidence.json", self.run_program(CASE_NO_EVIDENCE="1"))
        self.assert_no_work_left()

    def test_unknown_words_are_refused_before_anything_is_built(self):
        for words in (["mint"], ["prepare"], ["submit"], ["submit", "claim"], ["counter", "x"]):
            with self.subTest(words=words):
                self.assert_refused("Usage: node scripts/localnet10/runtime.mjs",
                                    self.run_program(*words))
        self.assertFalse(self.log.exists())


COIN_STACK = """export const checkout = process.env.CASE_CHECKOUT;
export const params = '/pinned/parameters';
export const endpoints = { node: 'node' };
export const nodeLog = async () => '';
export const rpc = async (method) => method;
"""
class NodeReasons(unittest.TestCase):
    def test_wait_for_all_reasons_and_still_reject_conflicts(self):
        script = """
import assert from 'node:assert/strict';
import { addNodeReasons } from './scripts/localnet10/node-reasons.mjs';
const refused = 'Rejected transaction abc from mempool: invalid';
const partial = 'Non guaranteed part of the transaction failed tx_hash = [Ok([10])], segments = [failed]';
const report = () => ({calls: [{operation: 'send', identifiers: ['0a'], expectedReason: 'failed'}],
                       refusals: [{case: 'duplicate', refusedTransaction: 'abc', expectedReason: 'invalid'}]});
for (const first of [partial, refused]) {
  const run = report();
  let reads = 0;
  await addNodeReasons(run, async () => ++reads === 1 ? first : [partial, refused].join('\\n'));
  assert.equal(reads, 2);
  assert.equal(run.calls[0].nodeReason, 'failed');
  assert.equal(run.refusals[0].nodeReason, 'invalid');
}
for (const [lines, reason] of [
  [[partial], /duplicate: the node logged no reason/],
  [[refused], /send: the node logged no reason/],
  [[partial, refused + ' extra'], /duplicate: the node logged.*extra/s],
  [[partial, refused, refused + ' extra'], /more than one reason/],
  [[partial, refused, refused.replace('abc', 'xyz')], /also refused xyz/],
]) {
  await assert.rejects(addNodeReasons(report(), async () => lines.join('\\n'), 0.1), reason);
}
"""
        subprocess.run(["node", "--input-type=module", "-e", script], cwd=ROOT, check=True)


class Coins(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        folder = Path(directory.name).resolve()
        self.root, self.work, self.log = folder / "root", folder / "work", folder / "log"
        self.test_binary = folder / "tools/coin-test"
        self.args = folder / "args"
        self.config = json.loads((ROOT / "scripts/localnet10/coin-run.json").read_bytes())
        for name in (COINS, "scripts/localnet10/coin-receipt.mjs", NODE_REASONS, BUNDLER,
                     "scripts/cargo_target.py", "runtime/Cargo.toml",
                     "scripts/localnet10/coin-run.json", "scripts/localnet10/service-release.mjs",
                     "midnight-releases.json"):
            self.write(self.root / name, (ROOT / name).read_text())
        self.write(self.root / PROFILE, json.dumps({
            "name": "midnight-ledger-10-zkir-4.0.0-rc.2-target",
            "ledger": "midnight-ledger-10-zkir-4.0.0-rc.2",
        }))
        self.write(self.root / "scripts/localnet10/coin_readiness.py",
                   "import json\nprint(json.dumps({'status': 'sealed', 'artifacts': 24}))\n")
        self.write(self.root / "scripts/localnet10/stack.mjs", COIN_STACK)
        self.write(self.root / "tests/CoinClaims.lean", "coin source")
        self.write(self.root / "scripts/identity.py", (ROOT / IDENTITY).read_text())
        self.write(self.root / "scripts/compiler_fixture.py", (ROOT / "tests/compiler_fixture.py").read_text())
        self.write(self.root / IDENTITY, """import sys
from pathlib import Path
import identity
from compiler_fixture import inputs
identity.emission_inputs = inputs
if sys.argv[1] != "bundled":
    sys.exit("expected bundle check")
print(identity.bundled_compiler(Path.cwd(), {name: name for name in sys.argv[2:]}))
""")
        self.write(self.root / "docs/development/kept", "")
        for name in ("Noctium/IR.lean", "Noctium.lean", "NoctiumMain.lean", "lakefile.lean",
                     "lake-manifest.json", "lean-toolchain"):
            self.write(self.root / name, name)
        self.git("init", "--quiet")
        self.git("add", ".")
        self.git("-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c",
                 "commit.gpgsign=false", "commit", "--quiet", "--no-verify", "-m", "one")
        identity = runpy.run_path(str(ROOT / IDENTITY))
        fixture = runpy.run_path(str(ROOT / "tests/compiler_fixture.py"))
        with fixture["inventory"](identity):
            self.compiler = identity["compiler_digest"](self.root, "HEAD", self.config["source"])
        self.work.mkdir(parents=True)
        self.write(self.work / "compiled/noctium.json", "metadata")
        manifests = {}
        for contract, entries in self.config["contracts"].items():
            for entry in entries:
                label = f"{contract}.{entry}"
                bundle = self.work / f"bundles/{entry}"
                payloads = []
                for role in ("source", "profile", "metadata", "abi", "toolchain", "circuit", "plan",
                             "proverKey", "verifierKey"):
                    suffix = ".zkir" if role == "circuit" else ".impact.json" if role == "plan" else ""
                    name = f"{label}{suffix}" if suffix else {
                        "source": self.config["source"], "profile": "target.json", "metadata": "noctium.json",
                        "abi": "noctium_native.h", "toolchain": "native-zkir.json",
                        "proverKey": "prover.key", "verifierKey": "verifier.key",
                    }[role]
                    data = name.encode()
                    path = f"{role}.bin"
                    self.write(bundle / path, data.decode())
                    if role in {"circuit", "plan"}:
                        self.write(self.work / f"compiled/{name}", data.decode())
                    payloads.append({"role": role, "name": name, "path": path, "size": len(data),
                                     "sha256": hashlib.sha256(data).hexdigest()})
                manifest = json.dumps({
                    "schemaVersion": 2,
                    "kind": "noctium-public-entrypoint-bundle",
                    "profile": "midnight-ledger-10-zkir-4.0.0-rc.2-target",
                    "ledgerRevision": "ledger",
                    "zkirRevision": "zkir",
                    "compiler": {"sourceDigest": self.compiler, "implementation": "i", "toolchain": "t"},
                    "stages": [],
                    "entries": payloads,
                })
                self.write(bundle / "manifest.json", manifest)
                manifests[entry] = hashlib.sha256(manifest.encode()).hexdigest()
        self.write(self.work / "manifests.json", json.dumps(manifests))
        by_name = {f"{contract}.{entry}": (contract, entry)
                   for contract, entries in self.config["contracts"].items() for entry in entries}
        partials = set(self.config["partialCalls"])
        applied = [label for label in by_name if label not in partials]
        take = applied.pop(applied.index("CoinInbox.take"))
        applied.insert(applied.index("CoinRelay.passOn") + 1, take)
        applied.extend(applied[:7])
        pair_id = f"{10_000:064x}"
        pair_hash = f"{20_000:064x}"
        height = 0
        calls = []
        for label in applied + list(self.config["partialCalls"]):
            contract, entry = by_name[label]
            if label in {"CoinRelay.passOn", "CoinInbox.take"}:
                txid, block_hash, block_height = pair_id, pair_hash, 10_000
            else:
                height += 1
                txid, block_hash, block_height = f"{height:064x}", f"{height + 100:064x}", height
            calls.append({
                "contract": contract,
                "operation": entry,
                "result": "applied before the checkpoint only" if label in partials else "applied",
                "state": "as expected",
                "finality": {"transactionId": txid, "blockHash": block_hash, "blockHeight": block_height,
                             "finalizedHash": block_hash},
            })
        refusals = [{"refusedTransaction": f"{index:064x}", "answer": {"message": "Invalid Transaction"},
                     "contractStateAndCoins": "unchanged", "nodeReason": "refused"}
                    for index in range(1, self.config["refusals"] + 1)]
        self.write(folder / "report", json.dumps({"calls": calls, "refusals": refusals}) + "\n")
        self.write(folder / "tools/cargo", TOOL.format(python=sys.executable))
        (folder / "tools/cargo").chmod(0o755)
        self.write(self.test_binary, "#!/bin/sh\nprintf '%s\\n' \"$@\" > \"$CASE_ARGS\"\ncat \"$CASE_REPORT\"\n")
        self.test_binary.chmod(0o755)
        self.environment = {**os.environ, "PATH": f"{folder / 'tools'}:{os.environ['PATH']}",
                            "CASE_CHECKOUT": str(self.root), "CASE_LOG": str(self.log),
                            "CASE_REPORT": str(folder / "report"), "CASE_TEST_BINARY": str(self.test_binary),
                            "CASE_ARGS": str(self.args)}

    def write(self, path, text):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def git(self, *words):
        subprocess.run(["git", *words], cwd=self.root, check=True, capture_output=True)

    def test_changed_manifest_or_artifact_cannot_enter_the_receipt(self):
        for file, reason in (("bundles/credit/manifest.json", "Changed manifest for CoinClaims.credit"),
                             ("compiled/CoinClaims.credit.zkir", "Wrong circuit for CoinClaims.credit"),
                             ("compiled/CoinClaims.credit.impact.json", "Wrong plan for CoinClaims.credit")):
            path = self.work / file
            with self.subTest(file=file):
                original = path.read_text()
                self.write(path, original + " ")
                try:
                    result = self.submit()
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(reason, result.stderr)
                    self.assertFalse((self.root / "docs/development/coin-claims-localnet-receipt-v2.json").exists())
                finally:
                    self.write(path, original)

    def submit(self):
        return subprocess.run(["node", str(self.root / COINS), "submit", str(self.work), str(self.test_binary)],
                              env=self.environment, capture_output=True, text=True, check=False,
                              timeout=60)

    def test_submit_runs_the_exact_prepared_test_binary(self):
        result = self.submit()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.args.read_text().splitlines(), [
            self.config["test"], "--ignored", "--exact", "--nocapture",
        ])
        record = json.loads((self.root / "docs/development/coin-claims-localnet-receipt-v2.json").read_bytes())
        self.assertEqual(record["compilerDigest"], self.compiler)
        self.assertEqual(len(record["calls"]), self.config["calls"])
        self.assertEqual(len(record["refusals"]), self.config["refusals"])

    def test_a_failed_test_binary_does_not_write_a_record(self):
        self.write(self.test_binary, "#!/bin/sh\nexit 4\n")
        self.test_binary.chmod(0o755)
        result = self.submit()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("coin test binary exited with 4", result.stderr)
        self.assertFalse((self.root / "docs/development/coin-claims-localnet-receipt-v2.json").exists())

    def test_the_record_uses_the_node_ledger_from_the_release_list(self):
        path = self.root / "midnight-releases.json"
        data = json.loads(path.read_bytes())
        node = next(item for item in data["releases"] if item["name"] == "node")
        node["ledger"] = "changed"
        self.write(path, json.dumps(data))
        self.git("-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c",
                 "commit.gpgsign=false", "commit", "-am", "change ledger", "--quiet", "--no-verify")
        result = self.submit()
        self.assertEqual(result.returncode, 0, result.stderr)
        record = self.root / "docs/development/coin-claims-localnet-receipt-v2.json"
        self.assertEqual(json.loads(record.read_bytes())["node"]["ledger"], "changed")


class PersistentRecoveryTrace(unittest.TestCase):
    CHECK = staticmethod(runpy.run_path(str(ROOT / "scripts/persistent-local-recovery.py"))["check_dispatches"])
    EXPECTED = {"first call": "a", "second call": "b", "third call": "c"}

    def refused(self, trace, message):
        with self.assertRaisesRegex(SystemExit, message):
            self.CHECK(trace, self.EXPECTED)

    def test_each_original_needs_exactly_one_forwarded_submission(self):
        self.CHECK(["b", "a", "c"], self.EXPECTED)
        for name, digest in self.EXPECTED.items():
            rest = [value for value in self.EXPECTED.values() if value != digest]
            self.refused(rest, f"forwarded the {name} 0 times")
            self.refused([*rest, digest, digest], f"forwarded the {name} 2 times")
        self.refused(["a", "b", "c", "d"], "unknown transactions")


if __name__ == "__main__":
    unittest.main()
