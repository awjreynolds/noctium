"""Offline contract tests for the funded ConfidentialToken public adapter."""

import copy
import hashlib
import json
import os
from pathlib import Path
import runpy
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock


ROOT = Path(__file__).resolve().parents[1]
ADAPTER = runpy.run_path(str(ROOT / "scripts/proofs/replay-confidential-token-funded-public.py"))
DUST_CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-funded-mint-dust.py"))


def h(value):
    return f"{value:064x}"


def cargo_artifact(executable, name="noctium-bundle", kind="bin"):
    return json.dumps({"reason": "compiler-artifact",
                       "target": {"name": name, "kind": [kind]},
                       "executable": str(executable) if executable is not None else None})


def sample(expected=False):
    revision = "ab" * 20
    operations = []
    expected_operations = {}
    for index, role in enumerate(ADAPTER["OPERATION_ORDER"], 1):
        degree = {"caller": 9, "register": 13, "mint": 15}[role]
        operation = {
            "entrypoint": ADAPTER["OPERATIONS"][role][1],
            "compilerDigest": h(99),
            "manifestSha256": h(100 + index),
            "circuitSha256": h(110 + index),
            "impactSha256": h(120 + index),
            "profileSha256": "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871",
            "verifierSha256": h(130 + index),
            "k": degree,
            "srsSha256": ADAPTER["SRS"][degree],
        }
        operations.append(dict(operation, privateWitness="secret witness"))
        expected_operations[role] = operation

    token = h(1)
    caller = h(2)
    chain = {
        "networkId": "undeployed",
        "genesis": ADAPTER["GENESIS"],
        "profile": ADAPTER["PROFILE_NAME"],
        "specVersion": 3_000_000,
        "transactionVersion": 4,
    }
    heights = (7, 10, 14, 18)
    names = ADAPTER["RECEIPT_ORDER"]
    events = ADAPTER["RECEIPT_EVENTS"]
    addresses = (token, caller, token, caller)
    receipts = {}
    extrinsics = {}
    for index, (name, event, height, address) in enumerate(
            zip(names, events, heights, addresses, strict=True), 1):
        encoded = bytes([index, index + 1, index + 2])
        ext_hash = hashlib.blake2b(encoded, digest_size=32).hexdigest()
        block_hash = h(200 + index)
        receipt = {
            "event": event,
            "chain": chain,
            "inclusionHash": block_hash,
            "inclusionHeight": height,
            "finalizedHash": block_hash,
            "finalizedHeight": height,
            "extrinsicBlake2b256": ext_hash,
            "extrinsicIndex": 0,
            "transactionId": h(300 + index),
            "intentId": h(400 + index),
            "contractAddress": address,
            "stateSha256": h(500 + index),
            "secondaryStateSha256": {token: h(600)} if name == "claimMintAndMint" else {},
            "ledgerParametersSha256": h(700 + index),
            "privateOwnerFrame": "secret frame",
        }
        receipts[name] = receipt
        extrinsics[block_hash] = "0x" + encoded.hex()

    raw = {
        "version": 1,
        "runtimeCode": h(800),
        "metadataFingerprint": h(801),
        "operations": operations,
        "deployments": [
            dict(slot=slot, contractAddress=receipts[name]["contractAddress"],
                 entrypoint=op["entrypoint"], profileSha256=op["profileSha256"],
                 verifierSha256=op["verifierSha256"], intentId=receipts["claimMintAndMint"]["intentId"],
                 stateSha256=receipts[name]["stateSha256"])
            for slot, (name, op) in enumerate((("deployCaller", operations[0]),
                                               ("deployToken", operations[2])))
        ],
        "receipts": receipts,
        "ownerMessage": "private message",
    }
    return raw, expected_operations, revision, extrinsics


class FundedPublicAdapterTest(unittest.TestCase):
    def test_owner_replay_requires_both_exact_markers_and_success(self):
        check = runpy.run_path(str(ROOT / "scripts/proofs/check-owner-mint-fields.py"))["main"]
        typed = b"Lean/Rust mint case: 317 rows, 300 fields, 75 skips\n"
        linked = b"linked mint: rebuilt both headers and 300 verified fields, parent and opening controls passed\n"
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            marker = root / "mint-passed"
            (root / "lean-path").write_text("fresh")
            with mock.patch.dict(os.environ, NOCTIUM_MINT_FIELD_DIR=temporary,
                                 NOCTIUM_MINT_FIELD_ORACLE="oracle"), \
                    mock.patch.object(subprocess, "run") as run:
                for code, output in [(1, typed + linked), (0, typed), (0, linked),
                                     (0, typed + typed + linked), (0, b"")]:
                    run.return_value = subprocess.CompletedProcess([], code, output, b"")
                    self.assertNotEqual(check("mint-linked.json"), 0)
                    self.assertFalse(marker.exists())
                run.return_value = subprocess.CompletedProcess([], 0, typed + linked, b"")
                self.assertEqual(check("mint-linked.json"), 0)
                self.assertEqual(marker.read_bytes(), b"passed")
                self.assertTrue(run.call_args.kwargs["capture_output"])
                self.assertEqual(run.call_args.kwargs["env"]["LEAN_PATH"], "fresh")
                with self.assertRaises(FileExistsError) as existing:
                    check("mint-linked.json")
                self.assertEqual(Path(existing.exception.filename), marker)

                self.assertNotEqual(check("unknown.json"), 0)
                self.assertNotEqual(check("claim-linked.json"), 0)
                claim = root / "claim-passed"
                self.assertFalse(claim.exists())
                caller = (b"Lean/Rust claimMint case: 208 rows, 43 fields, 15 skips\n"
                          b"linked claimMint: rebuilt both headers and 43 verified fields, "
                          b"parent and opening controls passed\n")
                run.return_value = subprocess.CompletedProcess([], 0, caller, b"")
                self.assertNotEqual(check("mint-linked.json"), 0)
                self.assertEqual(check("claim-linked.json"), 0)
                self.assertEqual(claim.read_bytes(), b"passed")
                self.assertTrue(run.call_args.args[0][-2].endswith("TokenMinter.claimMint.zkir"))
                with self.assertRaises(FileExistsError) as existing:
                    check("claim-linked.json")
                self.assertEqual(Path(existing.exception.filename), claim)

    def test_checkout_target_without_project_toolchain(self):
        local_env = ADAPTER["local_env"]
        with tempfile.TemporaryDirectory() as temporary:
            cache = Path(temporary).resolve()
            with mock.patch.dict(local_env.__globals__, CACHE=cache), \
                    mock.patch.dict(os.environ, {"PATH": "system"}, clear=True):
                env = local_env()
            self.assertEqual(env["CARGO_TARGET_DIR"], str(ROOT / "runtime/target"))
            self.assertEqual(env["PATH"], "system")
            self.assertNotIn("CARGO_HOME", env)
            self.assertNotIn("RUSTUP_HOME", env)
            self.assertEqual(env["CARGO_INCREMENTAL"], "0")
            self.assertEqual(env["CARGO_PROFILE_TEST_DEBUG"], "0")
            self.assertEqual(env["CARGO_NET_OFFLINE"], "true")

    def test_target_override_with_local_toolchain(self):
        local_env = ADAPTER["local_env"]
        with tempfile.TemporaryDirectory() as temporary:
            cache = Path(temporary).resolve()
            root = cache / "worktree"
            root.mkdir()
            cargo = cache / "build/toolchains/cargo/bin/cargo"
            cargo.parent.mkdir(parents=True)
            cargo.touch()
            (cache / "build/toolchains/rustup").mkdir()
            target = root / "custom target"
            stale = target / "debug/noctium-bundle"
            tool = target / "aarch64-apple-darwin/debug/noctium-bundle"
            for binary in (stale, tool):
                binary.parent.mkdir(parents=True)
                binary.touch(mode=0o700)
            stdout = "\n".join([cargo_artifact(stale, kind="example"),
                                cargo_artifact(stale, name="another-tool"),
                                cargo_artifact(tool),
                                '{"reason":"build-finished","success":true}'])
            run = mock.Mock(return_value=subprocess.CompletedProcess([], 0, stdout, ""))
            with mock.patch.dict(local_env.__globals__, ROOT=root, CACHE=cache, run=run):
                with mock.patch.dict(os.environ, {"CARGO_TARGET_DIR": target.name,
                                                  "CARGO_INCREMENTAL": "1"}, clear=True):
                    with self.assertRaisesRegex(ValueError, "unset CARGO_INCREMENTAL"):
                        local_env()
                    os.environ["CARGO_INCREMENTAL"] = "0"
                    env = local_env()
                self.assertEqual(env["CARGO_TARGET_DIR"], str(target))
                self.assertEqual(env["CARGO_INCREMENTAL"], "0")
                self.assertEqual(env["CARGO_HOME"], str(cargo.parent.parent))
                built = ADAPTER["build_bundle_tool"](env)
                self.assertEqual(built, tool)
                self.assertIn("--message-format=json-render-diagnostics", run.call_args.args[0])
            self.assertIs(run.call_args.kwargs["env"], env)

    def test_key_degree_comes_from_the_size_of_the_circuit(self):
        degree = ADAPTER["key_degree"]
        for output, expected in (("k=6 rows=40", 9), ("k=13 rows=1\nk=13 rows=2", 13)):
            run = mock.Mock(return_value=subprocess.CompletedProcess([], 0, "", output))
            with self.subTest(output=output), mock.patch.dict(degree.__globals__, run=run):
                self.assertEqual(degree(Path("mint.zkir"), {}), expected)
                self.assertEqual(run.call_args.args[0][1:], ["mock-compile", "mint.zkir"])
        for output, error in (("", "no single"), ("k=9 k=10", "no single"), ("k=30", "no pinned")):
            run = mock.Mock(return_value=subprocess.CompletedProcess([], 0, output, ""))
            with self.subTest(output=output), mock.patch.dict(degree.__globals__, run=run), \
                    self.assertRaisesRegex(ADAPTER["ReplayError"], error):
                degree(Path("mint.zkir"), {})

    def test_operation_takes_its_identity_from_the_new_bundle(self):
        operation = ADAPTER["bundle_operation"]
        with tempfile.TemporaryDirectory() as temporary:
            circuit, plan = Path(temporary) / "mint.zkir", Path(temporary) / "mint.impact.json"
            circuit.write_bytes(b"circuit")
            plan.write_bytes(b"plan")
            entries = {"circuit": hashlib.sha256(b"circuit").hexdigest(),
                       "plan": hashlib.sha256(b"plan").hexdigest(), "verifierKey": h(3)}

            def describe(**changes):
                manifest = {"entries": [{"role": role, "sha256": digest}
                                        for role, digest in (entries | changes).items()]}
                return operation("mint", manifest, h(4), h(99), circuit, plan, 15)

            result = describe()
            self.assertEqual(
                (result["entrypoint"], result["circuitSha256"], result["impactSha256"],
                 result["verifierSha256"], result["manifestSha256"], result["k"]),
                ("mint", entries["circuit"], entries["plan"], h(3), h(4), 15))
            self.assertEqual(result["srsSha256"], ADAPTER["SRS"][15])
            self.assertEqual(result["compilerDigest"], h(99))
            for role in ("circuit", "plan"):
                with self.subTest(role=role), \
                        self.assertRaisesRegex(ADAPTER["ReplayError"], "emitted circuit and plan"):
                    describe(**{role: h(5)})

    def test_copies_only_pinned_parameters_and_names_the_fetch_command(self):
        copy_parameters = ADAPTER["copy_parameters"]
        with tempfile.TemporaryDirectory() as temporary:
            verified, params = Path(temporary) / "verified", Path(temporary) / "params"
            (verified / "dust").mkdir(parents=True)
            files = {"bls_midnight_2p9": b"srs", "dust/spend.prover": b"dust"}
            for name, data in files.items():
                (verified / name).write_bytes(data)
            digest = {name: hashlib.sha256(data).hexdigest() for name, data in files.items()}
            pins = {"SRS": {9: digest["bls_midnight_2p9"]}, "VERIFIED_PARAMS": verified,
                    "PARAMETERS": {"DUST": {"dust/spend.prover": digest["dust/spend.prover"]}}}
            with mock.patch.dict(copy_parameters.__globals__, pins):
                copy_parameters(params)
                self.assertEqual({name: (params / name).read_bytes() for name in files}, files)
                for name in files:
                    for damage in (lambda path: path.write_bytes(b"other"), Path.unlink):
                        damage(verified / name)
                        with self.subTest(name=name), self.assertRaisesRegex(
                                ADAPTER["ReplayError"], f"{name}.*proving_parameters.py --fetch"):
                            copy_parameters(params)
                    (verified / name).write_bytes(files[name])

    def test_rejects_missing_ambiguous_or_unusable_cargo_executables(self):
        build = ADAPTER["build_bundle_tool"]
        with tempfile.TemporaryDirectory() as temporary:
            target = Path(temporary)
            stale = target / "debug/noctium-bundle"
            stale.parent.mkdir()
            stale.touch(mode=0o700)
            plain = target / "not-executable"
            plain.touch(mode=0o600)
            success = subprocess.CompletedProcess([], 0, cargo_artifact(stale), "")
            with mock.patch.dict(build.__globals__, run=mock.Mock(return_value=success)):
                self.assertEqual(build({"CARGO_TARGET_DIR": str(target)}), stale)
            for label, stdout in {
                "malformed": "invalid JSON",
                "missing": '{"reason":"build-finished","success":true}',
                "wrong kind": cargo_artifact(stale, kind="test"),
                "wrong name": cargo_artifact(stale, name="other"),
                "duplicate": "\n".join([cargo_artifact(stale)] * 2),
                "null": cargo_artifact(None),
                "relative": cargo_artifact("debug/noctium-bundle"),
                "absent": cargo_artifact(target / "missing"),
                "directory": cargo_artifact(target),
                "not executable": cargo_artifact(plain),
            }.items():
                run = mock.Mock(return_value=subprocess.CompletedProcess([], 0, stdout, ""))
                with self.subTest(label), mock.patch.dict(build.__globals__, run=run):
                    if label == "malformed":
                        reason = "invalid Cargo build output"
                    elif label in ("missing", "wrong kind", "wrong name", "duplicate"):
                        reason = "expected exactly one native bundle tool artifact"
                    elif label == "null":
                        reason = "missing native bundle tool path"
                    else:
                        reason = "invalid native bundle tool executable"
                    with self.assertRaisesRegex(ADAPTER["ReplayError"], f"^{reason}$"):
                        build({"CARGO_TARGET_DIR": str(target)})

    def test_caller_import_comes_from_private_build_before_emission(self):
        prepare = ADAPTER["prepare_bundles"]
        with tempfile.TemporaryDirectory() as temporary:
            work = Path(temporary)
            module = work / "oleans/examples/openzeppelin/ConfidentialToken.olean"
            target = work / "custom-target"
            env = {"LEAN_PATH": "previous", "CARGO_TARGET_DIR": str(target)}

            def run(args, *, env, label, **kwargs):
                if args[0] == "cargo":
                    tool = Path(env["CARGO_TARGET_DIR"]) / "triple/debug/noctium-bundle"
                    tool.parent.mkdir(parents=True)
                    tool.touch(mode=0o700)
                    return subprocess.CompletedProcess(args, 0, cargo_artifact(tool), "")
                if args[:2] == ["lean", "-o"]:
                    self.assertEqual(args[2:], [str(module), str(ADAPTER["TOKEN_SOURCE"])])
                    module.touch()
                if "compile" in args:
                    self.assertIn(str(ADAPTER["CALLER_SOURCE"]), args)
                    self.assertTrue(module.is_file())
                    self.assertEqual(env["NOCTIUM_USE_LEAN_PATH"], "1")
                    self.assertEqual(env["LEAN_PATH"].split(os.pathsep),
                                     [str(work / "oleans"), "lake-imports"])
                    raise StopIteration("caller import checked")
                return subprocess.CompletedProcess(args, 0, "lake-imports\n", "")

            with mock.patch.dict(prepare.__globals__, run=run,
                                 validate_toolchain=lambda: None,
                                 committed_compiler=lambda *_inputs, proof: self.assertTrue(proof)):
                with self.assertRaisesRegex(StopIteration, "^caller import checked$"):
                    prepare(env, work)
            self.assertEqual(env, {"LEAN_PATH": "previous", "CARGO_TARGET_DIR": str(target)})

    def validate(self, report=None):
        source, expected, revision, extrinsics = sample()
        return (ADAPTER["validate_report"](report or source, expected, revision),
                source, expected, revision, extrinsics)

    def test_sanitizes_private_fields_and_hashes_canonical_public_report(self):
        public, _, _, revision, _ = self.validate()
        self.assertEqual(public["compilerRevision"], revision)
        self.assertEqual(tuple(public["receipts"]), ADAPTER["RECEIPT_ORDER"])
        self.assertEqual(len(public["receipts"]), 4)
        self.assertIn("runtimeCodeHash", public)
        self.assertNotIn("runtimeCodeSha256", public)
        encoded = json.dumps(public, sort_keys=True, separators=(",", ":"))
        self.assertNotIn("private", encoded)
        self.assertNotIn("secret", encoded)
        self.assertEqual(public["canonicalReportSha256"],
                         ADAPTER["canonical_report_sha256"](public))

    def test_installed_keys_must_match_the_ordered_deployments(self):
        report, expected, revision, _ = sample()
        for field in ("verifierSha256", "stateSha256", "contractAddress", "entrypoint"):
            with self.subTest(field=field):
                changed = copy.deepcopy(report)
                a, b = changed["deployments"]
                a[field], b[field] = b[field], a[field]
                with self.assertRaisesRegex(ADAPTER["ReplayError"], "deployment mismatch"):
                    ADAPTER["validate_report"](changed, expected, revision)
        for key, value in (("slot", False), ("profileSha256", h(777)),
                           ("intentId", h(778)), ("privateWitness", "secret")):
            with self.subTest(key=key):
                changed = copy.deepcopy(report)
                changed["deployments"][0][key] = value
                with self.assertRaisesRegex(ADAPTER["ReplayError"], "deployment mismatch"):
                    ADAPTER["validate_report"](changed, expected, revision)

    def test_rejects_stale_operation_or_wrong_receipt_order(self):
        report, expected, revision, _ = sample()
        changed = copy.deepcopy(report)
        changed["operations"][1]["manifestSha256"] = h(999)
        with self.assertRaisesRegex(ADAPTER["ReplayError"], "fresh bundle"):
            ADAPTER["validate_report"](changed, expected, revision)

        changed = copy.deepcopy(report)
        changed["receipts"]["registerWithKey"]["inclusionHeight"] = 9
        with self.assertRaisesRegex(ADAPTER["ReplayError"], "strictly ordered"):
            ADAPTER["validate_report"](changed, expected, revision)

    def test_rejects_receipt_address_or_event_substitution(self):
        report, expected, revision, _ = sample()
        changed = copy.deepcopy(report)
        changed["receipts"]["claimMintAndMint"]["contractAddress"] = h(3)
        with self.assertRaisesRegex(ADAPTER["ReplayError"], "wrong caller contract"):
            ADAPTER["validate_report"](changed, expected, revision)

        changed = copy.deepcopy(report)
        changed["receipts"]["registerWithKey"]["event"] = "Deploy"
        with self.assertRaisesRegex(ADAPTER["ReplayError"], "event changed"):
            ADAPTER["validate_report"](changed, expected, revision)

    def test_dust_observation_checks_linked_mint_and_preserves_public_report(self):
        public, raw, expected, revision, _ = self.validate()
        mint = public["receipts"]["claimMintAndMint"]
        registration = public["receipts"]["registerWithKey"]
        marker = "NOCTIUM_FUNDED_MINT_DUST="
        row = {
            "transactionId": mint["transactionId"],
            "extrinsicBlake2b256": mint["extrinsicBlake2b256"],
            "fundingSegment": 2,
            "dustSpendCount": 2,
            "dustSpentSpecks": "10",
        }
        base = "NOCTIUM_FUNDED_MINT=" + json.dumps(raw) + "\n"
        stdout = base + marker + json.dumps(row)
        gate = ADAPTER["validate_dust_observation"]
        self.assertEqual(gate(stdout, mint), row)
        parsed = ADAPTER["parse_test_report"](stdout)
        unchanged = ADAPTER["validate_report"](parsed, expected, revision)
        self.assertEqual(ADAPTER["canonical_bytes"](unchanged), ADAPTER["canonical_bytes"](public))
        for key, detail in (
                ("transactionId", "transaction differs"),
                ("extrinsicBlake2b256", "extrinsic differs")):
            crossed = dict(row, **{key: registration[key]})
            with self.subTest(key=key), self.assertRaisesRegex(ADAPTER["ReplayError"], detail):
                gate(base + marker + json.dumps(crossed), mint)

    def test_optional_dust_output_is_bound_to_the_same_public_report(self):
        public, _, _, _, _ = self.validate()
        mint = public["receipts"]["claimMintAndMint"]
        dust = {key: mint[key] for key in ("transactionId", "extrinsicBlake2b256")}
        dust.update(fundingSegment=2, dustSpendCount=1, dustSpentSpecks="10")
        main = ADAPTER["main"]
        encode = lambda value: ADAPTER["canonical_bytes"](value).decode("utf-8")
        normal = "NOCTIUM_MINT_FUNDED_PUBLIC=" + encode(public)
        extra = "NOCTIUM_MINT_DUST_PUBLIC=" + encode(dict(dust, reportSha256=public["canonicalReportSha256"]))
        for args, expected in [([], [normal]), (["--include-dust"], [extra, normal])]:
            with self.subTest(args=args), mock.patch.object(sys, "argv", ["adapter", *args]), \
                    mock.patch.dict(main.__globals__, run_replay=lambda *, include_release: (public, dust, None)), \
                    mock.patch("builtins.print") as output:
                self.assertEqual(main(), 0)
                self.assertEqual(output.call_args_list, [mock.call(line) for line in expected])

    def test_settled_release_requires_one_exact_linked_observation(self):
        public, _, _, _, _ = self.validate()
        mint = public["receipts"]["claimMintAndMint"]
        keys = ("transactionId", "extrinsicBlake2b256", "intentId")
        fields = {key: mint[key] for key in keys}
        fields.update(schemaVersion=1, claimChecked=True, membershipChecked=True)
        gate = ADAPTER["validate_settled_release"]
        marker = "NOCTIUM_FUNDED_MINT_SETTLED_RELEASE="
        row = marker + json.dumps(fields)
        self.assertEqual(gate("other test output\n" + row, mint), fields)
        other = public["receipts"]["registerWithKey"]
        missing = "expected one settled mint release observation"
        mismatch = "settled release differs from the verified linked mint"
        cases = [("", missing), (row + "\n" + row, missing), ("prefix " + row, missing),
                 (marker + "{", "malformed settled release observation"),
                 (row[:-1] + ',"claimChecked":true}', "duplicate settled release field")]
        invalid = [marker + "null", row[:-1] + ',"secret":"sentinel"}']
        for key in fields:
            invalid.append(marker + json.dumps({k: v for k, v in fields.items() if k != key}))
        for key in keys:
            invalid.append(marker + json.dumps(dict(fields, **{key: other[key]})))
        for key, wrong in [("schemaVersion", True), ("schemaVersion", 1.0),
                           ("claimChecked", 1), ("membershipChecked", False)]:
            invalid.append(marker + json.dumps(dict(fields, **{key: wrong})))
        cases.extend((text, mismatch) for text in invalid)
        for pos, (text, reason) in enumerate(cases):
            with self.subTest(index=pos), self.assertRaises(ADAPTER["ReplayError"]) as refused:
                gate(text, mint)
            self.assertEqual(str(refused.exception), reason)
            self.assertNotIn("sentinel", str(refused.exception))

    def test_settled_release_output_binds_the_checked_report_and_dust(self):
        public, _, _, _, _ = self.validate()
        mint = public["receipts"]["claimMintAndMint"]
        identity = {key: mint[key] for key in ("transactionId", "extrinsicBlake2b256")}
        release = dict(identity, intentId=mint["intentId"], schemaVersion=1,
                       claimChecked=True, membershipChecked=True)
        dust = dict(identity, fundingSegment=2, dustSpendCount=1, dustSpentSpecks="10")
        pin = public["canonicalReportSha256"]
        encode = lambda value: ADAPTER["canonical_bytes"](value).decode("utf-8")
        expected = [mock.call("NOCTIUM_MINT_SETTLED_RELEASE_PUBLIC=" + encode(dict(release, reportSha256=pin))),
                    mock.call("NOCTIUM_MINT_DUST_PUBLIC=" + encode(dict(dust, reportSha256=pin))),
                    mock.call("NOCTIUM_MINT_FUNDED_PUBLIC=" + encode(public))]
        main = ADAPTER["main"]
        for args in (["--include-release"], ["--include-dust", "--include-release"]):
            run = mock.Mock(return_value=(public, dust, release))
            with mock.patch.object(sys, "argv", ["adapter", *args]), \
                    mock.patch.dict(main.__globals__, run_replay=run), mock.patch("builtins.print") as output:
                self.assertEqual(main(), 0)
                run.assert_called_once_with(include_release=True)
                self.assertEqual(output.call_args_list, expected)

    def test_offline_dust_check_requires_both_lines_and_the_complete_capture_pin(self):
        public, _, _, _, _ = self.validate()
        mint = public["receipts"]["claimMintAndMint"]
        dust = {
            "transactionId": mint["transactionId"],
            "extrinsicBlake2b256": mint["extrinsicBlake2b256"],
            "fundingSegment": 2,
            "dustSpendCount": 1,
            "dustSpentSpecks": "10",
            "reportSha256": public["canonicalReportSha256"],
        }
        funded_line = b"NOCTIUM_MINT_FUNDED_PUBLIC=" + ADAPTER["canonical_bytes"](public) + b"\n"
        dust_line = b"NOCTIUM_MINT_DUST_PUBLIC=" + ADAPTER["canonical_bytes"](dust) + b"\n"
        check = DUST_CHECKER["check_capture"]
        failure = DUST_CHECKER["ReplayError"]
        capture = dust_line + funded_line
        pin = hashlib.sha256(capture).hexdigest()
        self.assertEqual(DUST_CHECKER["read_capture"](capture, pin), (public, dust))
        self.assertEqual(check(capture, pin), {
            "status": "passed", "captureSha256": pin, "reportSha256": public["canonicalReportSha256"],
            "scope": "DUST capture and receipt linkage only", "releaseApproved": False,
        })
        with self.assertRaisesRegex(failure, "capture pin mismatch"):
            check(capture + b"\n", pin)
        for changed in (funded_line, dust_line, dust_line + capture, capture + funded_line):
            with self.subTest(changed=changed.count(b"\n")), self.assertRaisesRegex(
                    failure, "expected one funded report and one DUST observation"):
                check(changed, hashlib.sha256(changed).hexdigest())

        changed = dust_line[:-2] + b',"reportSha256":"duplicate"}\n' + funded_line
        with self.assertRaisesRegex(failure, "duplicate public mint JSON key"):
            check(changed, hashlib.sha256(changed).hexdigest())

    def test_offline_dust_check_rejects_crossed_reports_and_receipts(self):
        public, source, _, _, _ = self.validate()
        mint = public["receipts"]["claimMintAndMint"]
        dust = {
            "transactionId": mint["transactionId"],
            "extrinsicBlake2b256": mint["extrinsicBlake2b256"],
            "fundingSegment": 2,
            "dustSpendCount": 2,
            "dustSpentSpecks": "10",
            "reportSha256": public["canonicalReportSha256"],
        }
        source["receipts"]["claimMintAndMint"].update(transactionId=h(901), extrinsicBlake2b256=h(902))
        other, _, _, _, _ = self.validate(source)
        other_mint = other["receipts"]["claimMintAndMint"]
        check = DUST_CHECKER["check_capture"]
        failure = DUST_CHECKER["ReplayError"]

        def paired(report, observation):
            raw = (b"NOCTIUM_MINT_DUST_PUBLIC=" + ADAPTER["canonical_bytes"](observation) + b"\n"
                   + b"NOCTIUM_MINT_FUNDED_PUBLIC=" + ADAPTER["canonical_bytes"](report) + b"\n")
            return check(raw, hashlib.sha256(raw).hexdigest())

        other_dust = dict(dust, transactionId=other_mint["transactionId"],
                          extrinsicBlake2b256=other_mint["extrinsicBlake2b256"],
                          reportSha256=other["canonicalReportSha256"])
        self.assertEqual(paired(other, other_dust)["status"], "passed")
        with self.assertRaisesRegex(failure, "different funded report"):
            paired(public, other_dust)
        with self.assertRaisesRegex(failure, "canonical digest mismatch"):
            paired(dict(public, metadataFingerprintSha256=h(999)), dust)
        for field, value, reason in (
            ("transactionId", other_dust["transactionId"], "transaction differs"),
            ("extrinsicBlake2b256", other_dust["extrinsicBlake2b256"], "extrinsic differs"),
            ("fundingSegment", 2.0, "wrong DUST funding segment"),
            ("dustSpendCount", True, "invalid DUST spend count"),
            ("dustSpentSpecks", "01", "invalid DUST spend total"),
            ("payer", h(999), "schema mismatch"),
        ):
            with self.subTest(field=field), self.assertRaisesRegex(failure, reason):
                paired(public, dict(dust, **{field: value}))
        with self.assertRaisesRegex(failure, "schema mismatch"):
            paired(public, {key: value for key, value in dust.items() if key != "reportSha256"})

    def test_dust_observation_rejects_missing_duplicate_or_malformed_records(self):
        public, _, _, _, _ = self.validate()
        mint = public["receipts"]["claimMintAndMint"]
        marker = "NOCTIUM_FUNDED_MINT_DUST="
        row = {
            "transactionId": mint["transactionId"],
            "extrinsicBlake2b256": mint["extrinsicBlake2b256"],
            "fundingSegment": 2,
            "dustSpendCount": 2,
            "dustSpentSpecks": "10",
        }
        valid = marker + json.dumps(row)
        ADAPTER["validate_dust_observation"](valid, mint)
        duplicate_field = valid[:-1] + ', "fundingSegment": 2}'
        cases = [
            ("", "exactly one DUST observation"),
            (valid + "\n" + valid, "exactly one DUST observation"),
            (marker + "{", "malformed DUST JSON"),
            (duplicate_field, "duplicate DUST observation field"),
            (marker + "[]", "observation schema changed"),
            (marker + json.dumps(dict(row, payer="unreviewed")), "observation schema changed"),
        ]
        for stdout, detail in cases:
            with self.subTest(detail=detail), self.assertRaisesRegex(ADAPTER["ReplayError"], detail):
                ADAPTER["validate_dust_observation"](stdout, mint)
        reasons = {"fundingSegment": "wrong DUST funding segment",
                   "dustSpendCount": "invalid DUST spend count", "dustSpentSpecks": "invalid DUST spend total"}
        for field, invalid in {
            "fundingSegment": (1, 2.0, "2", True),
            "dustSpendCount": (0, 9, "2", 2.0, True),
            "dustSpentSpecks": (
                10, "0", "1", "010", "+10", " 10", "10\n", "١٠", str(10**22 + 1),
            ),
        }.items():
            for value in invalid:
                with self.subTest(field=field, value=value), self.assertRaisesRegex(
                        ADAPTER["ReplayError"], f"^{reasons[field]}$"):
                    changed = dict(row, **{field: value})
                    ADAPTER["validate_dust_observation"](marker + json.dumps(changed), mint)

    def test_checks_live_hashes_finality_and_extrinsic_bytes(self):
        public, _, _, _, extrinsics = self.validate()
        hashes_by_height = {
            receipt["inclusionHeight"]: "0x" + receipt["inclusionHash"]
            for receipt in public["receipts"].values()
        }
        hashes_by_height.update({
            receipt["finalizedHeight"]: "0x" + receipt["finalizedHash"]
            for receipt in public["receipts"].values()
        })
        latest_hash = "0x" + h(900)

        def rpc_call(method, params=None):
            params = params or []
            if method == "chain_getBlockHash" and params == [0]:
                return "0x" + ADAPTER["GENESIS"]
            if method == "chain_getFinalizedHead":
                return latest_hash
            if method == "chain_getHeader" and params == [latest_hash]:
                return {"number": "0x14"}
            if method == "chain_getBlockHash":
                return hashes_by_height[params[0]]
            if method == "chain_getBlock":
                block_hash = params[0].removeprefix("0x")
                return {"block": {"extrinsics": [extrinsics[block_hash]]}}
            raise AssertionError((method, params))

        ADAPTER["verify_receipts_live"](public, rpc_call)

        def bad_extrinsic(method, params=None):
            result = rpc_call(method, params)
            if method == "chain_getBlock":
                result["block"]["extrinsics"][0] = "0xdeadbeef"
            return result

        with self.assertRaisesRegex(ADAPTER["ReplayError"], "extrinsic digest"):
            ADAPTER["verify_receipts_live"](public, bad_extrinsic)

    def test_cleans_only_named_owned_docker_resources(self):
        present = {"container": {"mint-relay", "mint-node"},
                   "network": {"mint-network"}}
        calls = []

        def fake_docker(args, check=True):
            calls.append(tuple(args))
            kind, command = args[:2]
            if command == "inspect":
                name = args[2]
                if name in present[kind]:
                    return subprocess.CompletedProcess(args, 0, "{}", "")
                missing = ("No such container: " if kind == "container"
                           else "network ") + name + " not found"
                return subprocess.CompletedProcess(args, 1, "", missing)
            if command == "rm":
                name = args[-1]
                present[kind].discard(name)
                return subprocess.CompletedProcess(args, 0, "", "")
            raise AssertionError(args)

        namespace = ADAPTER["cleanup_localnet"].__globals__
        with mock.patch.dict(namespace, {"docker": fake_docker}):
            ADAPTER["cleanup_localnet"]("mint-network", "mint-node", "mint-relay")
        self.assertEqual(present, {"container": set(), "network": set()})
        removed = [call[-1] for call in calls if len(call) >= 3 and call[1] == "rm"]
        self.assertEqual(removed, ["mint-relay", "mint-node", "mint-network"])

    def test_missing_container_inspect_uses_docker_absence_response(self):
        args = ("container", "inspect", "already-removed")
        result = subprocess.CompletedProcess(args, 1, "",
                                             "Error response from daemon: No such container: already-removed")
        namespace = ADAPTER["_exists"].__globals__
        with mock.patch.dict(namespace, {"docker": lambda *_args, **_kwargs: result}):
            self.assertFalse(ADAPTER["_exists"]("container", "already-removed"))

    def test_source_emission_reports_only_a_fixed_diagnostic_category(self):
        secret = "private-sentinel /Users/alice/private.lean"
        for stage, stdout, stderr, suffix in [
            ("caller source emission", "error: unknown module prefix " + secret, "", " (module search path)"),
            ("token source emission", "", "noctium: error: " + secret, " (Noctium compiler diagnostic)"),
            ("caller source emission", secret, secret, " (unclassified compiler failure)"),
            ("funded mint native assurance", secret, "settled mint caller claim " + secret, " (caller claim)"),
            ("funded mint native assurance", "settled mint negative " + secret,
             "settled mint membership differs", " (settlement negative control)"),
            ("funded mint native assurance", secret, secret, " (unclassified native failure)"),
            ("funded mint test", secret, "error: " + secret, ""),
        ]:
            with self.subTest(stage=stage, suffix=suffix), mock.patch("subprocess.Popen") as start:
                start.return_value.communicate.return_value = stdout, stderr
                start.return_value.returncode = 1
                with self.assertRaises(ADAPTER["ReplayError"]) as failure:
                    ADAPTER["run"](["lean"], env={}, label=stage)
                self.assertEqual(str(failure.exception), f"{stage} failed with exit code 1{suffix}")

    def test_changed_driver_message_is_shown_without_private_output(self):
        message = "Review changed test driver confidential_token.rs before replay"
        helper = message.replace("confidential_token", "refusal")
        secret = "encryptionSecret=918273645"
        for stdout, stderr, category in (
            ("", f"{message}\n", message),
            (secret, f"{secret}\n{message}\n{secret}\n", message),
            ("", f"{helper}\n", helper),
            ("", message.replace("confidential_token", "host_protocol"), "unclassified native failure"),
            ("", message.replace("confidential_token", secret), "unclassified native failure"),
            ("", f"{message} {secret}\n", "unclassified native failure"),
            ("", f"{secret} {message}\n", "unclassified native failure"),
            (f"{message}\n", secret, "unclassified native failure"),
        ):
            program = f"import sys; print({stdout!r}); sys.stderr.write({stderr!r}); sys.exit(1)"
            with self.subTest(stdout=stdout, stderr=stderr), \
                    self.assertRaises(ADAPTER["ReplayError"]) as refused:
                ADAPTER["run"]([sys.executable, "-c", program], env=dict(os.environ),
                               label="funded mint native assurance")
            self.assertEqual(str(refused.exception),
                             f"funded mint native assurance failed with exit code 1 ({category})")

    def test_docker_failure_reports_stage_with_redacted_bounded_stderr(self):
        args = ["docker", "run", "--name", "owned-container"]
        stderr = ("Docker daemon denied /Users/alice/.docker/run/docker.sock, "
                  "authToken=private-value https://alice:secret@example.test/path "
                  + "a" * 64)
        result = subprocess.CompletedProcess(args, 125, "", stderr)
        namespace = ADAPTER["docker"].__globals__
        with mock.patch.object(namespace["subprocess"], "run", return_value=result):
            with self.assertRaises(ADAPTER["ReplayError"]) as caught:
                ADAPTER["docker"](["run", "--name", "owned-container"])
        message = str(caught.exception)
        self.assertIn("Docker run failed", message)
        self.assertIn("Docker daemon denied", message)
        for private in ("/Users/alice", "private-value", "alice:secret", "example.test",
                        "a" * 64):
            self.assertNotIn(private, message)
        self.assertLessEqual(len(message), 300)

    def stop_a_ready_child(self, prepare_descendant="pass"):
        """Let the time limit of a child pass when the child and its descendant are ready.

        Return whether the descendant could end by itself.
        """
        descendant = (f"import os, signal, sys, time; {prepare_descendant}; "
                      "os.mkdir('descendant'); time.sleep(30); os.mkdir('ended')")
        with tempfile.TemporaryDirectory(prefix="mint-adapter-test-") as root:
            wrapper = Path(root) / "slow-assurance.py"
            wrapper.write_text(
                "import os, subprocess, sys, tempfile, time\n"
                "os.chdir(sys.argv[1])\n"
                "with tempfile.TemporaryDirectory(prefix='assurance.', dir='.'):\n"
                "    child = subprocess.Popen([sys.executable, '-c', sys.argv[2]])\n"
                "    while not os.path.isdir('descendant'):\n"
                "        time.sleep(0.01)\n"
                "    os.mkdir('ready')\n"
                "    time.sleep(600)\n")

            class ReadyChild(subprocess.Popen):
                limit_passed = False

                def communicate(self, input=None, timeout=None):
                    if self.limit_passed:
                        return super().communicate(input, timeout)
                    while not (Path(root) / "ready").exists():
                        if self.poll() is not None:
                            raise AssertionError(super().communicate())
                        time.sleep(0.01)
                    self.limit_passed = True
                    raise subprocess.TimeoutExpired(self.args, timeout)

            with mock.patch("subprocess.Popen", ReadyChild), \
                    self.assertRaisesRegex(ADAPTER["ReplayError"], "^mock assurance timed out$"):
                ADAPTER["run"]([sys.executable, str(wrapper), root, descendant],
                               env=os.environ.copy(), label="mock assurance")
            self.assertEqual(list(Path(root).glob("assurance.*")), [])
            return (Path(root) / "ended").exists()

    def test_timeout_stops_child_group_and_removes_assurance_scratch(self):
        self.stop_a_ready_child()

    def test_a_background_job_can_stop_its_child(self):
        # A shell starts "command &" with SIGINT ignored, and every child inherits that.
        self.addCleanup(signal.signal, signal.SIGINT,
                        signal.signal(signal.SIGINT, signal.SIG_IGN))
        self.stop_a_ready_child()
        self.assertIs(signal.getsignal(signal.SIGINT), signal.SIG_IGN)

    def test_a_caller_that_blocks_the_interrupt_can_stop_its_child(self):
        self.addCleanup(signal.pthread_sigmask, signal.SIG_SETMASK,
                        signal.pthread_sigmask(signal.SIG_BLOCK, [signal.SIGINT]))
        self.stop_a_ready_child()
        self.assertIn(signal.SIGINT, signal.pthread_sigmask(signal.SIG_BLOCK, []))

    def test_a_descendant_that_missed_the_interrupt_is_killed_after_the_child(self):
        with mock.patch.dict(ADAPTER["run"].__globals__, STOP_SECONDS=60):
            ended = self.stop_a_ready_child("signal.signal(signal.SIGINT, signal.SIG_IGN)")
        self.assertFalse(ended)

    def test_a_child_that_has_just_ended_is_stopped(self):
        process = subprocess.Popen([sys.executable, "-c", ""], start_new_session=True)
        os.waitid(os.P_PID, process.pid, os.WEXITED | os.WNOWAIT)
        ADAPTER["terminate_process_tree"](process)
        self.assertEqual(process.returncode, 0)

    def test_a_group_that_cannot_be_signalled_is_reported(self):
        process = subprocess.Popen([sys.executable, "-c", ""], start_new_session=True)
        self.addCleanup(process.wait)
        with mock.patch("os.killpg", side_effect=PermissionError), \
                mock.patch.dict(ADAPTER["run"].__globals__, KILL_SECONDS=0.1), \
                self.assertRaisesRegex(ADAPTER["ReplayError"], "group did not stop"):
            ADAPTER["terminate_process_tree"](process)

    def test_starts_pinned_node_and_loopback_relay_on_separate_networks(self):
        calls = []

        def fake_docker(args, check=True):
            calls.append(tuple(args))
            output = "network-id" if args[:2] == ["network", "create"] else "ok"
            return subprocess.CompletedProcess(args, 0, output, "")

        def fake_rpc(method, params=None):
            if method == "chain_getBlockHash":
                return "0x" + ADAPTER["GENESIS"]
            if method == "chain_getHeader":
                return {"number": "0x02"}
            raise AssertionError((method, params))

        owned = {}
        namespace = ADAPTER["start_localnet"].__globals__
        with mock.patch.dict(namespace, {"docker": fake_docker, "rpc": fake_rpc}):
            with mock.patch.object(namespace["time"], "sleep", lambda _: None):
                ADAPTER["start_localnet"]("mint-run", owned, 23456)

        self.assertEqual(owned, {"network": "mint-run", "node": "mint-run-node",
                                 "relay": "mint-run-relay"})
        node_run = next(call for call in calls if call[:2] == ("run", "--pull")
                        and "mint-run-node" in call)
        relay_run = next(call for call in calls if call[:2] == ("run", "--pull")
                         and "mint-run-relay" in call)
        self.assertIn("--internal", calls[2])
        self.assertIn("127.0.0.1:23456:9944", relay_run)
        self.assertIn("net.connect(9944,'mint-run-node')", relay_run[-1])
        self.assertNotIn("--internal", node_run)
        self.assertEqual(calls[-1][:3], ("network", "connect", "mint-run"))

    def test_selects_free_port_and_honors_explicit_loopback_override(self):
        namespace = ADAPTER["choose_localnet_port"].__globals__
        with mock.patch.dict(namespace, {
            "loopback_port_available": lambda port: port != 29944,
            "ephemeral_loopback_port": lambda: 32111,
        }):
            self.assertEqual(ADAPTER["choose_localnet_port"]({}), 32111)
            self.assertEqual(ADAPTER["choose_localnet_port"](
                {"NOCTIUM_CONFIDENTIAL_MINT_LOCALNET_PORT": "24567"}), 24567)
            with self.assertRaisesRegex(ADAPTER["ReplayError"], "already allocated"):
                ADAPTER["choose_localnet_port"](
                    {"NOCTIUM_CONFIDENTIAL_MINT_LOCALNET_PORT": "29944"})
        with self.assertRaisesRegex(ADAPTER["ReplayError"], "decimal u16"):
            ADAPTER["choose_localnet_port"](
                {"NOCTIUM_CONFIDENTIAL_MINT_LOCALNET_PORT": "127.0.0.1:29944"})

    def test_sets_matching_loopback_url_and_port_for_rust_owners(self):
        env = {}
        endpoint = ADAPTER["configure_localnet_endpoint"](env, 24567)
        self.assertEqual(endpoint, "http://127.0.0.1:24567")
        self.assertEqual(env, {
            "NOCTIUM_CONFIDENTIAL_MINT_NODE": endpoint,
            "NOCTIUM_CONFIDENTIAL_MINT_LOCALNET_PORT": "24567",
        })


if __name__ == "__main__":
    unittest.main()
