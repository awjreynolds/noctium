#!/usr/bin/env python3
"""Deterministic authentication/execution race regressions for the public controller."""

import hashlib
import importlib.util
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/check-private-claim-deployment.py"
spec = importlib.util.spec_from_file_location("deployment_controller", SCRIPT)
controller = importlib.util.module_from_spec(spec)
spec.loader.exec_module(controller)


def digest(data):
    return hashlib.sha256(data).hexdigest()


class PinRaces(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="noctium-pin-race-")
        self.root = Path(self.temp.name)

    def tearDown(self):
        self.temp.cleanup()

    def test_json_hash_and_parse_share_one_retained_read(self):
        path = self.root / "input.json"
        original = b'{"value":1}'
        path.write_bytes(original)
        real = controller.retained

        def changed(*args, **kwargs):
            data = real(*args, **kwargs)
            path.write_bytes(b'{"value":2}')
            return data

        with patch.object(controller, "retained", side_effect=changed):
            self.assertEqual(controller.load(path, digest(original)), {"value": 1})
        self.assertEqual(json.loads(path.read_bytes()), {"value": 2})

    def fixture(self):
        artifacts = self.root / "artifacts"
        artifacts.mkdir()
        call = b'{"audited":"call"}'
        (artifacts / "PrivateClaim.claim.zkir").write_bytes(call)
        srs = self.root / "parameters"
        srs.write_bytes(b"public parameter fixture")
        executable = self.root / "cli"
        original = b"original independently pinned CLI"
        executable.write_bytes(original)
        manifest = self.root / "tool.json"
        tool = {"binarySha256": digest(original)}
        manifest.write_text(json.dumps(tool))
        tool_pin = digest(manifest.read_bytes())
        args = SimpleNamespace(
            native_cli=executable, native_toolchain=manifest, srs=srs
        )
        return args, artifacts, call, srs, manifest, tool_pin, original

    def test_replaced_manifest_and_cli_do_not_change_authenticated_tool_pin(self):
        args, artifacts, call, srs, manifest, tool_pin, original = self.fixture()
        authenticated = controller.load(manifest, tool_pin)
        args.native_cli.write_bytes(b"replacement CLI")
        manifest.write_text(json.dumps({"binarySha256": digest(b"replacement CLI")}))
        work = self.root / "work"
        work.mkdir()
        with (
            patch.object(controller, "CLAIM_SRS", digest(srs.read_bytes())),
            patch.object(controller, "run") as execute,
        ):
            with self.assertRaisesRegex(AssertionError, "external_input_pin_mismatch"):
                controller.keygen(
                    args, artifacts, work, digest(call), authenticated, tool_pin
                )
            execute.assert_not_called()

    def test_cli_execution_uses_original_retained_bytes_after_path_replacement(self):
        args, artifacts, call, srs, manifest, tool_pin, original = self.fixture()
        authenticated = controller.load(manifest, tool_pin)
        real = controller.retained
        work = self.root / "work"
        work.mkdir()

        def changed(path, *a, **kw):
            data = real(path, *a, **kw)
            if path == args.native_cli:
                args.native_cli.write_bytes(b"replacement CLI")
                manifest.write_text(
                    json.dumps({"binarySha256": digest(b"replacement CLI")})
                )
            return data

        def execute(command, *a, **kw):
            self.assertNotEqual(Path(command[0]), args.native_cli)
            self.assertEqual(Path(command[0]).read_bytes(), original)
            Path(command[3]).write_bytes(b"generated proving key")
            Path(command[4]).write_bytes(b"generated verifier key")
            return ""

        with (
            patch.object(controller, "CLAIM_SRS", digest(srs.read_bytes())),
            patch.object(controller, "retained", side_effect=changed),
            patch.object(controller, "run", side_effect=execute),
        ):
            record = controller.keygen(
                args, artifacts, work, digest(call), authenticated, tool_pin
            )
        self.assertEqual(record["tool"]["binarySha256"], digest(original))
        self.assertEqual(record["toolchainManifestSha256"], tool_pin)
        self.assertFalse((work / "keygen/zkir").exists())

    def test_rust_helper_executes_verified_snapshot_and_retains_no_private_request(
        self,
    ):
        path = self.root / "helper"
        original = b"original independently pinned Rust helper"
        path.write_bytes(original)
        args = SimpleNamespace(rust_helper=path, rust_helper_sha256=digest(original))
        real = controller.retained
        work = self.root / "work"
        work.mkdir()

        def changed(*a, **kw):
            data = real(*a, **kw)
            path.write_bytes(b"replacement helper")
            return data

        record = self.root / "record"
        audit = json.loads(
            Path(__file__).with_name("private-claim-current.json").read_text()
        )["audit"]
        for field in (
            "compilerDigest",
            "deploymentRecordSha256",
            "sourceAudit",
            "auditorRustHelperSha256",
            "sourceAuthoritySha256",
            "sourceAndKeyDeploymentJoinChecked",
            "assumptions",
        ):
            del audit[field]
        deployment = {"address": audit["address"]}
        for name, obs in zip(
            ("deployment", "call"), audit["observations"], strict=True
        ):
            obs["contractStateSha256"] = digest(name.encode())
            receipt = dict(
                obs, contractAddress=audit["address"], contractState=list(name.encode())
            )
            del receipt["contractStateSha256"]
            deployment[name] = {"receipt": receipt}
        controller.save(record, deployment)
        expected = {
            "status": "native-deployment-and-claim-qualified",
            "address": audit["address"],
            "audit": audit,
            "deploymentRecordSha256": controller.sha(record),
        }

        def execute(command, *a, **kw):
            self.assertNotEqual(Path(command[0]), path)
            self.assertEqual(Path(command[0]).read_bytes(), original)
            self.assertNotEqual(Path(command[1]).parent, work)
            self.assertEqual(Path(command[1]).parent, a[0].parent)
            return json.dumps(expected)

        with (
            patch.object(controller, "retained", side_effect=changed),
            patch.object(controller, "run", side_effect=execute),
        ):
            self.assertEqual(
                controller.helper(
                    args,
                    {
                        "mode": "execute",
                        "record": str(record),
                        "privateConfig": "private path",
                    },
                    work,
                    "native",
                ),
                expected,
            )
        self.assertEqual(sorted(p.name for p in work.iterdir()), ["native.json"])
        controller.validate_execution(expected, record)
        for field, value, reason in (
            ("currentFinalizedHeight", True, "finalized height"),
            ("currentFinalizedHash", "x", "finalized hash"),
            ("observations", [], "observation count"),
            ("publicOnly", 1, "audit publicOnly"),
            ("private", True, "audit fields"),
            ("compilerDigest", "0" * 64, "audit fields"),
            ("deploymentRecordSha256", "0" * 64, "audit fields"),
        ):
            changed_result = expected | {"audit": audit | {field: value}}
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, f"^{reason}$"):
                controller.validate_execution(changed_result, record)
        for field, value, reason in (
            ("status", "failed", "execution status"),
            ("address", "x", "execution address"),
            ("address", "0" * 64, "deployment address"),
            ("deploymentRecordSha256", None, "record digest"),
            ("private", True, "execution fields"),
        ):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, f"^{reason}$"):
                controller.validate_execution(expected | {field: value}, record)
        for field, value, reason in (
            ("event", "Deploy", "observation event"),
            ("height", False, "observation height"),
            ("extrinsicIndex", -1, "extrinsic index"),
            ("private", True, "observation fields"),
            ("transactionId", "x", "observation transactionId"),
        ):
            changed_result = json.loads(json.dumps(expected))
            changed_result["audit"]["observations"][1][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, f"^{reason}$"):
                controller.validate_execution(changed_result, record)
        for key, reason in (("transactionId", "Call receipt differs at transactionId"),
                            ("contractStateSha256", "Call state digest differs")):
            changed_result = json.loads(json.dumps(expected))
            changed_result["audit"]["observations"][1][key] = "0" * 64
            with self.assertRaisesRegex(ValueError, f"^{reason}$"):
                controller.validate_execution(changed_result, record)

    def test_private_helper_diagnostics_stay_out_of_public_output(self):
        binary = self.root / "binary"
        binary.write_bytes(b"fixture")
        args = SimpleNamespace(
            rust_helper=binary, rust_helper_sha256=controller.sha(binary)
        )
        request = {"mode": "execute", "record": str(self.root / "record")}
        work = self.root / "work"
        work.mkdir()
        for code, body, text in [
            (1, "sensitive", "qualified_process_rejected: execution.log"),
            (0, '{"diagnostic":"sensitive"}', "invalid_public_execution_result"),
        ]:
            reply = subprocess.CompletedProcess([], code, body, "private error")
            with patch.object(controller.subprocess, "run", return_value=reply):
                with self.assertRaisesRegex((AssertionError, ValueError), text) as error:
                    controller.helper(args, request, work, "execution")
                self.assertNotIn("sensitive", str(error.exception))
                self.assertEqual(list(work.iterdir()), [])

    def test_replaced_rust_helper_never_executes(self):
        path = self.root / "helper"
        path.write_bytes(b"replacement helper")
        args = SimpleNamespace(
            rust_helper=path, rust_helper_sha256=digest(b"original helper")
        )
        work = self.root / "work"
        work.mkdir()
        with patch.object(controller, "run") as execute:
            with self.assertRaisesRegex(AssertionError, "external_input_pin_mismatch"):
                controller.helper(args, {"mode": "verify"}, work, "native")
            execute.assert_not_called()

    def test_call_replaced_with_fifo_immediately_before_open_rejects(self):
        args, artifacts, call, srs, manifest, tool_pin, original = self.fixture()
        authenticated = controller.load(manifest, tool_pin)
        source = artifacts / "PrivateClaim.claim.zkir"
        real_open = os.open
        work = self.root / "work"
        work.mkdir()

        def replace(path, flags, *a, **kw):
            if Path(path) == source:
                source.unlink()
                os.mkfifo(source)
            return real_open(path, flags, *a, **kw)

        with (
            patch.object(controller.os, "open", side_effect=replace),
            patch.object(controller, "run") as execute,
        ):
            with self.assertRaisesRegex(AssertionError, "invalid_bounded_input"):
                controller.keygen(
                    args, artifacts, work, digest(call), authenticated, tool_pin
                )
            execute.assert_not_called()

    def test_changed_material_rejected_before_source_or_keygen(self):
        manifest = self.root / "manifest.json"
        package = {"materialIdentity": {"planSha256": "0" * 64}}
        controller.save(manifest, package)
        args = SimpleNamespace(
            deployment_bundle=self.root, material_sha256=controller.sha(manifest)
        )
        package["materialIdentity"]["planSha256"] = "1" * 64
        controller.save(manifest, package)
        with patch.object(controller, "source_audit") as audit:
            with self.assertRaisesRegex(AssertionError, "external_input_pin_mismatch"):
                controller.check_package(args, self.root)
            audit.assert_not_called()

    def public_material(self):
        args, _, call, srs, manifest, tool_pin, _ = self.fixture()
        args.audit_bundle = self.root
        args.authority_sha256 = "a" * 64
        args.specification_sha256 = "b" * 64
        args.rust_helper_sha256 = "c" * 64
        args.deployment_bundle = args.output = self.root / "public-build"
        args.ledger_parameters = self.root / "ledger.params"
        args.ledger_parameters.write_bytes(b"public ledger parameters")
        authority = {
            "build": {"sourceCommit": "d" * 40, "sourceTree": "e" * 40},
            "record": {"artifacts": {"PrivateClaim.claim.zkir": digest(call)}},
        }
        spec = {
            "compilerDigest": "9" * 64,
            "ledgerParametersSha256": controller.sha(args.ledger_parameters),
            "nativeToolchainSha256": tool_pin,
            "srsSha256": controller.sha(srs),
            "policy": {"profile": "test-profile"},
        }

        def audit(_, work):
            controller.save(
                work / "source-audit.json", {"compiledContractVerified": False}
            )
            return authority, spec, controller.load(manifest, tool_pin)

        def compile_keys(command, *a, **kw):
            Path(command[3]).write_bytes(b"generated proving key")
            Path(command[4]).write_bytes(b"generated verifier key")

        def prepare(_, request, work, name):
            output = Path(request["nativeBundle"]).parent
            self.assertEqual(work, args.output)
            self.assertEqual(request["mode"], "prepare")
            self.assertEqual(Path(request["abi"]), ROOT / "runtime/include/noctium_native.h")
            self.assertTrue(
                {"endpoint", "privateConfig", "journalDirectory"}.isdisjoint(request)
            )
            self.assertEqual(Path(request["auditedArtifacts"]), self.root / "artifacts")
            self.assertEqual(Path(request["auditedSource"]), self.root / "source")
            native = Path(request["nativeBundle"])
            self.assertEqual(native.name, "native-bundle")
            self.assertFalse(native.exists())
            if output != args.deployment_bundle:
                self.assertEqual(output, output.resolve(), "bundles refuse symbolic links")
                self.assertEqual(output.stat().st_mode & 0o077, 0)
                self.assertEqual(
                    Path(request["ledgerParameters"]), output / "ledger.params"
                )
            (native / "keys").mkdir(parents=True)
            for role in ("prover", "verifier"):
                (native / "keys" / ("entrypoint." + role)).write_bytes(
                    (args.output / "keygen" / ("claim." + role)).read_bytes()
                )
            return {
                "status": "public-native-material-qualified",
                "privateInvocationInputsConsumed": False,
                "manifestSha256": "f" * 64,
                "materialIdentity": {
                    "manifestSha256": "f" * 64,
                    "planSha256": "1" * 64,
                    "businessSpecificationReviewed": False,
                },
            }

        (self.root / "temporary").mkdir()
        (self.root / "linked").symlink_to(self.root / "temporary")
        linked = patch.object(controller.tempfile, "tempdir", str(self.root / "linked"))
        linked.start()
        self.addCleanup(linked.stop)
        for name, value in (
            ("CLAIM_SRS", spec["srsSha256"]),
            ("source_audit", audit),
            ("run", compile_keys),
            ("helper", prepare),
        ):
            replacement = patch.object(controller, name, value)
            replacement.start()
            self.addCleanup(replacement.stop)
        args.material_sha256 = controller.build(args)["manifestSha256"]
        args.rust_helper_sha256 = "2" * 64
        args.output = self.root / "replay"
        args.approve = args.public_development_genesis = True
        return args

    def test_public_reconstruction_allows_separately_pinned_auditor(self):
        args = self.public_material()
        args.output.mkdir()
        package, _ = controller.check_package(args, args.output)
        self.assertNotEqual(
            package["producerRustHelperSha256"], args.rust_helper_sha256
        )
        self.assertFalse((args.output / "native-bundle").exists())

    def test_repinned_inconsistent_material_rejected_before_node_or_invocation(self):
        args = self.public_material()
        manifest = args.deployment_bundle / "manifest.json"
        original = manifest.read_bytes()
        for parent, field, value, error in (
            (
                "materialIdentity",
                "planSha256",
                "3" * 64,
                "reconstructed_material_identity_mismatch",
            ),
            (
                "materialIdentity",
                "businessSpecificationReviewed",
                0,
                "reconstructed_material_identity_mismatch",
            ),
            (
                "sourceAudit",
                "compiledContractVerified",
                True,
                "deployment_package_source_audit_mismatch",
            ),
            (
                None,
                "nativeManifestSha256",
                "4" * 64,
                "reconstructed_native_manifest_mismatch",
            ),
            (None, "publicBuild", False, "deployment_package_provenance_mismatch"),
        ):
            package = json.loads(original)
            target = package[parent] if parent else package
            target[field] = value
            controller.save(manifest, package)
            args.material_sha256 = controller.sha(manifest)
            for mode in (controller.execute, controller.verify):
                with self.subTest(field=field, mode=mode.__name__):
                    args.output = self.root / (field + "-" + mode.__name__)
                    with self.assertRaisesRegex(AssertionError, error):
                        mode(args)

    def test_repinned_noncanonical_keygen_invocation_rejected(self):
        args = self.public_material()
        invocation = args.deployment_bundle / "keygen-invocation.json"
        invocation.write_bytes(invocation.read_bytes() + b" ")
        manifest = args.deployment_bundle / "manifest.json"
        package = controller.load(manifest, args.material_sha256)
        package["keygenInvocationSha256"] = controller.sha(invocation)
        controller.save(manifest, package)
        args.material_sha256 = controller.sha(manifest)
        with self.assertRaisesRegex(AssertionError, "independent_cli_keygen_mismatch"):
            controller.execute(args)

    def test_reconstruction_rejects_changed_ledger_parameters(self):
        args = self.public_material()
        ledger = args.deployment_bundle / "chain.params"
        ledger.write_bytes(b"changed ledger parameters")
        with self.assertRaisesRegex(AssertionError, "external_input_pin_mismatch"):
            controller.verify(args)

    def test_execution_and_audit_send_the_pinned_ledger_parameters(self):
        args = self.public_material()
        args.record = self.root / "deployment.json"
        controller.save(args.record, {"address": "a" * 64})
        args.record_sha256 = controller.sha(args.record)
        args.expected_address, args.endpoint = "a" * 64, "http://127.0.0.1:1"
        args.private_config = self.root / "private.json"
        args.private_journal = self.root / "journal"
        args.parameter_cache = self.root / "parameters"
        native, sent = controller.helper, {}

        def later(args, request, work, name):
            if request["mode"] == "prepare":
                return native(args, request, work, name)
            sent[request["mode"]] = controller.sha(Path(request["ledgerParameters"]))
            return {}

        with patch.object(controller, "helper", side_effect=later):
            for mode in (controller.execute, controller.verify):
                args.output = self.root / mode.__name__
                mode(args)
        pin = controller.sha(args.ledger_parameters)
        self.assertEqual(sent, {"execute": pin, "verify": pin})

    def test_audit_names_the_verified_deployment_record(self):
        args = self.public_material()
        args.record = self.root / "deployment.json"
        controller.save(args.record, {"address": "a" * 64})
        args.expected_address, args.endpoint = "a" * 64, "http://127.0.0.1:1"
        native, requests = controller.helper, []

        def verified(args, request, work, name):
            if name != "public-verification":
                return native(args, request, work, name)
            requests.append(request)
            return {"publicOnly": True}

        with patch.object(controller, "helper", side_effect=verified):
            args.record_sha256 = "0" * 64
            with self.assertRaisesRegex(AssertionError, "external_input_pin_mismatch"):
                controller.verify(args)
            self.assertEqual(requests, [])
            args.record_sha256 = controller.sha(args.record)
            args.output = self.root / "matching-audit"
            controller.verify(args)
        self.assertEqual([item["recordSha256"] for item in requests], [args.record_sha256])
        audit = controller.load(args.output / "audit.json")
        self.assertEqual(audit["deploymentRecordSha256"], args.record_sha256)
        self.assertEqual(audit["compilerDigest"], "9" * 64)

    def test_only_the_tool_of_the_target_profile_generates_keys(self):
        path = ROOT / "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
        profile = json.loads(path.read_bytes())
        source = profile["nativeSource"]
        tool = {"repository": source["repository"], "revision": source["revision"],
                "requestedVersion": profile["zkir"], "rust": "1.100.0"}
        controller.check_tool(tool)
        old = "7a51b3385bbf4bce3604df87a7c70867c9ab43c0"
        for name, value in (("revision", old), ("requestedVersion", "3.2.1"), ("rust", "1.99.0"),
                            ("repository", source["repository"] + "-fork")):
            with self.subTest(name), self.assertRaisesRegex(
                    AssertionError, "^wrong_keygen_tool_revision$"):
                controller.check_tool({**tool, name: value})

    def test_special_files_and_links_are_bounded_rejections(self):
        fifo = self.root / "fifo"
        os.mkfifo(fifo)
        with self.assertRaisesRegex(AssertionError, "invalid_bounded_input"):
            controller.retained(fifo)
        link = self.root / "link"
        link.symlink_to(self.root / "absent")
        with self.assertRaisesRegex(OSError, "symbolic links"):
            controller.retained(link)


if __name__ == "__main__":
    unittest.main()
