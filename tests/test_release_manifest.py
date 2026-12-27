import copy
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT / "sdk/typescript/test"), *sys.path]):
    import scalar_review
    import synthetic_run


def load(name):
    if name not in sys.modules:
        spec = importlib.util.spec_from_file_location(name, ROOT / f"scripts/release/{name}.py")
        sys.modules[name] = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(sys.modules[name])
    return sys.modules[name]


release = load("release_manifest")
SCOPE = json.loads((ROOT / release.SCOPE).read_text())
PROFILE = json.loads((ROOT / SCOPE["profile"]).read_text())["name"]
(SCALAR,) = [row for row in SCOPE["operations"] if row["operation"] == scalar_review.OPERATION]
NATIVE = scalar_review.RUNS["native"]


def encoded(record):
    return json.dumps(record).encode()


def signed_run_files():
    """Make a native run and sign both parts for it. No ledger made it and nobody reviewed it."""
    identity = {
        "profile": PROFILE,
        "entrypoint": SCALAR["operation"],
        "k": SCALAR["k"],
        "genesis": SCOPE["network"]["genesis"],
        "parametersSha256": SCOPE["parameters"][str(SCALAR["k"])],
        "sourceReviewSha256": synthetic_run.SOURCE_REVIEW,
        **{
            name: synthetic_run.digest("release", name)
            for name in ("manifestSha256", "circuitSha256", "impactSha256", "witnessControlSha256")
        },
    }
    platforms = {"swift": "macOS arm64", "android": "AOSP Android 35 ARM64 emulator"}
    run = encoded(synthetic_run.RUNS["native_audit"](identity, "release", platforms))
    signature = {
        **synthetic_run.SIGNATURE,
        "part": "run",
        "sourceReviewSha256": synthetic_run.SOURCE_REVIEW,
        "runSha256": {NATIVE: hashlib.sha256(run).hexdigest()},
    }
    return {
        NATIVE: run,
        scalar_review.FILES["source"]: encoded(synthetic_run.SOURCE_PART),
        scalar_review.FILES["run"]: encoded(signature),
    }


SIGNED = signed_run_files()


def content(name):
    return SIGNED[name] if name in SIGNED else (ROOT / name).read_bytes()


def pins(files):
    return {
        part: hashlib.sha256(files[name]).hexdigest() for part, name in scalar_review.FILES.items()
    }


def git(root, *args):
    identity = [
        "-c",
        "user.name=test",
        "-c",
        "user.email=test@example.invalid",
        "-c",
        "commit.gpgsign=false",
        "-c",
        # Background maintenance can still write while the test deletes its repository.
        "maintenance.auto=false",
    ]
    return subprocess.run(
        ["git", *identity, *args], cwd=root, capture_output=True, text=True, check=True
    ).stdout


def files_read(scope):
    """Every repository file that a manifest depends on."""
    names = {
        *release.BUILD_INPUTS,
        release.ZKIR_BUILD,
        scope["profile"],
        "runtime/Cargo.toml",
        *SIGNED,
        *synthetic_run.SOURCES,
        *(row["source"] for row in scope["sources"].values()),
    }
    specs = [part for row in scope["operations"] for part in row["receipts"]]
    specs += [row["receipt"] for row in scope["constructors"] + scope["compositions"]]
    names |= {spec["file"] for spec in specs + scope["lifecycle"]}
    names |= {link["file"] for spec in specs for link in spec.get("linked", [])}
    names |= {
        row["file"]
        for part in scope["operations"] + scope["compositions"]
        for row in part["modelAgreement"]
    }
    prefixes = {path for paths in release.HOSTS.values() for path in paths}
    names |= set(git(ROOT, "ls-files", *sorted(prefixes)).splitlines())
    return sorted(names)


def recorded(spec):
    """The digests that a receipt records, by role."""
    rows = []
    for part in (spec, *spec.get("linked", [])):
        document, binds = json.loads(content(part["file"])), part.get("binds", {})
        sides = (
            binds
            if binds and all(isinstance(row, dict) for row in binds.values())
            else {None: binds}
        )
        rows += [
            (side, role, release.pointer(document, path, part["file"]))
            for side, roles in sides.items()
            for role, path in roles.items()
        ]
    return rows


def measured(scope):
    """Stand in for a build: recorded digests where a receipt has one, otherwise fixed ones."""
    digests = {row["operation"]: {} for row in scope["operations"]}
    for row in scope["operations"]:
        for spec in row["receipts"]:
            digests[row["operation"]] |= {role: value for _, role, value in recorded(spec)}
    for row in scope["compositions"]:
        for side, role, value in recorded(row["receipt"]):
            digests[row[side]][role] = value
    names = [row["operation"] for row in scope["operations"]]
    operations = {}
    for index, row in enumerate(scope["operations"]):
        name = row["operation"]

        def entry(role, name=name):
            made = hashlib.sha256(f"{name} {role}".encode()).hexdigest()
            return {"bytes": 1, "sha256": digests[name].get(role, made)}

        operations[name] = {
            "k": row["k"],
            "artifacts": {role: entry(role) for role in release.roles(scope, row)},
            "keys": {role: entry(role) for role in release.KEYS},
            "proof": {
                "statementFields": 22,
                "successorStateChecked": True,
                "freshProofVerified": True,
                "changedStatementFieldsRefused": 22,
                "otherOperationKeyRefused": names[index - 1],
            },
        }
    schemas = {
        row["contract"]: dict((role, value) for _, role, value in recorded(row["receipt"]))[
            "constructorSchema"
        ]
        for row in scope["constructors"]
    }
    return {
        "operations": operations,
        "constructorSchemas": schemas,
        "compositionProofs": {
            f"{row['caller']} -> {row['callee']}": True for row in scope["compositions"]
        },
    }


class Repository:
    """A small Git repository that holds the files a manifest reads."""

    def __init__(self, root):
        self.root = root
        for name in files_read(SCOPE):
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes(content(name))
        git(root, "init", "-q")
        self.first = self.commit()

    def commit(self):
        git(self.root, "add", "-A", "-f")
        git(self.root, "commit", "-q", "--allow-empty", "-m", "test")
        return git(self.root, "rev-parse", "HEAD").strip()

    def write(self, name, path, value):
        """Replace one JSON value and return the document's old digest."""
        file = self.root / name
        old, document = file.read_bytes(), json.loads(file.read_bytes())
        parent, _, key = path.rpartition("/")
        target = release.pointer(document, parent, name)
        key = key.replace("~1", "/")
        target[int(key) if isinstance(target, list) else key] = value
        file.write_text(json.dumps(document))
        return hashlib.sha256(old).hexdigest()

    def replace(self, name, old, new):
        file = self.root / name
        text = file.read_text()
        assert text.count(old) >= 1, (name, old)
        file.write_text(text.replace(old, new))

    def tree(self, commit=None):
        return release.Tree(commit or self.commit(), self.root)


class ReleaseCase(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.work = Path(temporary.name)
        (self.work / "repository").mkdir()
        self.repository = Repository(self.work / "repository")
        self.measured = measured(SCOPE)
        self.enterContext(patch.dict(scalar_review.PINS, pins(SIGNED)))
        self.enterContext(patch("sys.stderr", new=io.StringIO()))

    def manifest(self, commit=None):
        return release.describe(self.repository.tree(commit), self.measured)

    def check(self, manifest):
        raw = manifest if isinstance(manifest, bytes) else release.encoded(manifest)
        return release.check(raw, self.repository.root)

    def refuses(self, pattern, action, *args):
        with self.assertRaisesRegex(release.ReleaseError, pattern):
            action(*args)


class ManifestTests(ReleaseCase):
    def test_a_manifest_repeats_and_says_what_supports_each_operation(self):
        raw = release.encoded(self.manifest(self.repository.first))
        self.assertEqual(raw, release.encoded(self.manifest(self.repository.first)))
        manifest = self.check(raw)
        self.assertLess(len(raw), release.MANIFEST_LIMIT)
        self.assertEqual(
            (manifest["releaseStatus"], manifest["releaseApproved"]),
            ("not approved for release", False),
        )
        for row in manifest["operations"]:
            self.assertEqual(
                set(row["evidence"]),
                {"keyVerification", "proofVerification", "modelAgreement", "trustedObservation"},
            )
        for hidden in (str(ROOT), str(self.repository.root), "/Users/", "/home/", "seed"):
            self.assertNotIn(hidden, raw.decode())
        self.assertIn(
            "verifierKey", release.unreceipted(manifest)["TypedWitness.ScalarWitness.claim"]
        )
        self.assertNotIn("verifierKey", release.unreceipted(manifest)["PrivateClaim.claim"])

    def test_altered_keys_and_artifacts_are_refused(self):
        for name, group, role in [
            ("PrivateClaim.claim", "keys", "verifierKey"),
            ("PrivateClaim.claim", "keys", "proverKey"),
            ("PrivateClaim.claim", "artifacts", "circuit"),
            ("EscrowVault.release", "keys", "verifierKey"),
            ("EligibilityRegistry.authorize", "artifacts", "plan"),
            ("ConstructorPreflight.inspect", "keys", "verifierKey"),
        ]:
            with self.subTest(name=name, role=role):
                changed = copy.deepcopy(self.manifest(self.repository.first))
                (row,) = [row for row in changed["operations"] if row["operation"] == name]
                row[group][role]["sha256"] = "0" * 64
                self.refuses(f"stale evidence, {role} differs", self.check, changed)

    def test_other_changed_fields_are_refused(self):
        original = self.manifest(self.repository.first)
        for path, value, pattern in [
            ("/releaseApproved", True, "must say not approved"),
            ("/releaseStatus", "approved", "must say not approved"),
            ("/kind", "other", "not a release manifest"),
            ("/network/genesis", "0" * 64, "fields differ .*network"),
            (
                "/operations/0/evidence/trustedObservation/0/call/height",
                1,
                "fields differ .*operations",
            ),
            ("/operations/0/evidence/proofVerification", "Audited.", "fields differ .*operations"),
            ("/operations/0/proof/freshProofVerified", False, "incomplete proof check"),
            ("/operations/0/proof/changedStatementFieldsRefused", 21, "incomplete proof check"),
            (
                "/operations/0/proof/otherOperationKeyRefused",
                "PrivateClaim.claim",
                "incomplete proof check",
            ),
            ("/operations/0/keys/proverKey/bytes", release.FILE_LIMIT + 1, "invalid proverKey"),
            ("/parameters/bls_midnight_2p9", "0" * 64, "fields differ .*parameters"),
            ("/limits", [], "fields differ .*limits"),
            ("/source/tree", "0" * 40, "fields differ .*source"),
            ("/source/commit", "0" * 40, "is not in this clone"),
            ("/source/commit", "HEAD", "full commit ID"),
        ]:
            with self.subTest(path=path):
                changed = copy.deepcopy(original)
                parent, _, key = path.rpartition("/")
                release.pointer(changed, parent, "test")[key] = value
                self.refuses(pattern, self.check, changed)

    def test_form_size_and_extra_fields_are_refused(self):
        manifest = self.manifest(self.repository.first)
        self.refuses("canonical form", self.check, json.dumps(manifest).encode())
        self.refuses("too large", self.check, b" " * (release.MANIFEST_LIMIT + 1))
        self.refuses("duplicate field", self.check, b'{"kind": 1, "kind": 1}')
        self.refuses("invalid JSON", self.check, b"{")
        self.refuses("not a release manifest", self.check, b"[]")
        self.refuses("fields differ .*walletSeed", self.check, {**manifest, "walletSeed": "0" * 64})
        manifest["operations"] = manifest["operations"][1:]
        self.refuses("measured different operations", self.check, manifest)

    def test_a_commit_outside_the_reviewed_history_is_refused(self):
        git(self.repository.root, "checkout", "-q", "-b", "side")
        side = self.manifest(self.repository.commit())
        git(self.repository.root, "checkout", "-q", "--detach", self.repository.first)
        self.refuses("not in the history", self.check, side)


class EvidenceTests(ReleaseCase):
    claim = SCOPE["operations"][0]["receipts"][0]
    pair = SCOPE["compositions"][0]["receipt"]

    def setUp(self):
        super().setUp()
        self.manifest()

    def test_receipts_from_another_network_or_profile_are_refused(self):
        deployment = "docs/development/sdk-initializer-deployment.json"
        for name, path, pattern in [
            (self.claim["file"], self.claim["network"]["genesis"], "wrong network"),
            (self.claim["file"], self.claim["network"]["networkId"], "wrong network"),
            (self.claim["file"], self.claim["network"]["profile"], "wrong profile"),
            (self.pair["file"], "/chain/genesis", "wrong network"),
            (self.pair["file"], "/chain/profile", "wrong profile"),
            ("docs/development/private-counter-finality.json", "/genesis", "wrong network"),
            (SCOPE["lifecycle"][0]["file"], "/genesis", "wrong network"),
            (deployment, "/targetProfile/name", "cites another version"),
        ]:
            with self.subTest(name=name, path=path):
                saved = (self.repository.root / name).read_bytes()
                self.repository.write(name, path, "0" * 64)
                self.refuses(pattern, self.manifest)
                (self.repository.root / name).write_bytes(saved)

    def test_stale_operation_evidence_is_refused(self):
        for name, path, pattern in [
            (self.claim["file"], self.claim["binds"]["plan"], "stale evidence, plan"),
            (self.claim["file"], self.claim["binds"]["parameters"], "stale evidence, parameters"),
            (self.claim["file"], "/operation", "covers another operation"),
            (
                self.pair["file"],
                "/bundles/registry/verifierKeySha256",
                "stale evidence, verifierKey",
            ),
        ]:
            with self.subTest(name=name, path=path):
                saved = (self.repository.root / name).read_bytes()
                self.repository.write(name, path, "0" * 64)
                self.refuses(pattern, self.manifest)
                (self.repository.root / name).write_bytes(saved)

    def test_an_unfinalized_or_reordered_call_is_refused(self):
        call = self.claim["call"]
        row = release.pointer(json.loads((ROOT / self.claim["file"]).read_text()), call, "claim")
        height = "height" if "height" in row else "inclusionHeight"
        for path, value, pattern in [
            (f"{call}/event", "Deploy", "expected a Call receipt"),
            (f"{call}/{height}", 0, "does not follow"),
            (f"{call}/transactionId", "", "invalid transaction"),
        ]:
            with self.subTest(path=path):
                saved = (self.repository.root / self.claim["file"]).read_bytes()
                self.repository.write(self.claim["file"], path, value)
                self.refuses(pattern, self.manifest)
                (self.repository.root / self.claim["file"]).write_bytes(saved)

    def test_a_missing_theorem_is_refused(self):
        self.repository.replace(
            "proofs/EscrowVaultOperation.lean", "theorem preservation", "theorem renamed"
        )
        self.refuses("no theorem preservation", self.manifest)


class LinkedRecordTests(ReleaseCase):
    names = ("tests/linked/first.json", "tests/linked/second.json")

    def receipt(self, **linked):
        """Bind a receipt that cites two records. No ledger made any of them."""
        root, records = self.repository.root, dict.fromkeys(self.names, b'{"made": "test"}')
        name = "tests/linked/receipt.json"
        document = {"genesis": SCOPE["network"]["genesis"]} | {
            Path(file).stem: hashlib.sha256(raw).hexdigest() for file, raw in records.items()
        }
        files = {name: encoded(document)} | records | linked
        for file, raw in files.items():
            (root / file).parent.mkdir(parents=True, exist_ok=True)
            (root / file).write_bytes(raw)
        spec = {
            "file": name,
            "network": {"genesis": "/genesis"},
            "linked": [{"file": file, "digest": f"/{Path(file).stem}"} for file in self.names],
            "replay": "none",
        }
        tree = self.repository.tree()
        return files, release.receipt(tree, SCOPE, PROFILE, spec, "Test.linked", {})

    def test_every_linked_record_is_named_with_its_digest(self):
        files, result = self.receipt()
        self.assertEqual(
            result["files"], {name: hashlib.sha256(raw).hexdigest() for name, raw in files.items()}
        )
        self.assertEqual(result["binds"], [])

    def test_a_changed_byte_in_any_linked_record_is_refused(self):
        for name in self.names:
            with self.subTest(name=name):
                self.refuses(
                    f"cites another version of {name}$",
                    lambda name=name: self.receipt(**{name: b'{"made": "tesT"}'}),
                )


class SignedRunTests(ReleaseCase):
    (spec,) = SCALAR["receipts"]

    def receipt(self, spec=None):
        tree, name = self.repository.tree(), SCALAR["operation"]
        digests = release.check_measurement(SCOPE, SCALAR, self.measured["operations"][name])
        return release.receipt(tree, SCOPE, PROFILE, spec or self.spec, name, digests)

    def sign(self, files):
        """Write these files and sign them again."""
        for name, raw in files.items():
            (self.repository.root / name).write_bytes(raw)
        return patch.dict(scalar_review.PINS, pins(SIGNED | files))

    def signed_again(self, **changes):
        """Sign a changed run, so that only its content can refuse it."""
        run = encoded(json.loads(SIGNED[NATIVE]) | changes)
        name = scalar_review.FILES["run"]
        part = json.loads(SIGNED[name]) | {"runSha256": {NATIVE: hashlib.sha256(run).hexdigest()}}
        return self.sign({NATIVE: run, name: encoded(part)})

    def test_a_signed_run_and_its_signatures_are_named(self):
        result = self.receipt()
        self.assertEqual(
            result["files"], {name: hashlib.sha256(raw).hexdigest() for name, raw in SIGNED.items()}
        )
        rows = json.loads(SIGNED[NATIVE])["receipts"]["rust"]
        self.assertEqual(result["call"]["transactionId"], rows["call"]["transactionId"])
        self.assertEqual(result["deploy"]["address"], rows["deployment"]["contractAddress"])

    def test_an_unsigned_part_is_refused(self):
        for part, name in scalar_review.FILES.items():
            unsigned = {name: encoded({**synthetic_run.UNSIGNED, "part": part})}
            with self.subTest(part=part), self.sign(unsigned):
                self.refuses(f"the {part} part of .* is not signed", self.receipt)
                (self.repository.root / name).write_bytes(SIGNED[name])

    def test_a_run_or_source_changed_in_the_commit_is_refused(self):
        for name, reason in (
            (NATIVE, "changed after it was signed"),
            (synthetic_run.SOURCES[0], "changed after the ScalarWitness review"),
            (scalar_review.FILES["run"], "differs from its pin"),
        ):
            path = self.repository.root / name
            saved = path.read_bytes()
            path.write_bytes(saved + b"\n")
            with self.subTest(name=name):
                self.refuses(reason, self.receipt)
            path.write_bytes(saved)

    def test_no_other_record_stands_for_the_operation(self):
        name = "docs/development/private-counter-finality.json"
        self.refuses("signs no such run", self.receipt, {**self.spec, "file": name})

    def test_a_signature_does_not_replace_the_other_checks(self):
        self.receipt()
        for change, reason in (
            ({"profile": "other"}, "wrong profile"),
            ({"genesis": "0" * 64}, "wrong network"),
            ({"circuitSha256": "0" * 64}, "stale evidence, circuit"),
            ({"entrypoint": "other"}, "covers another operation"),
        ):
            with self.subTest(change=change), self.signed_again(**change):
                self.refuses(reason, self.receipt)


class CompareTests(ReleaseCase):
    def builder(self, name, system, binary, raw):
        directory = self.work / name
        directory.mkdir()
        manifest = json.loads(raw)
        record = {
            "schemaVersion": 1,
            "kind": "noctium-release-builder",
            "releaseApproved": False,
            "manifestSha256": hashlib.sha256(raw).hexdigest(),
            "source": {key: manifest["source"][key] for key in ("commit", "tree")},
            "platform": {"system": system},
            "tools": {"zkirBinarySha256": binary},
            "sharedLakeCache": False,
            "run": {},
        }
        (directory / "manifest.json").write_bytes(raw)
        (directory / "builder.json").write_bytes(release.encoded(record))
        return directory

    def test_two_builders_must_agree_and_differ(self):
        raw = release.encoded(self.manifest(self.repository.first))
        other = json.loads(raw)
        other["operations"][0]["keys"]["verifierKey"]["sha256"] = "0" * 64
        mac = self.builder("mac", "Darwin", "a" * 64, raw)
        linux = self.builder("linux", "Linux", "b" * 64, raw)
        result = release.compare((mac, linux), self.repository.root)
        self.assertIs(result["releaseApproved"], False)
        self.assertEqual(result["manifestSha256"], hashlib.sha256(raw).hexdigest())
        for name, system, binary, body, pattern in [
            ("same-system", "Darwin", "b" * 64, raw, "one operating system"),
            ("same-binary", "Linux", "a" * 64, raw, "one ZKIR binary"),
            ("other-key", "Linux", "b" * 64, release.encoded(other), "disagree on operations"),
        ]:
            with self.subTest(name=name):
                directory = self.builder(name, system, binary, body)
                self.refuses(pattern, release.compare, (mac, directory), self.repository.root)
        record = json.loads((linux / "builder.json").read_bytes())
        for change in ({"manifestSha256": "0" * 64}, {"releaseApproved": True}, {"extra": 1}):
            with self.subTest(change=change):
                (linux / "builder.json").write_bytes(release.encoded({**record, **change}))
                self.refuses(
                    "describes another manifest",
                    release.compare,
                    (mac, linux),
                    self.repository.root,
                )


class BuildInputTests(ReleaseCase):
    def test_host_records_still_require_the_right_profile_and_circuit(self):
        spec = {**SCOPE["hostArtifacts"][0], "file": "host.json"}
        record = {"profile": PROFILE, **{path[1:]: "1" * 64 for path in spec["binds"].values()}}
        (self.repository.root / spec["file"]).write_bytes(encoded(record))
        tree = self.repository.tree()
        self.refuses("wrong profile", release.host_artifacts, tree, "wrong", spec, {})
        measured = {key: release.pointer(record, path, spec["file"])
                    for key, path in spec["binds"].items()}
        measured["circuit"] = "0" * 64
        self.refuses("stale evidence, circuit", release.host_artifacts, tree, record["profile"],
                     spec, measured)

    def test_runtime_manifest_changes_every_adapter_building_the_crate(self):
        before = self.repository.tree(self.repository.first)
        (self.repository.root / "runtime/Cargo.toml").write_text("changed")
        after = self.repository.tree(self.repository.commit())
        changed = {name for name, paths in release.HOSTS.items() if before.group(paths) != after.group(paths)}
        self.assertEqual(changed, {"rust", "node", "browser"})


    def test_a_replaced_zkir_binary_or_parameter_file_is_refused(self):
        reviewed = json.loads((ROOT / release.ZKIR_BUILD).read_text())
        (self.work / "zkir/bin").mkdir(parents=True)
        binary, record = self.work / "zkir/bin/zkir", self.work / "zkir/build-manifest.json"
        binary.write_bytes(b"binary")
        build = {name: reviewed[name] for name in release.ZKIR_PINS}
        build["binarySha256"] = hashlib.sha256(b"binary").hexdigest()
        record.write_bytes(release.encoded(build))
        self.assertEqual(release.checked_zkir(self.work / "zkir", reviewed)[1], build)
        binary.write_bytes(b"other")
        self.refuses("binary was replaced", release.checked_zkir, self.work / "zkir", reviewed)
        record.write_bytes(release.encoded({**build, "revision": "0" * 40}))
        self.refuses("different ZKIR toolchain", release.checked_zkir, self.work / "zkir", reviewed)
        (self.work / "srs").mkdir()
        for k in SCOPE["parameters"]:
            (self.work / f"srs/bls_midnight_2p{k}").write_bytes(b"other")
        self.refuses(
            "not the pinned parameter file",
            release.staged_parameters,
            self.work / "srs",
            self.work / "staged",
            SCOPE,
        )


if __name__ == "__main__":
    unittest.main()
