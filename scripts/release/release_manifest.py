#!/usr/bin/env python3
"""Build, check and compare release manifests for the operations in scope.json.

`build` compiles one clean commit, generates native keys and verifies a fresh proof per
operation. It writes manifest.json, which holds nothing about the machine, and
builder.json, which identifies the builder. `check` rebuilds every other field of a
manifest from its commit in this clone. `compare` requires two builders to agree byte for
byte. No command approves a release.
"""

import argparse
import hashlib
import io
import json
import os
import platform
import re
import subprocess
import sys
import tarfile
import tempfile
import tomllib
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from paused_hosts import GROUP, paused

TESTS = ROOT / "sdk/typescript/test"
sys.path.insert(0, str(TESTS))
try:
    import scalar_review
finally:
    sys.path.remove(str(TESTS))

SCOPE = "scripts/release/scope.json"
KIND = "noctium-release-manifest"
STATUS = "not approved for release"
MANIFEST_LIMIT = 64 * 1024
FILE_LIMIT = 32 * 1024 * 1024
RUST = "1.100.0"
ZKIR_BUILD = "tests/fixtures/checkpoint-artifact/native-zkir.json"
ZKIR_PINS = ("revision", "rust", "cargoLockSha256")
BUILD_INPUTS = (
    "lean-toolchain",
    "lakefile.lean",
    "lake-manifest.json",
    "runtime/Cargo.lock",
    SCOPE,
)
SUFFIXES = {
    "circuit": ".zkir",
    "plan": ".impact.json",
    "witnessBinding": ".witness.json",
    "witnessControl": ".witness.control.json",
}
KEYS = {"proverKey": "prover", "verifierKey": "verifier"}
# A host adapter is every file its package is built from.
ADAPTERS = {
    "rust": ("runtime/src/", "runtime/Cargo.toml", "runtime/Cargo.lock"),
    "cpp": ("runtime/include/", "runtime/src/", "runtime/Cargo.toml", "runtime/Cargo.lock"),
    "swift": ("sdk/swift/", "runtime/include/", "runtime/src/", "runtime/Cargo.toml", "runtime/Cargo.lock"),
    "android": ("sdk/android/", "runtime/include/", "runtime/src/", "runtime/Cargo.toml", "runtime/Cargo.lock"),
    "node": ("sdk/node/", "runtime/include/", "runtime/src/", "runtime/Cargo.toml", "runtime/Cargo.lock"),
    "browser": ("sdk/web/", "runtime/web/", "runtime/src/", "runtime/Cargo.toml", "runtime/Cargo.lock"),
    "typescript": ("sdk/typescript/src/", "sdk/typescript/package-lock.json"),
}
HOSTS = {name: paths for name, paths in ADAPTERS.items() if name not in GROUP["hosts"]}
LIMITS = [
    "Records are unsigned. A reviewer must confirm the source commit separately.",
    "Matching digests do not prove that a circuit means the same as its source.",
    "The listed theorems were not replayed by the builder. Their premises still apply.",
    "Receipts report what one trusted development node finalized. They are not a consensus proof.",
    "No comparison with Compact verifier keys is made.",
]


class ReleaseError(ValueError):
    """A manifest, receipt or build that must not be used."""


def require(condition, message):
    if not condition:
        raise ReleaseError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def is_digest(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value) is not None


def parse(data, name):
    def pairs(items):
        result = dict(items)
        require(len(result) == len(items), f"{name}: duplicate field")
        return result

    try:
        return json.loads(data, object_pairs_hook=pairs)
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ReleaseError(f"{name}: invalid JSON") from error


def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=1, ensure_ascii=False) + "\n").encode()


def pointer(document, path, name):
    """Follow a JSON pointer."""
    value = document
    for part in path.split("/")[1:]:
        key = part.replace("~1", "/").replace("~0", "~")
        try:
            value = value[int(key)] if isinstance(value, list) else value[key]
        except (KeyError, IndexError, TypeError, ValueError):
            raise ReleaseError(f"{name}: missing {path}") from None
    return value


class Tree:
    """Files of one commit, read from Git and never from the working directory."""

    def __init__(self, commit, root=ROOT):
        require(re.fullmatch("[0-9a-f]{40}", commit or ""), "expected a full commit ID")
        self.root, self.commit, self.cache = root, commit, {}
        try:
            self.tree = self.git("rev-parse", "--verify", f"{commit}^{{tree}}").decode().strip()
        except subprocess.CalledProcessError:
            raise ReleaseError(f"commit {commit} is not in this clone") from None
        self.blobs = {}
        for row in self.git("ls-tree", "-r", "-z", commit).decode().split("\0"):
            if row:
                detail, name = row.split("\t", 1)
                self.blobs[name] = detail.split()[2]

    def git(self, *args):
        command = ["git", "--no-replace-objects", *args]
        return subprocess.run(command, cwd=self.root, capture_output=True, check=True).stdout

    def read(self, name):
        if name not in self.cache:
            require(name in self.blobs, f"{name} is not in commit {self.commit}")
            self.cache[name] = self.git("cat-file", "blob", self.blobs[name])
        return self.cache[name]

    def json(self, name):
        return parse(self.read(name), name)

    def group(self, prefixes):
        """One digest over the sorted names and Git blob IDs under some paths."""
        rows = []
        for prefix in prefixes:
            found = [
                name
                for name in self.blobs
                if name == prefix or (prefix.endswith("/") and name.startswith(prefix))
            ]
            require(found, f"no file matches {prefix}")
            rows += [f"{name} {self.blobs[name]}\n" for name in found]
        return sha256("".join(sorted(set(rows))).encode())


def cargo_pins(tree):
    """The upstream commit or version that the lockfile selects for each runtime dependency."""
    table = tomllib.loads(tree.read("runtime/Cargo.toml").decode())["dependencies"]
    packages = tomllib.loads(tree.read("runtime/Cargo.lock").decode())["package"]

    def pin(name):
        row = {"version": table[name]} if isinstance(table[name], str) else table[name]
        package, version = row.get("package", name), row.get("version", "").lstrip("=")
        locked = [
            entry
            for entry in packages
            if entry["name"] == package
            and version in ("", entry["version"])
            and entry.get("source", "").startswith(f"git+{row['git']}?" if "git" in row else "")
        ]
        require(len(locked) == 1, f"runtime/Cargo.lock selects no single {package}")
        source = locked[0].get("source", "")
        return source.split("#")[1] if source.startswith("git+") else locked[0]["version"]

    return pin


def fingerprints(tree, scope):
    """Digest the inputs of each boundary, so that a changed input names what it affects."""
    profile, pin = tree.json(scope["profile"]), cargo_pins(tree)
    build = tree.json(ZKIR_BUILD)
    inputs = {
        "zkir": {
            "release": profile["zkir"],
            "circuits": profile["circuits"],
            "stdlib": profile["zkStdlib"],
            "source": profile["nativeSource"]["revision"],
            "runtimeCrate": pin("zkir"),
            "proofsCrate": pin("midnight-proofs"),
            "cargoLock": build["cargoLockSha256"],
            "rust": build["rust"],
        },
        "impact": {
            "onchainRuntime": profile["onchainRuntime"],
            "runtimeCrate": pin("onchain-runtime"),
        },
        "ledger": {
            "release": profile["ledger"],
            "proofServer": profile["proofServer"],
            "runtimeCrate": pin("ledger"),
            "genesis": scope["network"]["genesis"],
        },
        "keyParameters": {f"k{k}": value for k, value in scope["parameters"].items()},
        "hostAdapters": {name: tree.group(paths) for name, paths in HOSTS.items()},
        "serialization": {
            "serialize": pin("serialize"),
            "baseCrypto": pin("base-crypto"),
            "transientCrypto": pin("transient-crypto"),
            "coinStructure": pin("coin-structure"),
            "storage": pin("storage"),
            "transport": tree.group(("runtime/src/composition_wire.rs",)),
        },
    }
    return {
        name: {"sha256": sha256(encoded(rows)), "inputs": rows} for name, rows in inputs.items()
    }


def observation(row, event, name):
    """Copy the public identity of one finalized transaction."""
    require(
        isinstance(row, dict) and row.get("event") == event, f"{name}: expected a {event} receipt"
    )
    height = row.get("height", row.get("inclusionHeight"))
    finalized = row.get("finalizedHeight", height)
    block = row.get("blockHash", row.get("inclusionHash"))
    require(str(height).isdecimal() and str(finalized).isdecimal(), f"{name}: invalid block height")
    require(int(finalized) >= int(height), f"{name}: the call was not finalized")
    require(
        is_digest(block) and is_digest(row.get("transactionId")), f"{name}: invalid transaction"
    )
    return {
        "event": event,
        "blockHash": block,
        "height": int(height),
        "transactionId": row["transactionId"],
    }


def check_network(document, paths, scope, name, profile):
    expected = {
        "genesis": scope["network"]["genesis"],
        "networkId": scope["network"]["networkId"],
        "profile": profile,
    }
    for field, path in paths.items():
        kind = "profile" if field == "profile" else "network"
        require(pointer(document, path, name) == expected[field], f"{name}: wrong {kind} ({field})")


def check_binds(document, binds, measured, name):
    """A receipt covers an operation only while the recorded digests equal the built ones."""
    for role, path in binds.items():
        require(role in measured, f"{name}: the build has no {role}")
        require(
            pointer(document, path, name) == measured[role],
            f"{name}: stale evidence, {role} differs from the build",
        )


def linked_documents(tree, spec):
    """Read a receipt and the records that it cites by digest."""
    name = spec["file"]
    rows = [(name, tree.json(name), spec)]
    for link in spec.get("linked", []):
        require(
            pointer(rows[0][1], link["digest"], name) == sha256(tree.read(link["file"])),
            f"{name}: cites another version of {link['file']}",
        )
        rows.append((link["file"], tree.json(link["file"]), link))
    return rows


def signed_files(tree, name, operation):
    """Return the review files that sign a ScalarWitness run. No other receipt covers that operation."""
    if operation != scalar_review.OPERATION:
        return []
    runs = {file: run for run, file in scalar_review.RUNS.items()}
    require(name in runs, f"{name}: the ScalarWitness review signs no such run")
    try:
        scalar_review.signed_run(runs[name], tree.read)
    except ValueError as error:
        raise ReleaseError(f"{name}: {error}") from error
    return sorted(scalar_review.FILES.values())


def receipt(tree, scope, profile, spec, operation, measured):
    """Bind one finalized receipt to its operation, network and built artifacts."""
    signatures = signed_files(tree, spec["file"], operation)
    documents, name = linked_documents(tree, spec), spec["file"]
    body, bound, networks = documents[0][1], set(), set()
    for source, document, part in documents:
        networks |= part.get("network", {}).keys()
        check_network(document, part.get("network", {}), scope, source, profile)
        binds = part.get("binds", {})
        nested = binds and all(isinstance(value, dict) for value in binds.values())
        for side, rows in binds.items() if nested else [(None, binds)]:
            check_binds(document, rows, measured[side] if nested else measured, source)
            bound |= {f"{side}.{role}" for role in rows} if nested else rows.keys()
    require("genesis" in networks, f"{name}: names no network")
    if "operation" in spec:
        require(
            pointer(body, spec["operation"], name) == operation, f"{name}: covers another operation"
        )
    result = {
        "files": {
            file: sha256(tree.read(file))
            for file in [*(source for source, _, _ in documents), *signatures]
        },
        "binds": sorted(bound),
        "replay": spec["replay"],
    }
    rows = {
        event: pointer(body, spec[field], name)
        for field, event in (("deployment", "Deploy"), ("call", "Call"))
        if field in spec
    }
    address = pointer(body, spec["address"], name) if "address" in spec else None
    for event, row in rows.items():
        entry = observation(row, event, name)
        entry["address"] = row.get("contractAddress", address)
        entry["stateSha256"] = (
            pointer(body, spec["stateSha256"], name)
            if "stateSha256" in spec
            else row.get("contractStateSha256")
        )
        require(
            is_digest(entry["address"]) and is_digest(entry["stateSha256"]),
            f"{name}: invalid state",
        )
        result[event.lower()] = entry
    if len(rows) == 2:
        deploy, call = result["deploy"], result["call"]
        require(
            deploy["height"] < call["height"] and deploy["address"] == call["address"],
            f"{name}: the call does not follow its deployment",
        )
    if "calleeAddress" in spec:
        result["callee"] = {
            "address": pointer(body, spec["calleeAddress"], name),
            "stateSha256": pointer(body, spec["calleeStateSha256"], name),
        }
        require(all(map(is_digest, result["callee"].values())), f"{name}: invalid callee")
    return result


def model_agreement(tree, rows):
    """Locate each named theorem. Its proof is not replayed here."""
    result = []
    for row in rows:
        text = tree.read(row["file"]).decode()
        require(
            re.search(rf"^theorem {re.escape(row['theorem'])}\b", text, re.MULTILINE),
            f"{row['file']}: no theorem {row['theorem']}",
        )
        result.append({**row, "sha256": sha256(text.encode())})
    return result


def host_artifacts(tree, profile, spec, measured):
    name = spec["file"]
    document = tree.json(name)
    require(pointer(document, spec["profile"], name) == profile, f"{name}: wrong profile (profile)")
    check_binds(document, spec["binds"], measured, name)
    hosts = {}
    for host, row in sorted(pointer(document, spec["hosts"], name).items()):
        require(host not in GROUP["hosts"], f"{name}: paused host {host}")
        require(
            row["operation"] == spec["operation"]
            and row["profile"] == profile
            and row["proofVerified"] is True,
            f"{name}: {host} did not verify this operation",
        )
        require(
            all(map(is_digest, row["binaries"].values())), f"{name}: invalid {host} binary digest"
        )
        hosts[host] = {
            "platform": row["platform"],
            "binaries": row["binaries"],
            "rebuiltHere": False,
        }
    return {
        "operation": spec["operation"],
        "file": name,
        "sha256": sha256(tree.read(name)),
        "binds": sorted(spec["binds"]),
        "replay": spec["replay"],
        "hosts": hosts,
    }


def lifecycle(tree, scope, spec):
    name = spec["file"]
    require(
        pointer(tree.json(name), spec["genesis"], name) == scope["network"]["genesis"],
        f"{name}: wrong network (genesis)",
    )
    return {
        "subject": spec["subject"],
        "file": name,
        "sha256": sha256(tree.read(name)),
        "check": spec["check"],
    }


def roles(scope, operation):
    """Every file role this operation's build must measure."""
    source = scope["sources"][operation["source"]]
    names = ["circuit", "plan", "metadata"]
    if operation.get("witness"):
        names += ["witnessBinding", "witnessControl"]
    return names + (["typescriptBinding"] if "bindings" in source else [])


def compile_command(scope, source, output):
    row = scope["sources"][source]
    command = [".lake/build/bin/noctium", "compile", row["source"], "--target", scope["profile"]]
    for role in row["emit"]:
        command += ["--emit", role]
    if "bindings" in row:
        command += ["--bindings", row["bindings"]]
    return [*command, "--output", output]


def commands(scope):
    result = {
        f"compile {name}": " ".join(compile_command(scope, name, f"compiled/{name}"))
        for name in scope["sources"]
    }
    result["compiler"] = "lake build noctium"
    result["keys"] = "zkir compile OPERATION.zkir OPERATION.prover OPERATION.verifier"
    result["proofs"] = " ".join(
        cargo_test("release_proofs", "release_keys_verify_and_refuse_wrong_bindings")
    )
    result["composition"] = " ".join(
        cargo_test(
            "eligibility_escrow_proof_pair", "eligibility_registry_and_vault_proofs_bind_one_intent"
        )
    )
    return result


def cargo_test(target, case):
    return [
        "cargo",
        f"+{RUST}",
        "test",
        "--locked",
        "--manifest-path",
        "runtime/Cargo.toml",
        "--test",
        target,
        "--",
        "--ignored",
        "--exact",
        case,
    ]


def check_measurement(scope, operation, row):
    """Require one complete, well-formed measurement and return its digests by role."""
    name = operation["operation"]
    require(
        isinstance(row, dict) and set(row) == {"k", "artifacts", "keys", "proof"},
        f"{name}: incomplete measurement",
    )
    require(row["k"] == operation["k"], f"{name}: unexpected circuit size")
    require(set(row["artifacts"]) == set(roles(scope, operation)), f"{name}: wrong artifact roles")
    require(set(row["keys"]) == set(KEYS), f"{name}: wrong key roles")
    digests = {}
    for role, entry in {**row["artifacts"], **row["keys"]}.items():
        require(
            isinstance(entry, dict)
            and set(entry) == {"bytes", "sha256"}
            and is_digest(entry["sha256"])
            and type(entry["bytes"]) is int
            and 0 < entry["bytes"] <= FILE_LIMIT,
            f"{name}: invalid {role}",
        )
        digests[role] = entry["sha256"]
    fields = row["proof"].get("statementFields")
    require(
        set(row["proof"])
        == {
            "statementFields",
            "successorStateChecked",
            "freshProofVerified",
            "changedStatementFieldsRefused",
            "otherOperationKeyRefused",
        }
        and type(fields) is int
        and fields > 1
        and row["proof"]["freshProofVerified"] is True
        and row["proof"]["successorStateChecked"] is True
        and row["proof"]["changedStatementFieldsRefused"] == fields
        and row["proof"]["otherOperationKeyRefused"]
        in {o["operation"] for o in scope["operations"]} - {name},
        f"{name}: incomplete proof check",
    )
    digests["parameters"] = scope["parameters"][str(row["k"])]
    return digests


def describe_operations(tree, scope, profile, measured):
    """Return each operation's digests and its manifest row."""
    digests, operations = {}, []
    for spec in scope["operations"]:
        name, row = spec["operation"], measured[spec["operation"]]
        digests[name] = check_measurement(scope, spec, row)
        receipts = [
            receipt(tree, scope, profile, part, name, digests[name])
            for part in spec["receipts"] if not paused(part["file"])
        ]
        source = scope["sources"][spec["source"]]["source"]
        operations.append(
            {
                "operation": name,
                "source": source,
                "sourceSha256": sha256(tree.read(source)),
                **row,
                "evidence": {
                    "keyVerification": "The ZKIR command and the Rust runtime made equal keys.",
                    "proofVerification": "The builder verified a fresh proof of synthetic inputs.",
                    "modelAgreement": model_agreement(tree, spec["modelAgreement"]),
                    "trustedObservation": receipts,
                },
            }
        )
    return digests, operations


def describe(tree, measured):
    """Build the whole manifest from a commit and the builder's measurements."""
    scope = tree.json(SCOPE)
    profile = tree.json(scope["profile"])["name"]
    require(
        set(measured) == {"operations", "constructorSchemas", "compositionProofs"}
        and set(measured["operations"]) == {row["operation"] for row in scope["operations"]},
        "the build measured different operations",
    )
    digests, operations = describe_operations(tree, scope, profile, measured["operations"])
    constructors = []
    for spec in scope["constructors"]:
        name = spec["contract"]
        schema = measured["constructorSchemas"].get(name)
        require(is_digest(schema), f"{name}: no constructor schema was measured")
        values = {**digests[spec["operation"]], "constructorSchema": schema}
        constructors.append(
            {
                "contract": name,
                "schemaSha256": schema,
                "trustedObservation": receipt(
                    tree, scope, profile, spec["receipt"], f"{name}.constructor", values
                ),
            }
        )
    compositions = []
    for spec in scope["compositions"]:
        sides = {side: digests[spec[side]] for side in ("caller", "callee")}
        route = f"{spec['caller']} -> {spec['callee']}"
        require(
            measured["compositionProofs"].get(route) is True,
            f"{route}: the linked proofs were not checked",
        )
        compositions.append(
            {
                "caller": spec["caller"],
                "callee": spec["callee"],
                "proofVerification": "Both proofs verified for one intent and refused another.",
                "modelAgreement": model_agreement(tree, spec["modelAgreement"]),
                "trustedObservation": receipt(tree, scope, profile, spec["receipt"], None, sides),
            }
        )
    require(
        len(measured["constructorSchemas"]) == len(constructors)
        and len(measured["compositionProofs"]) == len(compositions),
        "the build measured extra subjects",
    )
    build = tree.json(ZKIR_BUILD)
    return {
        "schemaVersion": 1,
        "kind": KIND,
        "releaseStatus": STATUS,
        "releaseApproved": False,
        "source": {
            "commit": tree.commit,
            "tree": tree.tree,
            "files": {name: sha256(tree.read(name)) for name in BUILD_INPUTS},
        },
        "profile": {
            "name": profile,
            "file": scope["profile"],
            "sha256": sha256(tree.read(scope["profile"])),
        },
        "network": scope["network"],
        "versions": {
            "lean": tree.read("lean-toolchain").decode().strip(),
            "rust": RUST,
            "zkir": {name: build[name] for name in ZKIR_PINS},
        },
        "fingerprints": fingerprints(tree, scope),
        "parameters": {f"bls_midnight_2p{k}": pin for k, pin in scope["parameters"].items()},
        "commands": commands(scope),
        "operations": operations,
        "constructors": constructors,
        "compositions": compositions,
        "hostArtifacts": [
            host_artifacts(tree, profile, spec, digests[spec["operation"]])
            for spec in scope["hostArtifacts"] if not paused(spec["file"])
        ],
        "lifecycle": [lifecycle(tree, scope, spec) for spec in scope["lifecycle"]],
        "limits": LIMITS,
    }


def measurements(manifest):
    """Extract only the fields that a build measures."""
    try:
        return {
            "operations": {
                row["operation"]: {name: row[name] for name in ("k", "artifacts", "keys", "proof")}
                for row in manifest["operations"]
            },
            "constructorSchemas": {
                row["contract"]: row["schemaSha256"] for row in manifest["constructors"]
            },
            "compositionProofs": {
                f"{row['caller']} -> {row['callee']}": True for row in manifest["compositions"]
            },
        }
    except (KeyError, TypeError, AttributeError):
        raise ReleaseError("the manifest is incomplete") from None


def unreceipted(manifest):
    """Measured digests that no finalized receipt names. Only a rebuild supports them."""
    linked = {}
    for row in manifest["compositions"]:
        for side in ("caller", "callee"):
            linked.setdefault(row[side], set()).update(
                name.split(".")[1]
                for name in row["trustedObservation"]["binds"]
                if name.startswith(side)
            )
    result = {}
    for row in manifest["operations"]:
        bound = linked.get(row["operation"], set()).union(
            *(part["binds"] for part in row["evidence"]["trustedObservation"])
        )
        result[row["operation"]] = sorted({*row["artifacts"], *row["keys"]} - bound)
    return result


def check(raw, root=ROOT, ancestor="HEAD"):
    """Recompute a manifest from its own commit and require the same bytes."""
    require(len(raw) <= MANIFEST_LIMIT, "the manifest is too large to review")
    manifest = parse(raw, "manifest")
    require(isinstance(manifest, dict) and manifest.get("kind") == KIND, "not a release manifest")
    require(
        manifest.get("releaseApproved") is False and manifest.get("releaseStatus") == STATUS,
        f"the manifest must say {STATUS}",
    )
    source = manifest.get("source")
    require(isinstance(source, dict), "the manifest names no source")
    tree = Tree(source.get("commit"), root)
    reviewed = subprocess.run(
        ["git", "merge-base", "--is-ancestor", tree.commit, ancestor],
        cwd=root,
        capture_output=True,
        check=False,
    )
    require(reviewed.returncode == 0, f"commit {tree.commit} is not in the history of {ancestor}")
    expected = describe(tree, measurements(manifest))
    changed = sorted(
        name
        for name in expected.keys() | manifest.keys()
        if expected.get(name) != manifest.get(name)
    )
    require(not changed, f"fields differ from commit {tree.commit}: {', '.join(changed)}")
    require(encoded(expected) == raw, "the manifest is not in canonical form")
    return manifest


def run(command, cwd, env=None, timeout=3600):
    result = subprocess.run(
        [str(part) for part in command],
        cwd=cwd,
        env=env,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    if result.returncode:
        output = (result.stdout + result.stderr)[-4000:]
        raise ReleaseError(f"{command[0]} exited with {result.returncode}\n{output}")
    return result


def measure(path):
    require(path.is_file() and not path.is_symlink(), f"no regular file at {path.name}")
    data = path.read_bytes()
    require(0 < len(data) <= FILE_LIMIT, f"{path.name} is empty or too large")
    return {"bytes": len(data), "sha256": sha256(data)}


def artifact_paths(scope, spec, compiled):
    directory, name = compiled / spec["source"], spec["operation"]
    paths = {role: directory / (name + suffix) for role, suffix in SUFFIXES.items()}
    paths["metadata"] = directory / "noctium.json"
    paths["typescriptBinding"] = directory / "bindings/typescript" / f"{name}.ts"
    return {role: paths[role] for role in roles(scope, spec)}


def checked_zkir(directory, reviewed):
    """Accept only a ZKIR build with the reviewed source, lockfile and Rust version."""
    build = parse((directory / "build-manifest.json").read_bytes(), "build-manifest.json")
    require(all(build[name] == reviewed[name] for name in ZKIR_PINS), "different ZKIR toolchain")
    binary = directory / "bin/zkir"
    require(sha256(binary.read_bytes()) == build["binarySha256"], "the ZKIR binary was replaced")
    return binary.resolve(), build


def staged_parameters(source, destination, scope):
    destination.mkdir()
    for k, pin in scope["parameters"].items():
        name = f"bls_midnight_2p{k}"
        data = (source / name).read_bytes()
        require(sha256(data) == pin, f"{name} is not the pinned parameter file")
        (destination / name).write_bytes(data)
    return destination


def generate_keys(scope, work, zkir, parameters):
    env = {
        **os.environ,
        "MIDNIGHT_PP": str(parameters),
        "MIDNIGHT_PARAM_SOURCE": "file:///unavailable/",
    }
    keys = work / "keys"
    keys.mkdir()
    for spec in scope["operations"]:
        circuit = artifact_paths(scope, spec, work / "compiled")["circuit"]
        # The command may write beside its input, so give it a copy.
        copy = keys / f"{spec['operation']}.zkir"
        copy.write_bytes(circuit.read_bytes())
        run(
            [
                zkir,
                "compile",
                copy,
                *(keys / f"{spec['operation']}.{end}" for end in KEYS.values()),
            ],
            work,
            env,
        )
        require(copy.read_bytes() == circuit.read_bytes(), f"key generation changed {copy.name}")
    return keys


def passed(result, case):
    require(
        re.search(rf"^test {case} \.\.\. ok$", result.stdout, re.MULTILINE)
        and "test result: ok. 1 passed; 0 failed" in result.stdout,
        f"{case} did not run",
    )


def verify_proofs(scope, work, source, keys, parameters):
    """Run the native proof test over the built files and return its report by operation."""
    rows = []
    for spec in scope["operations"]:
        paths = artifact_paths(scope, spec, work / "compiled")
        rows.append(
            {
                "operation": spec["operation"],
                "k": spec["k"],
                "circuit": str(paths["circuit"]),
                "plan": str(paths["plan"]),
                **{role: str(keys / f"{spec['operation']}.{end}") for role, end in KEYS.items()},
                "parameters": str(parameters / f"bls_midnight_2p{spec['k']}"),
                "parametersSha256": scope["parameters"][str(spec["k"])],
            }
        )
    (work / "proof-input.json").write_bytes(encoded({"operations": rows}))
    report = work / "proof-report.json"
    env = {
        **os.environ,
        # The archive keeps the commit's file times, so Cargo would reuse older programs.
        "CARGO_TARGET_DIR": str(source / "runtime/target"),
        "NOCTIUM_RELEASE_PROOF_INPUT": str(work / "proof-input.json"),
        "NOCTIUM_RELEASE_PROOF_REPORT": str(report),
        "NOCTIUM_ELIGIBILITY_PAIR_DIR": str(work / "compiled/escrow"),
        "NOCTIUM_ELIGIBILITY_PAIR_SRS_DIR": str(parameters),
    }
    case = "release_keys_verify_and_refuse_wrong_bindings"
    passed(run(cargo_test("release_proofs", case), source, env, 7200), case)
    case = "eligibility_registry_and_vault_proofs_bind_one_intent"
    passed(run(cargo_test("eligibility_escrow_proof_pair", case), source, env, 7200), case)
    result = {}
    for row in parse(report.read_bytes(), "proof report")["operations"]:
        result[row["operation"]] = {
            name: value for name, value in row.items() if name not in ("operation", "k")
        }
    return result


def constructor_schemas(scope, compiled):
    """Digest each constructor schema in the form that the deployment records use."""
    result = {}
    sources = {row["operation"]: row["source"] for row in scope["operations"]}
    for spec in scope["constructors"]:
        metadata = parse(
            (compiled / sources[spec["operation"]] / "noctium.json").read_bytes(), "noctium.json"
        )
        (contract,) = [row for row in metadata["contracts"] if row["name"] == spec["contract"]]
        text = json.dumps(contract["constructor"], sort_keys=True, separators=(",", ":")) + "\n"
        result[spec["contract"]] = sha256(text.encode())
    return result


def extract(tree, destination):
    destination.mkdir()
    with tarfile.open(fileobj=io.BytesIO(tree.git("archive", tree.commit))) as archive:
        for member in archive.getmembers():
            require(
                not PurePosixPath(member.name).is_absolute()
                and ".." not in PurePosixPath(member.name).parts,
                "unsafe path in the archive",
            )
        archive.extractall(destination, filter="data")


def build_measurements(tree, work, zkir, parameters, lake_cache):
    """Compile one commit from an empty build directory and measure its outputs."""
    scope, source = tree.json(SCOPE), work / "source"
    extract(tree, source)
    env = {**os.environ, "LAKE_ARTIFACT_CACHE": "false", "LAKE_RESTORE_ARTIFACTS": "false"}
    env = {**os.environ} if lake_cache else {**env, "LAKE_CACHE_DIR": str(work / "lake-cache")}
    run(["lake", "build", "noctium"], source, env)
    compiled = work / "compiled"
    compiled.mkdir()
    for name in scope["sources"]:
        run(compile_command(scope, name, compiled / name), source, env)
    parameters = staged_parameters(parameters, work / "parameters", scope)
    keys = generate_keys(scope, work, zkir, parameters)
    proofs = verify_proofs(scope, work, source, keys, parameters)
    return {
        "operations": {
            spec["operation"]: {
                "k": spec["k"],
                "artifacts": {
                    role: measure(path)
                    for role, path in artifact_paths(scope, spec, compiled).items()
                },
                "keys": {
                    role: measure(keys / f"{spec['operation']}.{end}") for role, end in KEYS.items()
                },
                "proof": proofs[spec["operation"]],
            }
            for spec in scope["operations"]
        },
        "constructorSchemas": constructor_schemas(scope, compiled),
        "compositionProofs": {
            f"{row['caller']} -> {row['callee']}": True for row in scope["compositions"]
        },
    }


def builder_record(tree, manifest, zkir_build, lake_cache):
    lean = subprocess.run(
        ["lean", "--version"], cwd=ROOT, capture_output=True, text=True, check=True
    ).stdout
    rust = subprocess.run(
        ["rustc", f"+{RUST}", "--version"], capture_output=True, text=True, check=True
    ).stdout
    provider = "github-actions" if os.environ.get("GITHUB_ACTIONS") == "true" else "local"
    return {
        "schemaVersion": 1,
        "kind": "noctium-release-builder",
        "releaseApproved": False,
        "manifestSha256": sha256(manifest),
        "source": {"commit": tree.commit, "tree": tree.tree},
        "platform": {
            "system": platform.system(),
            "release": platform.release(),
            "machine": platform.machine(),
        },
        "tools": {
            "lean": lean.strip(),
            "rust": rust.strip(),
            "zkirHost": zkir_build["host"],
            "zkirBinarySha256": zkir_build["binarySha256"],
        },
        "sharedLakeCache": lake_cache,
        "run": {
            "provider": provider,
            "id": os.environ.get("GITHUB_RUN_ID", ""),
            "attempt": os.environ.get("GITHUB_RUN_ATTEMPT", ""),
        },
    }


def build(args):
    head = subprocess.run(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True, check=True
    )
    tree = Tree(head.stdout.strip())
    require(
        not tree.git("status", "--porcelain", "--untracked-files=no"),
        "commit or remove local changes first",
    )
    require(not args.output.exists(), f"{args.output} already exists")
    zkir, zkir_build = checked_zkir(args.zkir.resolve(), tree.json(ZKIR_BUILD))
    base = ROOT / "build/experiments"
    base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base, prefix="release.") as directory:
        measured = build_measurements(
            tree, Path(directory).resolve(), zkir, args.parameters.resolve(), args.shared_lake_cache
        )
    raw = encoded(describe(tree, measured))
    require(len(raw) <= MANIFEST_LIMIT, "the manifest is too large to review")
    args.output.mkdir(parents=True)
    (args.output / "manifest.json").write_bytes(raw)
    (args.output / "builder.json").write_bytes(
        encoded(builder_record(tree, raw, zkir_build, args.shared_lake_cache))
    )
    return {"manifestSha256": sha256(raw), "bytes": len(raw), "releaseStatus": STATUS}


BUILDER_FIELDS = {
    "schemaVersion",
    "kind",
    "releaseApproved",
    "manifestSha256",
    "source",
    "platform",
    "tools",
    "sharedLakeCache",
    "run",
}


def compare(directories, root=ROOT):
    """Require two different builders to have produced one manifest."""
    manifests = [(path / "manifest.json").read_bytes() for path in directories]
    if manifests[0] != manifests[1]:
        left, right = (parse(raw, "manifest") for raw in manifests)
        changed = sorted(
            name for name in left.keys() | right.keys() if left.get(name) != right.get(name)
        )
        raise ReleaseError(f"the builders disagree on {', '.join(changed) or 'formatting'}")
    manifest = check(manifests[0], root)
    records = [parse((path / "builder.json").read_bytes(), "builder.json") for path in directories]
    for record in records:
        require(
            isinstance(record, dict)
            and set(record) == BUILDER_FIELDS
            and record["releaseApproved"] is False
            and record["manifestSha256"] == sha256(manifests[0])
            and record["source"] == {name: manifest["source"][name] for name in ("commit", "tree")},
            "a builder record describes another manifest",
        )
    first, second = records
    require(
        first["tools"]["zkirBinarySha256"] != second["tools"]["zkirBinarySha256"],
        "both builders used one ZKIR binary",
    )
    require(
        first["platform"]["system"] != second["platform"]["system"],
        "both builders ran one operating system",
    )
    return {
        "schemaVersion": 1,
        "kind": "noctium-release-comparison",
        "releaseApproved": False,
        "releaseStatus": STATUS,
        "manifestSha256": sha256(manifests[0]),
        "source": manifest["source"],
        "operations": [row["operation"] for row in manifest["operations"]],
        "builders": sorted(records, key=lambda record: record["platform"]["system"]),
        "independence": {
            "differentOperatingSystems": True,
            "differentOwners": False,
            "recordsSigned": False,
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    actions = parser.add_subparsers(dest="action", required=True)
    make = actions.add_parser("build", help="build HEAD and write manifest.json and builder.json")
    make.add_argument(
        "--zkir", type=Path, required=True, help="bootstrap-native.mjs output directory"
    )
    make.add_argument(
        "--parameters", type=Path, required=True, help="directory of bls_midnight_2pN files"
    )
    make.add_argument(
        "--shared-lake-cache", action="store_true", help="reuse the configured Lake cache"
    )
    make.add_argument("output", type=Path)
    review = actions.add_parser("check", help="check a manifest against its commit in this clone")
    review.add_argument("manifest", type=Path)
    pair = actions.add_parser("compare", help="compare two build directories")
    pair.add_argument("first", type=Path)
    pair.add_argument("second", type=Path)
    args = parser.parse_args()
    try:
        if args.action == "build":
            result = build(args)
        elif args.action == "compare":
            result = compare((args.first, args.second))
        else:
            raw = args.manifest.read_bytes()
            manifest = check(raw)
            result = {
                "manifestSha256": sha256(raw),
                "releaseStatus": STATUS,
                "commit": manifest["source"]["commit"],
                "supportedOnlyByRebuild": unreceipted(manifest),
            }
    except (ReleaseError, OSError, subprocess.SubprocessError) as error:
        print(f"release manifest refused: {error}", file=sys.stderr)
        return 1
    print(encoded(result).decode(), end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
