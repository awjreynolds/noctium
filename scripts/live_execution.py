import hashlib
import json
import os
import runpy
import subprocess
from pathlib import Path

from execution_identity import reusable_run
from live_inputs import driver_files, run_files, tool_inputs

BASE = {"abi", "source", "circuit", "plan", "metadata", "profile", "toolchain", "proverKey", "verifierKey"}
WITNESS = {"witnessBinding", "witnessControl"}
MANIFEST = {"schemaVersion", "kind", "profile", "ledgerRevision", "zkirRevision", "compiler", "stages", "entries"}
RECIPE = {"test", "roles", "entries", "expect", "rows", "env", "prefix", "program", "nest",
          "client", "asserted", "partial", "with", "compare", "indexer", "inputs"}


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, allow_nan=False).encode()).hexdigest()


def unique(pairs):
    if len(dict(pairs)) != len(pairs):
        raise ValueError("duplicate manifest field")
    return dict(pairs)


def payload(folder, artifact, compiler, profile):
    raw = (folder / "manifest.json").read_bytes()
    manifest = json.loads(raw, object_pairs_hook=unique)
    if (set(manifest) != MANIFEST or manifest["schemaVersion"] != 2 or
            manifest["kind"] != "noctium-public-entrypoint-bundle" or manifest["profile"] != profile or
            hashlib.sha256(raw).hexdigest() != artifact["manifestSha256"] or
            set(manifest["compiler"]) != {"sourceDigest", "implementation", "toolchain"} or
            manifest["compiler"].pop("sourceDigest") != compiler or artifact["compilerDigest"] != compiler):
        raise ValueError("unbound manifest")
    files = {}
    paths = {"manifest.json"}
    for entry in manifest["entries"]:
        if set(entry) != {"role", "name", "path", "size", "sha256"}:
            raise ValueError("unknown entry")
        path = folder / entry["path"]
        if (entry["role"] in files or entry["path"] in paths or path.is_symlink() or
                not path.resolve().is_relative_to(folder.resolve()) or not path.is_file() or
                path.stat().st_size != entry["size"] or type(entry["size"]) is not int):
            raise ValueError("invalid bundle entry")
        with path.open("rb") as stream:
            actual = hashlib.file_digest(stream, "sha256").hexdigest()
        if actual != entry["sha256"]:
            raise ValueError("changed bundle bytes")
        files[entry["role"]] = actual
        paths.add(entry["path"])
    if set(files) not in (BASE, BASE | WITNESS) or any(
            path.is_symlink() or (path.is_file() and str(path.relative_to(folder)) not in paths)
            for path in folder.rglob("*")):
        raise ValueError("unexpected bundle inventory")
    witness = {key: files.pop(key) for key in WITNESS if key in files}
    return files | {"manifestPayload": digest(manifest), "witness": digest(witness),
                    "operation": digest([artifact["source"], artifact["entrypoint"]])}


def decision(stored, subject, recipe, raw):
    if (type(stored) is not dict or stored.keys() != {"inputs", "receipt"} or
            stored["receipt"] != hashlib.sha256(raw).hexdigest() or
            not reusable_run(stored["inputs"], subject, set(recipe["entries"]))):
        return None
    record = json.loads(raw, object_pairs_hook=unique)
    inputs = stored["inputs"]
    if (record["program"]["sha256"] != inputs["runtimeBinary"] or
            set(record["artifacts"]) != set(recipe["entries"]) or
            record["test"] != recipe["test"] or record["rows"] != recipe["rows"]):
        return None
    for label, entry in record["artifacts"].items():
        if entry["compilerDigest"] != inputs["compiler"] or (
                entry["source"] + "#" + entry["entrypoint"] != recipe["entries"][label]):
            return None
        for role, key in (("circuit", "circuitSha256"), ("plan", "impactPlanSha256"),
                          ("profile", "profileSha256"), ("proverKey", "proverKeySha256"),
                          ("verifierKey", "verifierKeySha256")):
            if entry[key] != inputs["bundles"][label][role]:
                return None
    return f"run reused, made on compiler {inputs['compiler']}; the present compiler emits the same bytes"


def extra_inputs(recipe):
    return bool({"compare", "indexer", "inputs"} & recipe.keys())


def auxiliary_files(paths):
    result = {}
    for slot, path in paths.items():
        source = Path(path)
        files = [source] if source.is_file() else sorted(f for f in source.rglob("*") if f.is_file())
        if not files or source.is_symlink() or any(f.is_symlink() for f in files):
            raise ValueError("unbound auxiliary input")
        result[slot] = {str(f.relative_to(source)): hashlib.sha256(f.read_bytes()).hexdigest() for f in files}
    return result


def recipe_digest(recipe, manifests):
    pins = manifests if "client" in recipe or "{pin" in json.dumps(recipe) or extra_inputs(recipe) else {}
    return digest([recipe, pins])


def authorization(root, name, recipe, current_compiler, proof, binary_root=None):
    try:
        if type(proof) is not dict or proof.keys() != {"recorded", "current"}:
            return None
        current = proof["current"]
        raw = (root / name).read_bytes()
        if not decision(proof["recorded"], current, recipe, raw):
            return None
        record = json.loads(raw)
        manifests = {label: item["manifestSha256"] for label, item in record["artifacts"].items()}
        if (current["compiler"] != current_compiler or current["receiptPath"] != digest(name) or
                current["recipe"] != recipe_digest(recipe, manifests)):
            return None
        if binary_root is not None:
            binary = binary_root / record["program"]["path"]
            if (binary.is_symlink() or not binary.resolve().is_relative_to(binary_root.resolve()) or
                    hashlib.sha256(binary.read_bytes()).hexdigest() != current["runtimeBinary"]):
                return None
        return proof
    except (ValueError, KeyError, TypeError, AttributeError, OSError):
        return None


def checkout_subject(root, name, recipe, runner):
    live = runpy.run_path(str(root / "scripts/replay-live-receipts.py"))
    record = json.loads((root / name).read_bytes(), object_pairs_hook=unique)
    target = root / "build/native-220/target"
    binary = target / record["program"]["path"]
    if binary.is_symlink() or not binary.resolve().is_relative_to(target.resolve()):
        raise ValueError("unbound live program")
    live["program_record"] = lambda _: {"sha256": live["replay"]["digest_path"](binary)}
    cache = Path(os.environ.get("MIDNIGHT_PP", root / "build/verified-params"))
    built = {label: live["bundle"](runner, recipe, label) for label in recipe["entries"]}
    return subject_for(name, recipe, built, cache, runner, live, SHARED_LEDGER)


def current_authorization(root, name, recipe, current_compiler, runner):
    path = root / "build/evidence-refresh/checked" / digest(name)
    try:
        proof = json.loads(path.read_bytes(), object_pairs_hook=unique)
        if (proof["recorded"]["inputs"] != proof["current"] or
                not authorization(root, name, recipe, current_compiler, proof, root / "build/native-220/target")):
            return None
        if proof["current"] != checkout_subject(root, name, recipe, runner):
            return None
        return proof
    except (ValueError, KeyError, TypeError, OSError, AttributeError, subprocess.SubprocessError):
        return None


FRESH_LEDGER, SHARED_LEDGER = "fresh-development-ledger", "shared-development-ledger"


def contract_sources(recipe):
    return sorted({entry.split("#")[0] for entry in recipe["entries"].values()})


def subject_for(name, recipe, built, cache, runner, live, ledger=FRESH_LEDGER):
    if recipe.keys() - RECIPE or not {"test", "entries", "expect", "rows", "roles"} <= recipe.keys():
        return None
    replay, root, chain = live["replay"], live["ROOT"], live["CHAIN"]
    compiler = replay["committed_compiler"](root, *contract_sources(recipe)).digest
    sources = set()
    payloads, parameters = {}, {}
    for label, (folder, artifact) in built.items():
        if artifact["source"] + "#" + artifact["entrypoint"] != recipe["entries"][label]:
            raise ValueError("wrong live operation")
        sources.update(replay["lean_closure"](artifact["source"]))
        payloads[label] = payload(folder, artifact, compiler, live["PROFILE"])
        parameters[label] = replay["digest_path"](Path(cache) / f"bls_midnight_2p{artifact['k']}")
    other = auxiliary_files(live["given_inputs"](runner, recipe))
    manifests = {label: item["manifestSha256"] for label, (_, item) in built.items()}
    return {
        "compiler": compiler, "runtimeBinary": live["program_record"](recipe)["sha256"],
        "runtimeInputs": replay["digest_files"](root / f for f in run_files(root, recipe, {})),
        "sourceClosure": replay["digest_files"](sources),
        "test": digest(recipe["test"]), "recipe": recipe_digest(recipe, manifests),
        "driver": replay["digest_files"](driver_files(root, recipe)),
        "parameters": digest([parameters, replay["digest_path"](Path(cache)), other]),
        "profile": replay["digest_path"](root / replay["PROFILE"]), "nodeImage": digest([chain["NODE_IMAGE"], chain["RELAY_IMAGE"], chain["INDEXER_IMAGE"] if recipe.get("indexer") else None]),
        "genesis": chain["GENESIS"], "network": digest([chain["SPEC_VERSION"], chain["TRANSACTION_VERSION"]]),
        "buildOptions": digest(live["BUILD_OPTIONS"]), "tools": digest(tool_inputs(live, recipe, runner)),
        "initialState": digest([ledger, chain["GENESIS"]]),
        "receiptPath": digest(name), "bundles": payloads}
