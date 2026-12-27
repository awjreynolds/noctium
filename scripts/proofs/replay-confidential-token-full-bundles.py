#!/usr/bin/env python3
"""Build the complete, pinned ConfidentialToken bundle set for local qualification."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CACHE = ROOT.parents[2] if ROOT.parent.name == "worktrees" else ROOT
SOURCE = ROOT / "examples/openzeppelin/ConfidentialToken.lean"
PROFILE = ROOT / "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
TOOL_MANIFEST = CACHE / "build/zkir/build-manifest.json"
PARAMS = CACHE / "build/verified-params"
DEFAULT_OUT = CACHE / "build/experiments/confidential-token-full-bundles"
VERIFIED_TOOL = runpy.run_path(str(ROOT / "scripts/zkir/native_tool.py"))["verified_tool"]
PROFILE_SHA = "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871"
committed_compiler = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))["committed_compiler"]
PARAMETERS = runpy.run_path(str(ROOT / "scripts/proving_parameters.py"))
SRS = PARAMETERS["SRS"]
LIMIT = 1 << 30
KEY_FILES = {"proverKey": ".prover", "verifierKey": ".verifier"}
HOST_STATE_TESTS = (
    "witness_execution::tests::mint_failure_release_keeps_the_admitted_host_state",
    "proof::tests::staged_installation_and_authority_rotation_bind_current_state",
)
# Both local replays must use the executable Cargo reports for this build.
BUILD = runpy.run_path(str(Path(__file__).with_name("replay-confidential-token-funded-public.py")))
DEFAULT_ENV = BUILD["local_env"]()


def sha(path: Path) -> str:
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def checked(path: Path, expected: str) -> Path:
    if not path.is_file() or sha(path) != expected:
        raise RuntimeError(f"missing or changed pinned input: {path}")
    return path


def run(*args: str, env: dict[str, str] | None = None, timeout: int = 1800) -> subprocess.CompletedProcess[str]:
    result = subprocess.run(args, cwd=ROOT, env=env or DEFAULT_ENV,
                            text=True, capture_output=True, timeout=timeout)
    if result.returncode:
        raise RuntimeError(f"{' '.join(args[:3])} failed:\nstdout:\n{result.stdout[-3000:]}"
                           f"\nstderr:\n{result.stderr[-1000:]}")
    return result


def parameter(k: int) -> Path:
    path = PARAMS / f"bls_midnight_2p{k}"
    try:
        return checked(path, SRS[k])
    except RuntimeError as error:
        raise RuntimeError(f"{error}. Run python3 scripts/proving_parameters.py "
                           f"--fetch {PARAMS}") from error


def selection(role: str, name: str, path: Path) -> dict[str, str]:
    if not path.is_file():
        raise RuntimeError(f"missing bundle input: {path}")
    return {"role": role, "name": name, "input": str(path)}


def verify_aliases(entries: list[dict], emitted: Path, ir: Path) -> None:
    for entry in entries:
        name = entry["name"]
        original = emitted / entry["nativeCircuitFile"]
        alias = ir / (name + ".zkir")
        if sha(alias) != sha(original):
            raise RuntimeError(f"wrong circuit alias: {name}")


def program_keys(zkir: Path, ir: Path, keys: Path, env: dict[str, str]) -> Path:
    """Let the reviewed ZKIR program make both keys of every circuit."""
    run(str(zkir), "compile-many", str(ir), str(keys), env=env, timeout=7200)
    expected = {circuit.stem + suffix for circuit in ir.iterdir() for suffix in KEY_FILES.values()}
    made = {path.name for path in keys.iterdir()}
    if made != expected:
        raise RuntimeError(f"the ZKIR program made other key files: {sorted(made ^ expected)}")
    return keys


def bundle_keys(bundle: Path, pin: str, program: Path) -> dict[str, str]:
    """Return the digests of both key files in a bundle.

    The bundle manifest must name the same digests, and the keys that the ZKIR program made
    for this circuit, in the directory `program`, must have them too.
    """
    manifest = json.loads(checked(bundle / "manifest.json", pin).read_bytes())
    digests = {}
    for role, suffix in KEY_FILES.items():
        entries = [entry for entry in manifest["entries"] if entry["role"] == role]
        if len(entries) != 1:
            raise RuntimeError(f"expected one {role} in bundle {bundle.name}, got {len(entries)}")
        digest = sha(bundle / entries[0]["path"])
        if digest != entries[0]["sha256"]:
            raise RuntimeError(f"{role} of bundle {bundle.name} differs from its manifest")
        made = sha(program / (bundle.name + suffix))
        if digest != made:
            raise RuntimeError(f"{role} of bundle {bundle.name} has the digest {digest}, "
                               f"but the ZKIR program made {made}")
        digests[f"{role}Sha256"] = digest
    return digests


def alternate_source_bundle(original: Path, scratch: Path, compiler_digest: str, tool: Path) -> tuple[Path, str]:
    """Assemble a separately pinned bundle with changed source authority."""
    manifest = json.loads((original / "manifest.json").read_text())
    changed = scratch / "changed-source.lean"
    source_entries = [entry for entry in manifest["entries"] if entry["role"] == "source"]
    if len(source_entries) != 1:
        raise RuntimeError("source authority control needs one source")
    changed.write_bytes((original / source_entries[0]["path"]).read_bytes()
                        + b"\n-- changed source authority control\n")
    files = [selection(entry["role"], entry["name"],
                       changed if entry["role"] == "source" else original / entry["path"])
             for entry in manifest["entries"] if entry["role"] not in ("proverKey", "verifierKey")]
    recipe = scratch / "changed-source.recipe.json"
    recipe.write_text(json.dumps({"schemaVersion": 2, "compilerDigest": compiler_digest,
                                  "files": files}, sort_keys=True) + "\n")
    alternate = scratch / "changed-source-bundle"
    env = {**DEFAULT_ENV, "MIDNIGHT_PP": str(PARAMS)}
    pin = json.loads(run(str(tool), "assemble", str(recipe), str(alternate),
                         env=env).stdout)["manifestSha256"]
    run(str(tool), "verify", str(alternate), pin, env=env)
    return alternate, pin


def exact_test(env: dict[str, str], target: list[str], name: str) -> None:
    result = run("cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
                 "runtime/Cargo.toml",
                 *target, name, "--", "--ignored", "--exact", env=env, timeout=1800)
    lines = [line for line in result.stdout.splitlines() if line.startswith("test ")]
    if (len(lines) != 2 or lines[0] != f"test {name} ... ok"
            or not lines[1].startswith("test result: ok. 1 passed; 0 failed; 0 ignored;")):
        raise RuntimeError(f"expected one successful test: {name}")


def host_state_tests(env: dict[str, str], bundles: Path, names: list[str],
                     authority: Path) -> None:
    """Run the library tests that install all bundles or keep host state after a failed mint."""
    pins = json.loads(authority.read_text())["operations"]
    index = bundles.parent / "staged-index.json"
    index.write_text(json.dumps([{"name": name, "directory": str(bundles / name),
                                  "manifestSha256": pins[name]["manifestSha256"]}
                                 for name in names]))
    env = {**env, "NOCTIUM_MINT_FAILURE_BUNDLES": str(bundles),
           "NOCTIUM_MINT_FAILURE_PINS": str(authority), "NOCTIUM_MINT_FAILURE_SRS": str(PARAMS),
           "NOCTIUM_STAGED_BUNDLE_INDEX": str(index),
           "NOCTIUM_STAGED_BUNDLE_INDEX_SHA256": sha(index)}
    for name in HOST_STATE_TESTS:
        exact_test(env, ["--lib"], name)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    destinations = parser.add_mutually_exclusive_group()
    destinations.add_argument("--output", type=Path)
    destinations.add_argument("--check-mint-failure", action="store_true",
                              help="run the offline host-state tests and discard all bundles")
    parser.add_argument("--preflight-only", action="store_true",
                        help="build current compiler, emit, and check circuit/SRS identity without keygen")
    args = parser.parse_args()
    if args.check_mint_failure:
        if args.preflight_only:
            parser.error("the mint failure check requires key generation")
        DEFAULT_OUT.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=DEFAULT_OUT.parent, prefix="mint-failure.") as work:
            qualify(args, Path(work) / "qualification")
    else:
        qualify(args, (args.output or DEFAULT_OUT).resolve())


def qualify(args: argparse.Namespace, output: Path) -> None:
    if output.exists():
        raise RuntimeError(f"output already exists; choose a fresh directory: {output}")
    if not output.is_relative_to(CACHE / "build"):
        raise RuntimeError("output must be under the project build directory")
    checked(PROFILE, PROFILE_SHA)
    zkir = VERIFIED_TOOL(TOOL_MANIFEST.parent)
    if run("git", "status", "--porcelain", "--", "Noctium", str(SOURCE.relative_to(ROOT))).stdout:
        raise RuntimeError("compiler or ConfidentialToken source has uncommitted changes")
    revision = run("git", "rev-parse", "HEAD").stdout.strip()
    source_sha = sha(SOURCE)
    tool = BUILD["build_bundle_tool"](DEFAULT_ENV)
    output.mkdir(parents=True)
    scratch = output / "scratch"
    scratch.mkdir()
    success = False
    try:
        emitted = scratch / "emitted"
        emitted.mkdir()
        run("lake", "build", "noctium", "Noctium:shared", timeout=1800)
        compiler = committed_compiler(ROOT, SOURCE.relative_to(ROOT), PROFILE.relative_to(ROOT))
        run("lake", "env", "lean", "--run", "NoctiumMain.lean", "compile", str(SOURCE),
            "--target", str(PROFILE.relative_to(ROOT)), "--emit", "ledger", "--emit", "witness",
            "--output", str(emitted), timeout=1800)
        metadata = json.loads((emitted / "noctium.json").read_text())
        contracts = [c for c in metadata["contracts"] if c["name"] == "OpenZeppelinPort.ConfidentialToken"]
        if len(contracts) != 1:
            raise RuntimeError("expected one ConfidentialToken contract")
        entries = contracts[0]["entrypoints"]
        names = [entry["name"] for entry in entries]
        if (len(names) != 16 or len(set(names)) != 16
            or any(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name) is None for name in names)):
            raise RuntimeError(f"expected 16 distinct exported operations, got {names}")
        witness_plans = {plan["entrypoint"]: plan for plan in metadata["hostWitnessPlans"]
                         if plan.get("contract") == "OpenZeppelinPort.ConfidentialToken"
                         and plan.get("target") == "entrypoint"}
        if not set(witness_plans) <= set(names):
            raise RuntimeError("witness plan names an unknown operation")
        circuits = [emitted / entry["nativeCircuitFile"] for entry in entries]
        for entry, circuit in zip(entries, circuits):
            paths = [circuit, emitted / entry["nativePlanFile"]]
            if entry["name"] in witness_plans:
                paths.extend((emitted / witness_plans[entry["name"]]["bindingFile"],
                              emitted / witness_plans[entry["name"]]["controlFile"]))
            for path in paths:
                if not path.is_file():
                    raise RuntimeError(f"missing emitted artifact: {path}")
        ir = scratch / "ir"
        ir.mkdir()
        # Pinned zkir compile-many treats the last dot in a stem as an extension.
        # Use unique entrypoint aliases for these dotted Noctium artifact names.
        for entry, circuit in zip(entries, circuits):
            shutil.copyfile(circuit, ir / (entry["name"] + ".zkir"))
        verify_aliases(entries, emitted, ir)
        differing = next(((left, right) for left in entries for right in entries
                          if left["name"] != right["name"]
                          and sha(ir / (left["name"] + ".zkir"))
                          != sha(ir / (right["name"] + ".zkir"))), None)
        if differing is None:
            raise RuntimeError("no distinct circuits for alias substitution control")
        left, right = [ir / (entry["name"] + ".zkir") for entry in differing]
        swapped = scratch / "swapped.zkir"
        left.rename(swapped)
        right.rename(left)
        swapped.rename(right)
        try:
            try:
                verify_aliases(entries, emitted, ir)
            except RuntimeError as error:
                if "wrong circuit alias" not in str(error):
                    raise
            else:
                raise RuntimeError("swapped circuit alias was accepted")
        finally:
            left.rename(swapped)
            right.rename(left)
            swapped.rename(right)
        verify_aliases(entries, emitted, ir)
        mock = run(str(zkir), "mock-compile-many", str(ir), timeout=1800)
        circuit_degrees = [int(k) for k in re.findall(r"\bk=(\d+)\b", mock.stderr)]
        degrees = sorted({PARAMETERS["key_degree"](k) for k in circuit_degrees})
        if len(circuit_degrees) != 16 or any(k not in SRS for k in degrees):
            raise RuntimeError(f"unsupported or missing circuit degrees: {degrees}")
        print("required SRS degrees:", degrees, flush=True)
        for k in degrees:
            parameter(k)
        if args.preflight_only:
            print(json.dumps({"status": "preflight-passed", "operations": len(names),
                              "witnessPlans": len(witness_plans), "degrees": degrees}, sort_keys=True))
            return
        env = DEFAULT_ENV.copy()
        env["MIDNIGHT_PP"] = str(PARAMS)
        program = program_keys(zkir, ir, scratch / "keys", env)
        verify_aliases(entries, emitted, ir)
        bundles = output / "bundles"
        bundles.mkdir()
        pins: dict[str, dict[str, str | int]] = {}
        input_retained = 0
        retained = 0
        for entry in entries:
            name = entry["name"]
            circuit = emitted / entry["nativeCircuitFile"]
            plan = emitted / entry["nativePlanFile"]
            files = [
                selection("source", "examples/openzeppelin/ConfidentialToken.lean", SOURCE),
                selection("circuit", circuit.name, circuit),
                selection("plan", plan.name, plan),
                selection("metadata", "noctium.json", emitted / "noctium.json"),
                selection("abi", "noctium_native.h", compiler.header),
                selection("profile", "target.json", PROFILE),
                selection("toolchain", "native-zkir.json", TOOL_MANIFEST),
            ]
            if name in witness_plans:
                witness = witness_plans[name]
                binding = emitted / witness["bindingFile"]
                control = emitted / witness["controlFile"]
                files.extend((selection("witnessBinding", binding.name, binding),
                              selection("witnessControl", control.name, control)))
            input_retained += sum(Path(item["input"]).stat().st_size for item in files)
            if input_retained > LIMIT:
                raise RuntimeError(f"full bundle set exceeds 1 GiB retained payload limit at {name}")
            recipe = scratch / (name + ".recipe.json")
            recipe.write_text(json.dumps({"schemaVersion": 2, "compilerDigest": compiler.digest,
                                          "files": files}, sort_keys=True) + "\n")
            assembled = json.loads(run(str(tool), "assemble", str(recipe), str(bundles / name),
                                       env=env).stdout)
            pin = assembled["manifestSha256"]
            run(str(tool), "verify", str(bundles / name), pin, env=env)
            manifest_bytes = json.loads((bundles / name / "manifest.json").read_text())
            bundle_bytes = sum(item["size"] for item in manifest_bytes["entries"])
            retained += bundle_bytes
            if retained > LIMIT:
                raise RuntimeError(f"verified bundle set exceeds 1 GiB at {name}")
            pins[name] = {"manifestSha256": pin, "circuitSha256": sha(circuit),
                          "planSha256": sha(plan), **bundle_keys(bundles / name, pin, program),
                          "retainedBytes": bundle_bytes}
        authority = {"schemaVersion": 1, "compilerRevision": compiler.commit,
                     "compilerDigest": compiler.digest,
                     "sourceSha256": source_sha, "metadataSha256": sha(emitted / "noctium.json"),
                     "profileSha256": sha(PROFILE), "zkirBinarySha256": sha(zkir),
                     "bundleToolSha256": sha(tool),
                     "srsSha256": {str(k): sha(PARAMS / f"bls_midnight_2p{k}") for k in degrees},
                     "retainedBytes": retained, "operations": pins}
        authority_path = output / "manifest-pins.json"
        authority_path.write_text(json.dumps(authority, sort_keys=True, indent=2) + "\n")
        first = sorted(pins)[0]
        alternate, alternate_pin = alternate_source_bundle(bundles / first, scratch, compiler.digest, tool)
        test_env = env.copy()
        # The Rust substitution test clones one bundle under std::env::temp_dir().
        test_env["TMPDIR"] = str(scratch)
        test_env["NOCTIUM_TOKEN_FULL_BUNDLES_DIR"] = str(bundles)
        test_env["NOCTIUM_TOKEN_FULL_BUNDLES_PINS"] = str(authority_path)
        test_env["NOCTIUM_TOKEN_ALT_SOURCE_BUNDLE"] = str(alternate)
        test_env["NOCTIUM_TOKEN_ALT_SOURCE_SHA256"] = alternate_pin
        exact_test(test_env, ["--test", "confidential_token_full_bundles"],
                   "complete_token_bundles_admit_and_reject_substitutions")
        if args.check_mint_failure:
            host_state_tests(test_env, bundles, names, authority_path)
        if run("git", "rev-parse", "HEAD").stdout.strip() != revision or sha(SOURCE) != source_sha:
            raise RuntimeError("source revision changed during qualification")
        success = True
        evidence = ({"mintFailure": "passed", "stagedInstallation": "passed",
                     "bundleBytes": retained} if args.check_mint_failure
                    else {"pins": str(authority_path), "retainedBytes": retained})
        print(json.dumps({"status": "passed", "operations": len(pins), **evidence}, sort_keys=True))
    finally:
        shutil.rmtree(scratch, ignore_errors=True)
        if not success:
            shutil.rmtree(output, ignore_errors=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, RuntimeError, ValueError, subprocess.TimeoutExpired) as error:
        raise SystemExit(str(error)) from error
