#!/usr/bin/env python3
"""Build the complete, pinned ConfidentialToken bundle set for local qualification."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import resource
import runpy
import shutil
import subprocess
import sys
import tempfile
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
CACHE = ROOT.parents[2] if ROOT.parent.name == "worktrees" else ROOT
SOURCE = ROOT / "examples/openzeppelin/ConfidentialToken.lean"
PROFILE = ROOT / "profiles/midnight-ledger-9-zkir-3.2.1-target.json"
LEDGER = ROOT / "tests/deployment57-public/ledger.params"
TOOL_MANIFEST = CACHE / "build/experiments/1608-zkir/build-manifest.json"
ZKIR = CACHE / "build/experiments/1608-zkir/bin/zkir"
PARAMS = CACHE / "build/verified-params/ledger-9-zkir-321"
DEFAULT_OUT = CACHE / "build/experiments/confidential-token-full-bundles"
ZKIR_REVISION = "7a51b3385bbf4bce3604df87a7c70867c9ab43c0"
ZKIR_SHA = "79af7ed59269715ffdba3f356c986c8b89dda813607ca1d6c9d16997dffe81bc"
TOOL_MANIFEST_SHA = "57f2421c17b36c61de021e0a786ab8b5ab48891aec4220a22989fbbb61b7984b"
PROFILE_SHA = "02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093"
LEDGER_SHA = "6b7cd98fb0b10d884db5b357877c7c26bf17f28a726918321a619913e90f7679"
SRS = {
    6: "cf2ad6be7d0fedf5bec2aaa35f6be4aca33053d74268fdf5aa54fcb2891ea6df",
    7: "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d",
    8: "909b707551eaaea79828e883cde6fc46ab15986c3b1d791bed462c9e2805c933",
    9: "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    10: "46b2290933cbed4c378889e4ba971f1a92888331ffb09466acd4ff61a1e2cb42",
    11: "9901589d7956ff58be0d85569b2f455b77b58c3758026ffb5bbe4807000b96d1",
    12: "ef08eb3fcf62df8f72c515cffa027e681808b530cb016eea104115545ef6d5c8",
    13: "d3324910969c4cc54143b8045b649e5c3a4bd5fb7b8f85fe1b770f640ce1c803",
    14: "fc253016885ec830e97808c9ec920bb5cab5c21af590380a6cb5eb0538e2b244",
    15: "724c7c3d779148bb113c7ee9c034b2f27db16e6bdf315fde90105a9bad00b1de",
    16: "09c877216d6589b370263e18af40a030a901b41a7a7c37ef58c9901db41f05c6",
}
LIMIT = 1 << 30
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


def parameter(k: int, fetch: bool) -> Path:
    expected = SRS[k]
    target = PARAMS / f"bls_midnight_2p{k}"
    if target.is_file():
        return checked(target, expected)
    candidates = [
        CACHE / "build/experiments/mint-whole/funded/params" / target.name,
        CACHE / "build/toolchains/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/midnight-transient-crypto-3.0.0/static" / target.name,
    ]
    for candidate in candidates:
        if candidate.is_file() and sha(candidate) == expected:
            PARAMS.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(candidate, target)
            return checked(target, expected)
    if not fetch:
        raise RuntimeError(f"official K{k} SRS missing; rerun with --fetch-official-srs")
    PARAMS.mkdir(parents=True, exist_ok=True)
    temporary = target.with_name(target.name + ".part")
    try:
        with urllib.request.urlopen(f"https://srs.midnight.network/midnight-srs-2p{k}", timeout=60) as response:
            with temporary.open("wb") as output:
                shutil.copyfileobj(response, output)
        checked(temporary, expected)
        temporary.replace(target)
    finally:
        temporary.unlink(missing_ok=True)
    return target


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


def keygen(ir: Path, keys: Path, env: dict[str, str], log: Path) -> int:
    """Run the pinned CLI's sequential compile-many loop and bound peak RSS."""
    prior = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    with log.open("w") as output:
        result = subprocess.run([str(ZKIR), "compile-many", str(ir), str(keys)], cwd=ROOT, env=env,
                                stdout=output, stderr=subprocess.STDOUT, timeout=7200)
        if result.returncode:
            raise RuntimeError("pinned key generation failed:\n" + log.read_text()[-3000:])
    observed = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    if observed <= 0:
        raise RuntimeError("key generation peak RSS was not recorded")
    # RUSAGE_CHILDREN is an upper bound when an earlier child used more memory.
    assert observed >= prior
    return observed // 1024 if sys.platform == "darwin" else observed


def alternate_source_bundle(original: Path, scratch: Path, revision: str, tool: Path) -> tuple[Path, str]:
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
             for entry in manifest["entries"]]
    recipe = scratch / "changed-source.recipe.json"
    recipe.write_text(json.dumps({"schemaVersion": 1, "compilerRevision": revision,
                                  "files": files}, sort_keys=True) + "\n")
    alternate = scratch / "changed-source-bundle"
    pin = json.loads(run(str(tool), "assemble", str(recipe), str(alternate)).stdout)["manifestSha256"]
    run(str(tool), "verify", str(alternate), pin)
    return alternate, pin


def exact_test(env: dict[str, str], target: list[str], name: str) -> None:
    result = run("cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
                 "runtime/Cargo.toml", "--no-default-features", "--features", "zkir-321",
                 *target, name, "--", "--ignored", "--exact", env=env, timeout=1800)
    lines = [line for line in result.stdout.splitlines() if line.startswith("test ")]
    if (len(lines) != 2 or lines[0] != f"test {name} ... ok"
            or not lines[1].startswith("test result: ok. 1 passed; 0 failed; 0 ignored;")):
        raise RuntimeError(f"expected one successful test: {name}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    destinations = parser.add_mutually_exclusive_group()
    destinations.add_argument("--output", type=Path)
    destinations.add_argument("--check-mint-failure", action="store_true",
                              help="run the offline host-state replay and discard all generated bundles")
    parser.add_argument("--fetch-official-srs", action="store_true")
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
    checked(LEDGER, LEDGER_SHA)
    checked(TOOL_MANIFEST, TOOL_MANIFEST_SHA)
    manifest = json.loads(TOOL_MANIFEST.read_text())
    if manifest["revision"] != ZKIR_REVISION or manifest["binarySha256"] != ZKIR_SHA:
        raise RuntimeError("wrong pinned ZKIR toolchain")
    checked(ZKIR, ZKIR_SHA)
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
        mock = run(str(ZKIR), "mock-compile-many", str(ir), timeout=1800)
        circuit_degrees = [int(k) for k in re.findall(r"\bk=(\d+)\b", mock.stderr)]
        degrees = sorted(set(circuit_degrees))
        if len(circuit_degrees) != 16 or any(k not in SRS for k in degrees):
            raise RuntimeError(f"unsupported or missing circuit degrees: {degrees}")
        print("required SRS degrees:", degrees, flush=True)
        for k in degrees:
            parameter(k, args.fetch_official_srs)
        if args.preflight_only:
            print(json.dumps({"status": "preflight-passed", "operations": len(names),
                              "witnessPlans": len(witness_plans), "degrees": degrees}, sort_keys=True))
            return
        env = DEFAULT_ENV.copy()
        env["MIDNIGHT_PP"] = str(PARAMS)
        keys = scratch / "keys"
        peak_kib = keygen(ir, keys, env, scratch / "keygen.log")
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
            prover = keys / (name + ".prover")
            verifier = keys / (name + ".verifier")
            files = [
                selection("source", "examples/openzeppelin/ConfidentialToken.lean", SOURCE),
                selection("circuit", circuit.name, circuit),
                selection("plan", plan.name, plan),
                selection("metadata", "noctium.json", emitted / "noctium.json"),
                selection("abi", "noctium_runtime.h", ROOT / "runtime/include/noctium_runtime.h"),
                selection("profile", "target.json", PROFILE),
                selection("ledgerParameters", "ledger.params", LEDGER),
                selection("proverKey", "entrypoint.prover", prover),
                selection("verifierKey", "entrypoint.verifier", verifier),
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
            recipe.write_text(json.dumps({"schemaVersion": 1, "compilerRevision": revision,
                                          "files": files}, sort_keys=True) + "\n")
            assembled = json.loads(run(str(tool), "assemble", str(recipe), str(bundles / name)).stdout)
            pin = assembled["manifestSha256"]
            run(str(tool), "verify", str(bundles / name), pin)
            manifest_bytes = json.loads((bundles / name / "manifest.json").read_text())
            bundle_bytes = sum(item["size"] for item in manifest_bytes["entries"])
            retained += bundle_bytes
            if retained > LIMIT:
                raise RuntimeError(f"verified bundle set exceeds 1 GiB at {name}")
            pins[name] = {"manifestSha256": pin, "circuitSha256": sha(circuit),
                          "planSha256": sha(plan), "proverKeySha256": sha(prover),
                          "verifierKeySha256": sha(verifier), "retainedBytes": bundle_bytes}
        authority = {"schemaVersion": 1, "compilerRevision": revision,
                     "sourceSha256": source_sha, "metadataSha256": sha(emitted / "noctium.json"),
                     "profileSha256": sha(PROFILE), "zkirBinarySha256": sha(ZKIR),
                     "bundleToolSha256": sha(tool), "ledgerParametersSha256": sha(LEDGER),
                     "srsSha256": {str(k): sha(PARAMS / f"bls_midnight_2p{k}") for k in degrees},
                     "retainedBytes": retained, "keygenPeakRssKiBUpperBound": peak_kib,
                     "operations": pins}
        authority_path = output / "manifest-pins.json"
        authority_path.write_text(json.dumps(authority, sort_keys=True, indent=2) + "\n")
        first = sorted(pins)[0]
        alternate, alternate_pin = alternate_source_bundle(bundles / first, scratch, revision, tool)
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
            test_env.update(NOCTIUM_MINT_FAILURE_BUNDLES=str(bundles),
                            NOCTIUM_MINT_FAILURE_PINS=str(authority_path),
                            NOCTIUM_MINT_FAILURE_SRS=str(PARAMS))
            exact_test(test_env, ["--lib"],
                       "witness_execution::tests::mint_failure_release_keeps_the_admitted_host_state")
        if run("git", "rev-parse", "HEAD").stdout.strip() != revision or sha(SOURCE) != source_sha:
            raise RuntimeError("source revision changed during qualification")
        success = True
        evidence = ({"mintFailure": "passed", "bundleBytes": retained} if args.check_mint_failure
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
