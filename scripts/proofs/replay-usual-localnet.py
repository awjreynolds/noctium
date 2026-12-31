#!/usr/bin/env python3
"""Build the six usual contracts, then check their calls or run them on a fresh development node."""
import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TRACE = runpy.run_path(str(HERE / "usual-trace.py"))
BOUNDED = runpy.run_path(str(HERE / "replay-bounded-scalars-finality.py"))
WORK = ROOT / "build/experiments"
CARGO = ["cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
         "runtime/Cargo.toml", "--features", "localnet", "--lib"]


def run_test(full, env):
    result = subprocess.run([*CARGO, full, "--", "--ignored", "--exact", "--nocapture"],
                            cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE)
    print(result.stdout, end="", flush=True)
    if result.returncode or result.stdout.count("test result: ok. 1 passed;") != 1:
        sys.exit(f"usual contracts: {full} did not pass")


def prepare_clients(work, env):
    sdk = ROOT / "sdk/typescript"
    modules = work / "node_modules"
    (modules / "@noctium").mkdir(parents=True)
    (modules / "@noctium/sdk").symlink_to(sdk)
    (modules / "@midnightntwrk").symlink_to(ROOT / "scripts/compact-reference/node_modules/@midnightntwrk")
    (work / "package.json").write_text('{"type":"module"}')
    (work / "usual-client.mjs").write_bytes((HERE / "usual-client.mjs").read_bytes())
    files = list(work.glob("*/bindings/typescript/*.ts"))
    TRACE["require"]({f.stem: TRACE["sha"](f.read_bytes()) for f in files} == TRACE["CLIENTS"],
                     "unexpected compiler output for generated clients")
    example = work / "Mine/bindings/typescript/owner.mts"
    example.write_bytes((sdk / "examples/owner.mts").read_bytes())
    tsc = sdk / "node_modules/.bin/tsc"
    subprocess.run([tsc, "-p", sdk], check=True)
    subprocess.run([tsc, "--module", "NodeNext", "--target", "ES2022", "--noEmit",
                    "--strict", "--skipLibCheck", "--allowImportingTsExtensions",
                    "--typeRoots", sdk / "node_modules/@types", example, *files], cwd=work, check=True)
    env["NOCTIUM_USUAL_CLIENT"] = "1"


def reports(rows):
    return {row["id"]: row.pop("client") for row in rows if "client" in row}


def prepare(work, client):
    parameters = Path(os.environ.get("NOCTIUM_CHECKOUT", ROOT)) / "build/verified-params"
    wrong = BOUNDED["PARAMETERS"]["wrong_files"](parameters)
    if wrong:
        sys.exit(f"missing or wrong proving parameters: {wrong}")
    env = dict(os.environ, NOCTIUM_USUAL_ROOT=str(work), MIDNIGHT_PP=str(parameters),
               RAYON_NUM_THREADS="4", LEAN_NUM_THREADS="2", CARGO_BUILD_JOBS="4",
               CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0")
    BOUNDED["USE_CHECKOUT_TARGET"](ROOT, env)
    subprocess.run(["lake", "build", "noctium", "Noctium:shared"], cwd=ROOT, env=env, check=True)
    for name, source in TRACE["SOURCES"].items():
        bindings = ["--bindings", "typescript"] if client and name != "Pausable" else []
        subprocess.run([".lake/build/bin/noctium", "compile", source, "--output", work / name, *bindings],
                       cwd=ROOT, env=env, check=True)
    env.pop("NOCTIUM_USUAL_CLIENT", None)
    if client:
        prepare_clients(work, env)
    (work / "plan.json").write_text(json.dumps(TRACE["plan"]("D")))
    subprocess.run([*CARGO, "--no-run"], cwd=ROOT, env=env, check=True)
    return env


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--client", action="store_true", help="drive the five map contracts from Node")
    parser.add_argument("--output", type=Path, help="save the live record before auditing it")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--offline", action="store_true", help="prove the calls without a node")
    mode.add_argument("--check", type=Path, help="rebuild and decode a saved record without a node")
    args = parser.parse_args()
    if sys.flags.optimize:
        sys.exit("Unset PYTHONOPTIMIZE to run the checks")
    output = args.output or WORK / ("client-live.json" if args.client else "usual-live.json")
    if output.exists() and not (args.offline or args.check):
        sys.exit(f"Keep or remove the existing {output.name} before a fresh run")
    WORK.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="usual.", dir=WORK) as name:
        work = Path(name)
        env = prepare(work, args.client)
        if args.offline:
            run_test("localnet::tests::usual::check_calls", env)
            rows = TRACE["read"](work / "calls.json")
            steps = (s for s in TRACE["plan"](1_900_000_000) if s["id"] != "R.replay")
            for step, row in zip(steps, rows, strict=True):
                TRACE["require"](step["id"] == row["id"], "wrong offline step")
                TRACE["check_state"](step, row)
                TRACE["check_host"](step, row["host"])
                TRACE["check_event"](row, row["address"])
            if args.client:
                TRACE["check_clients"]({"rows": rows, "deadline": 1_900_000_000}, reports(rows), offline=True)
                print("PASS offline generated deployments, calls and map reads for five contracts")
            print("PASS offline calls, state encodings, host returns and local logs")
            return
        expected = TRACE["pins"]()
        capture = work / "capture.json"
        if args.check:
            record = TRACE["read"](args.check)
            TRACE["check"](record, expected, client=args.client)
            capture.write_text(json.dumps(record["capture"]))
        else:
            with BOUNDED["disposable_node"]("noctium-usual-") as endpoint:
                run_test("localnet::tests::usual::live::network", dict(env, NOCTIUM_LOCALNET_RPC=endpoint))
        data = TRACE["read"](capture)
        if args.client and not args.check:
            data["clients"] = reports(data["rows"])
        checksum = TRACE["sha"](json.dumps(data, sort_keys=True, separators=(",", ":")).encode())
        record = expected | {"capture": data, "captureSha256": checksum}
        if not args.check:
            with output.open("x") as target:
                json.dump(record, target, separators=(",", ":"))
        run_test("localnet::tests::usual::verify::audit", env)
        TRACE["check"](record, expected, client=args.client)
        print("PASS native usual contract record")


if __name__ == "__main__":
    main()
