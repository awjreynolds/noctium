import json
import os
from pathlib import Path
import platform
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
TARGET = runpy.run_path(str(ROOT / "scripts/cargo_target.py"))["use_checkout_target"](ROOT, {})
CLI = ROOT / ".lake/build/bin/noctium"
CASES = {
    "Faucet.reprice": "Faucet/Contract.lean",
    "Token.debit": "examples/Token/Contract.lean",
    "PrivateClaim.claim": "examples/PrivateClaim.lean",
    "Mine.mint": "examples/Owned/Contract.lean",
    "EscrowVault.release,EligibilityRegistry.authorize": "examples/EligibilityEscrowComposition.lean",
    "OpenZeppelinPort.ConfidentialToken.transfer": "examples/openzeppelin/ConfidentialToken.lean",
}


def run(*args, cwd=ROOT, **env):
    if shutil.disk_usage(ROOT).free < 80 * 2**30:
        raise SystemExit("Less than 80 GiB free")
    proc = subprocess.run(args, cwd=cwd, env={**os.environ, **env}, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    if proc.returncode:
        raise SystemExit(proc.stdout[-5000:])
    return proc.stdout


def driver(work):
    runtime = work / "runtime"
    tests = runtime / "tests"
    tests.mkdir(parents=True)
    for name in ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml"):
        shutil.copy(ROOT / "runtime" / name, runtime)
    for name in ("src", "web", "examples", "tests/common", "tests/fixtures"):
        (runtime / name).symlink_to(ROOT / "runtime" / name)
    proof = (ROOT / "runtime/src/proof.rs").read_text()
    preview = proof.index("struct CallPreview<")
    end_preview = proof.index("#[derive(serde::Deserialize)]", preview)
    (tests / "preview.rs").write_text(proof[preview:end_preview])
    fixture = (ROOT / "runtime/tests/confidential_token.rs").read_text()
    start = fixture.index("    let alice_account_secret", fixture.index("fn confidential_token_transfer_native_observation()"))
    end = fixture.index("    let output = serde_json::to_string(&result)?;", start)
    module = json.dumps(str(ROOT / "scripts/offline_cost.rs"))
    (tests / "cost.rs").write_text(fixture + f"""
fn observed_transfer(directory: std::path::PathBuf)
    -> anyhow::Result<(Json, ChargedState<Db>, noctium_runtime::Execution)> {{
{fixture[start:end]}
    Ok((result, state, execution))
}}
#[path = {module}]
mod offline_cost;
""")
    log = run("cargo", "test", "--locked", "--offline", "--release", "--test", "cost",
              "--no-run", "--message-format=json-render-diagnostics", cwd=runtime, CARGO_TARGET_DIR=str(TARGET))
    results = [json.loads(line) for line in log.splitlines() if line.startswith("{")]
    binary, = [r["executable"] for r in results if r.get("executable") and r["target"]["name"] == "cost"]
    runner = TARGET / "release/noctium-replay"
    if not any(r.get("executable") == str(runner) for r in results):
        raise ValueError("Cargo did not build the cost runner")
    return binary


def check_cost(directory, entries, probe):
    runner = TARGET / "release/noctium-replay"
    baseline = directory.parent / "baseline.json"
    baseline.unlink(missing_ok=True)
    run(runner, "cost", directory, "--save", baseline)
    sizes = json.loads(baseline.read_text())
    for entry in entries:
        name = entry["name"]
        row, = [item for item in sizes if item["operation"] == name]
        for key in ("rows", "k"):
            if row[key] != entry[key]:
                raise ValueError(f"{name} {key} disagrees with cost")
            if probe:
                limit = row[key] - 1
                baseline.write_text(json.dumps([{**row, key:limit}]))
                result = subprocess.run([runner, "cost", directory, "--baseline", baseline],
                                        text=True, capture_output=True)
                verb = "exceed" if key == "rows" else "exceeds"
                message = f"{name} {key} {verb} baseline {limit}"
                if result.returncode != 1 or message not in result.stdout:
                    raise ValueError(f"expected {message}, got {result.stdout}")
                print("PASS", message, file=sys.stderr)


def measure(binary, directory, names):
    log = run("/usr/bin/time", "-l", binary, "--exact", "offline_cost::measure",
              "--nocapture", NOCTIUM_COST_DIR=str(directory), NOCTIUM_COST_ENTRIES=names)
    line, = [s[5:] for s in log.splitlines() if s.startswith("COST ")]
    data = json.loads(line)
    if [e["name"] for e in data["entries"]] != names.split(",") or "1 passed" not in log:
        raise ValueError(log)
    rss = int(re.search(r"(\d+)\s+maximum resident set size", log)[1])
    return data, rss


def summarize(samples):
    if len(samples) != 5:
        raise ValueError("expected five runs")
    counts, times, peaks, fees = zip(*samples)
    if any(row != counts[0] for row in counts):
        raise ValueError(f"unstable counts {counts}")
    best = [f"{min(col)/1e9:.3f}" for col in zip(*times)]
    fee = str(min(fees)) if min(fees) == max(fees) else f"{min(fees)} to {max(fees)}"
    return [*counts[0], fee, *best, f"{max(peaks)/2**20:.1f}"]


def benchmark(work, binary, names, source):
    samples = []
    for i in range(5):
        directory = work / f"{names}-{i}"
        load = os.getloadavg()
        start = time.perf_counter_ns()
        run(CLI, "compile", source, "--emit", "ledger", "--emit", "witness", "--output", directory)
        compile_ns = time.perf_counter_ns() - start
        data, rss = measure(binary, directory, names)
        entries = data["entries"]
        check_cost(directory, entries, i == 0 and names == "Faucet.reprice")
        for e in entries:
            e["zkir"] = (directory / (e["name"] + ".zkir")).stat().st_size
        counts = [" + ".join(str(e[key]) for e in entries) for key in ("name", "rows", "k", "zkir", "proof", "pk", "vk", "state")]
        times = [compile_ns, *(sum(e[key] for e in entries) for key in ("key_ns", "proof_ns"))]
        print(json.dumps(dict(load=load, compile_ns=compile_ns, rss=rss, **data)), file=sys.stderr, flush=True)
        samples.append((counts, times, rss, data["specks"]))
        shutil.rmtree(directory)
    return summarize(samples)


def main():
    if platform.system() != "Darwin":
        raise SystemExit("Peak RSS measurement requires macOS /usr/bin/time -l")
    parent = ROOT / "build/experiments"
    parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=parent) as tmp:
        work = Path(tmp)
        run("lake", "build", "noctium")
        run(CLI, "new", work / "Faucet")
        binary = driver(work)
        print(run("sysctl", "-n", "machdep.cpu.brand_string").strip(), platform.mac_ver()[0], os.cpu_count(), os.getloadavg())
        print("All times measured on a busy Mac. Best of five per stage. Peak RSS across five runs.")
        print("| Operation | Rows | k | ZKIR B | Proof B | PK B | VK B | State B | Fee specks | Compile s | Keys s | Proof s | RSS MiB |")
        print("|" + "---|" * 13, flush=True)
        for names, path in CASES.items():
            source = work / path if path.startswith("Faucet/") else ROOT / path
            print("| " + " | ".join(benchmark(work, binary, names, source)) + " |", flush=True)


if __name__ == "__main__":
    main()
