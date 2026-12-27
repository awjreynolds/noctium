#!/usr/bin/env python3
"""Check the Linux K7 transcript rules without Docker or a compiler."""
from pathlib import Path
import runpy
import subprocess
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[1] / "scripts/proofs/replay-sdk-scalar-linux.py"
REPLAY = runpy.run_path(str(SCRIPT))
CASE = REPLAY["CASE"]


def transcript():
    lines = list(REPLAY["HEADER"])
    for name, error in (("positive", ""), ("circuit", "changed circuit"),
                        ("parameters", "noctium_proof_InvalidParameters")):
        status = "FAILED" if error else "ok"
        lines.extend([f"BEGIN {name}", "running 1 test", f"test {CASE} ... {status}"])
        if error:
            lines.append(f"Error: {error}")
        lines.append(f"test result: {status}. {int(not error)} passed; {int(bool(error))} failed; "
                     "0 ignored; 0 measured; 0 filtered out; finished in 0.17s")
    lines.append("END replay")
    return "\n".join(lines)


def main():
    check = REPLAY["validate"]
    raw = transcript()
    check(raw)
    # Inspect the launch without contacting a Docker daemon.
    with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, raw)) as launch:
        REPLAY["replay"](Path("/isolated-inputs"))
    args = launch.call_args.args[0]
    for argument in ("--pull=never", "--rm", "--network=none", "--read-only", "--memory=2g",
                     "--memory-swap=2g", "--cpus=1", "--volume=/tmp", "CARGO_NET_OFFLINE=true",
                     "RAYON_NUM_THREADS=1",
                     "type=bind,source=/isolated-inputs,target=/inputs,readonly"):
        if args.count(argument) != 1:
            raise ValueError(f"missing isolated build option {argument}")
    if any(arg.startswith("CARGO_PROFILE_") and "_OPT_LEVEL=" in arg for arg in args):
        raise ValueError("Linux replay overrides runtime/Cargo.toml optimization")
    if "--jobs 1" not in REPLAY["RUN"] or args.count("--mount") != 1:
        raise ValueError("expected a single Cargo job and a single mount")
    for guard in ("/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory.swap.max",
                  "/proc/meminfo", "available < 2097152", 'kill -KILL "$owner"'):
        if guard not in REPLAY["RUN"]:
            raise ValueError(f"missing memory guard {guard}")
    # Run only the predicate, using stdin in place of the VM counters.
    predicate = REPLAY["RUN"].split("headroom() {", 1)[1].split("\n}", 1)[0]
    for kib in (None, 2097151, 2097152, 2097153):
        sample = "" if kib is None else f"MemAvailable: {kib} kB\n"
        status = subprocess.run(["sh", "-c", predicate.replace("/proc/meminfo", "-")],
                                text=True, input=sample).returncode
        if status != int(kib is None or kib < 2097152):
            raise ValueError("wrong VM memory headroom threshold")
    changes = [
        ("aarch64-unknown-linux-gnu", "aarch64-apple-darwin"),
        ("cargo 1.100.0", "cargo 1.99.0"),
        ("rustc 1.100.0", "rustc 1.99.0"),
        ("BEGIN positive", "rustc 1.99.0\nBEGIN positive"),
        ("BEGIN positive", "test failed_selector ... FAILED\nBEGIN positive"),
        (f"running 1 test\ntest {CASE} ... ok", f"test {CASE} ... ok\nrunning 1 test"),
        ("running 1 test", "running 0 tests"),
        (CASE, "other_selector"),
        (f"test {CASE} ... ok", f"test {CASE} ... ok\ntest {CASE} ... ok"),
        ("0 filtered out", "1 filtered out"),
        ("Error: changed circuit", "Error: changed manifest"),
        ("Error: noctium_proof_InvalidParameters", "Error: changed circuit"),
        ("BEGIN parameters", "BEGIN circuit"),
        ("END replay", ""),
        ("END replay", "END replay\ntest result: FAILED"),
    ]
    for old, new in changes:
        changed = raw.replace(old, new, 1)
        try:
            check(changed)
        except ValueError:
            continue
        raise ValueError(f"accepted mutated replay for {old}")
    print(f"Linux SDK key transcript checked with {len(changes)} rejected mutations")


if __name__ == "__main__":
    main()
