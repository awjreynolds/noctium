#!/usr/bin/env python3
"""Record inspectPayment and byte packing sizes and verifier identities.

inspectPayment is emitted with and without comparison reuse. Byte packing has no
switch in the lowerer, so only its current relation can be emitted. Each relation
is checked with one accepted call and one rejection of the rewritten constraint.
Row counts and K do not measure proving time. Run after sourcing noctium-dev-env.sh.
"""

from __future__ import annotations

import argparse
import json
import os
import runpy
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
TOKEN = runpy.run_path(str(ROOT / "scripts/proofs/replay-token-rewrite-cost.py"))
COST, run, measure = TOKEN["COST"], TOKEN["run"], TOKEN["measure"]
require, sha256, instructions = TOKEN["require"], TOKEN["sha256"], TOKEN["instructions"]
PAYMENT = ("examples/AggregateSerialization.lean", "AggregateSerialization.Codec.inspectPayment")
PACKING = ("tests/NativeBytePacking.lean", "HashVectorFold.measureHashVector")
LITERAL = "0x" + b"noctium:packing-test".hex()
SRS = {
    9: "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    10: "46b2290933cbed4c378889e4ba971f1a92888331ffb09466acd4ff61a1e2cb42",
    13: "d3324910969c4cc54143b8045b649e5c3a4bd5fb7b8f85fe1b770f640ce1c803",
}


def emit(source: str, output: Path, *flags: str) -> None:
    env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}
    run(
        *("lake", "env", "lean", "--run", "NoctiumMain.lean", "compile", source),
        *("--target", COST["PROFILE"], "--emit", "ledger", "--emit", "witness"),
        *flags,
        "--output",
        output,
        env=env,
    )


def changed_copy(source: Path, target: Path, operation: str, change) -> None:
    """Write a control relation whose instructions differ only where change edits them."""
    relation = json.loads((source / f"{operation}.zkir").read_bytes())
    rows = [change(dict(row)) for row in relation["instructions"]]
    require(rows != relation["instructions"], f"the {target.name} control changed nothing")
    target.mkdir()
    (target / f"{operation}.zkir").write_text(json.dumps({**relation, "instructions": rows}))


def without_comparison(row: dict) -> dict:
    if row["op"] != "less_than":
        return row
    return {"op": "copy", "val": "0x01", "output": row["output"]}


def with_changed_literal(row: dict) -> dict:
    if row["op"] == "persistent_hash":
        changed = f"0x{int(LITERAL[2:4], 16) ^ 1:02x}{LITERAL[4:]}"
        row["inputs"] = [changed if value == LITERAL else value for value in row["inputs"]]
    return row


def check_pairs(root: Path) -> None:
    """Comparison reuse may only turn a repeated less_than into a copy of the first result."""
    name = PAYMENT[1]
    impacts = {(root / mode / f"{name}.impact.json").read_bytes() for mode in ("default", "reuse")}
    require(len(impacts) == 1, "comparison reuse changed the inspectPayment Impact plan")
    before, after = (
        instructions((root / mode / f"{name}.zkir").read_bytes()) for mode in ("default", "reuse")
    )
    require(len(before) == len(after), "comparison reuse changed the instruction count")
    first: dict[tuple, str] = {}
    for old, new in zip(before, after, strict=True):
        if old["op"] != "less_than":
            require(old == new, f"comparison reuse changed another instruction: {new}")
            continue
        key = (old["a"], old["b"], old["bits"])
        expected = old
        if key in first:
            expected = {"op": "copy", "val": first[key], "output": old["output"]}
        require(new == expected, f"unexpected comparison rewrite: {new}")
        first.setdefault(key, old["output"])
    require(before != after, "comparison reuse did not change inspectPayment")


CASES = (
    "inspect_payment_modes_reject_at_the_kept_comparison",
    "folded_literal_packing_binds_the_literal",
)


def native_checks(
    root: Path, drivers: tuple = ("rewrite_identities",), cases: tuple = CASES
) -> list[str]:
    runtime = root / "runtime"
    (runtime / "tests").mkdir(parents=True)
    for name in ("Cargo.toml", "Cargo.lock"):
        (runtime / name).write_bytes((ROOT / "runtime" / name).read_bytes())
    for name in ("src", "web", "examples", "tests/common"):
        (runtime / name).symlink_to(ROOT / "runtime" / name)
    parts = (
        ROOT / "runtime/tests/aggregate_serialization.rs",
        *(ROOT / f"scripts/proofs/native/{name}.rs" for name in drivers),
    )
    (runtime / "tests/rewrite_current.rs").write_text("".join(part.read_text() for part in parts))
    log = []
    for case in cases:
        output = run(
            *("cargo", "+1.100.0", "test", "--manifest-path", runtime / "Cargo.toml"),
            *("--locked", "--offline"),
            *("--test", "rewrite_current", case, "--", "--exact", "--ignored", "--nocapture"),
            env={**os.environ, "NOCTIUM_REWRITE_DIR": str(root)},
        ).stdout
        require("test result: ok. 1 passed; 0 failed" in output
                and output.splitlines().count(f"test {case} ... ok") == 1, f"{case} did not run")
        log.append(f"{case} passed")
        log += [line for line in output.splitlines() if " rejected: " in line]
    return log


def identities(root: Path, binary: Path, params: Path) -> dict:
    report = {}
    for label, mode, name in (
        ("inspectPayment default", "default", PAYMENT[1]),
        ("inspectPayment comparison reuse", "reuse", PAYMENT[1]),
        ("byte packing current", "packing", PACKING[1]),
    ):
        relation = (root / mode / f"{name}.zkir").read_bytes()
        size = measure(binary, relation, root)
        require(size["k"] in SRS, f"no pinned parameters for K{size['k']}")
        report[label] = {
            **size,
            "operation": name,
            "impactSha256": sha256((root / mode / f"{name}.impact.json").read_bytes()),
            "verifierKeySha256": TOKEN["verifier_digest"](binary, relation, params, root),
        }
    require(
        len({row["verifierKeySha256"] for row in report.values()}) == 3, "verifier keys are shared"
    )
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path, help="the published zkir-v4 program")
    parser.add_argument("parameters", type=Path, help="directory with K9, K10 and K13 parameters")
    args = parser.parse_args()
    binary, tool = COST["published_program"](args.program)
    params = args.parameters.resolve(strict=True)
    for k, pin in SRS.items():
        require(
            sha256((params / f"bls_midnight_2p{k}").read_bytes()) == pin, f"wrong K{k} parameters"
        )
    run("lake", "build", "Noctium.Cli", "Noctium.Compiler", "Noctium.Frontend")
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=scratch, prefix="rewrite-identities.") as directory:
        root = Path(directory)
        emit(PAYMENT[0], root / "default")
        emit(PAYMENT[0], root / "reuse", "--dedup-range-checks")
        emit(PACKING[0], root / "packing")
        check_pairs(root)
        changed_copy(root / "default", root / "unchecked", PAYMENT[1], without_comparison)
        changed_copy(root / "packing", root / "packing-changed", PACKING[1], with_changed_literal)
        report = {
            "sourceSha256": {
                source: sha256((ROOT / source).read_bytes()) for source, _ in (PAYMENT, PACKING)
            },
            "profileSha256": COST["PROFILE_PIN"],
            "tool": tool,
            "relations": identities(root, binary, params),
            "nativeChecks": native_checks(root),
        }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
