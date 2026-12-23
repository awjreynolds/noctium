#!/usr/bin/env python3
"""Compare all ConfidentialToken relations before and after the default rewrites.

Emits three builds from one source: no rewrites, the 3.2.1 default, and
--dedup-range-checks. Sizes them with the pinned ZKIR mock compiler, then runs
accepted and rejected burns and transfers through the native checker. --keys also
derives verifier keys for changed relations (several minutes at K16). Row counts
and K do not measure proving time. Run after sourcing noctium-dev-env.sh.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import runpy
import subprocess
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
SOURCE = "examples/openzeppelin/ConfidentialToken.lean"
PREFIX = "OpenZeppelinPort.ConfidentialToken."
COST = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-rewrite-cost.py"))
require, sha256, PROFILE = COST["require"], COST["sha256"], COST["PROFILE"]
SRS = {
    14: "fc253016885ec830e97808c9ec920bb5cab5c21af590380a6cb5eb0538e2b244",
    16: "09c877216d6589b370263e18af40a030a901b41a7a7c37ef58c9901db41f05c6",
}
CASES = (
    "confidential_token_transfer_native_observation",
    "direct_burn_checks_spendable_amount_against_larger_supply",
)


def run(*command: str | Path, **options) -> subprocess.CompletedProcess:
    result = subprocess.run(
        [str(part) for part in command],
        check=False,
        cwd=ROOT,
        text=True,
        capture_output=True,
        **options,
    )
    require(
        result.returncode == 0, f"{command[0]} failed:\n{(result.stdout + result.stderr)[-3000:]}"
    )
    return result


def files(directory: Path) -> dict[str, bytes]:
    return {path.name: path.read_bytes() for path in directory.iterdir()}


def emit(root: Path) -> None:
    env = {
        key: value for key, value in os.environ.items() if key not in ("LEAN_PATH", "LEAN_SRC_PATH")
    }
    run("lake", "build", "Noctium.Cli", "Noctium.Compiler", "Noctium.Frontend", env=env)
    base = run("lake", "env", "printenv", "LEAN_PATH", env=env).stdout.strip()
    env["LEAN_PATH"] = f"{root / 'imports'}:{base}"
    module = root / "imports" / Path(SOURCE).with_suffix(".olean")
    module.parent.mkdir(parents=True)
    run("lean", "-D", "Elab.async=false", "-o", module, SOURCE, env=env)
    for mode, flags in (("default", []), ("reuse", ["--dedup-range-checks"])):
        run(
            "lean",
            "--run",
            "NoctiumMain.lean",
            "compile",
            SOURCE,
            "--target",
            PROFILE,
            "--emit",
            "ledger",
            "--emit",
            "witness",
            *flags,
            "--output",
            root / mode,
            env=env,
        )
    (root / "before").mkdir()
    run("lean", "--run", "scripts/proofs/TokenUnoptimized.lean", root / "before", env=env)


def instructions(relation: bytes) -> list[dict]:
    return json.loads(relation)["instructions"]


def check_only_covered_ranges_removed(name: str, before: list[dict], after: list[dict]) -> None:
    """The kept list is an ordered subset, and every dropped check has an earlier cover."""
    kept: dict[str, int] = {}
    position = 0
    for row in before:
        if position < len(after) and after[position] == row:
            position += 1
            if row["op"] == "constrain_bits":
                kept[row["val"]] = min(row["bits"], kept.get(row["val"], row["bits"]))
        else:
            require(
                row["op"] == "constrain_bits" and kept.get(row["val"], 1 << 30) <= row["bits"],
                f"{name} dropped an uncovered instruction: {row}",
            )
    require(position == len(after), f"{name} added or reordered instructions")


def check_controls(before: list[dict], after: list[dict]) -> None:
    """Refuse the default relation without a kept check or with a changed or added Impact group."""
    cover = next(
        i
        for i, row in enumerate(after)
        if row["op"] == "constrain_bits" and before.count(row) == 1 and row["bits"] == 128
    )
    group = next(i for i, row in enumerate(after) if row["op"] == "impact")
    changed = {**after[group], "inputs": after[group]["inputs"][::-1] + ["0x01"]}
    for control in (
        after[:cover] + after[cover + 1 :],
        after[:group] + [changed] + after[group + 1 :],
        [*after, after[group]],
    ):
        try:
            check_only_covered_ranges_removed("control", before, control)
        except ValueError:
            continue
        raise RuntimeError("accepted a weakened token relation")


def measure(binary: Path, relation: bytes, scratch: Path) -> dict:
    with TemporaryDirectory(dir=scratch) as clean:
        staged = Path(clean) / "relation.zkir"
        staged.write_bytes(relation)
        sizes = re.findall(r"\(k=(\d+), rows=(\d+)\)", run(binary, "mock-compile", staged).stderr)
    require(len(sizes) == 1, "missing or ambiguous native size")
    ops = Counter(row["op"] for row in instructions(relation))
    return {
        "sha256": sha256(relation),
        "bytes": len(relation),
        "k": int(sizes[0][0]),
        "rows": int(sizes[0][1]),
        "instructions": ops.total(),
        "constrainBits": ops["constrain_bits"],
        "lessThan": ops["less_than"],
    }


def verifier_digest(binary: Path, relation: bytes, params: Path, scratch: Path) -> str:
    with TemporaryDirectory(dir=scratch) as clean:
        staged, prover, verifier = (
            Path(clean) / name for name in ("r.zkir", "r.prover", "r.verifier")
        )
        staged.write_bytes(relation)
        run(
            binary,
            "compile",
            staged,
            prover,
            verifier,
            env={**os.environ, "MIDNIGHT_PP": str(params)},
        )
        return sha256(verifier.read_bytes())


def native_checks(root: Path) -> list[str]:
    """Build the token driver against the fresh default artifacts, then test both relations."""
    runtime = root / "runtime"
    fixtures = runtime / "tests/fixtures/confidential-token"
    fixtures.mkdir(parents=True)
    (fixtures / "321").symlink_to(root / "default")
    for name in ("Cargo.toml", "Cargo.lock"):
        (runtime / name).write_bytes((ROOT / "runtime" / name).read_bytes())
    for name in ("src", "web", "examples", "vendor"):
        (runtime / name).symlink_to(ROOT / "runtime" / name)
    native = ROOT / "scripts/proofs/native"
    parts = [
        ROOT / "runtime/tests/confidential_token.rs",
        *(
            native / f"{name}.rs"
            for name in ("approve", "burn", "burn_from", "burn_from_proof", "burn_rewrite")
        ),
    ]
    (runtime / "tests/token_current.rs").write_text("".join(part.read_text() for part in parts))
    unchecked = json.loads((root / "default" / f"{PREFIX}burn.zkir").read_bytes())
    dropped = {
        row["val"]
        for row in instructions((root / "before" / f"{PREFIX}burn.zkir").read_bytes())
        if row["op"] == "constrain_bits" and row["bits"] == 248
    }
    unchecked["instructions"] = [
        row
        for row in unchecked["instructions"]
        if not (row["op"] == "constrain_bits" and row["val"] in dropped)
    ]
    (root / "unchecked").mkdir()
    (root / "unchecked" / f"{PREFIX}burn.zkir").write_text(json.dumps(unchecked))
    # Impact plans and witness controls do not depend on the rewrite mode.
    for path in (root / "default").glob("*.json"):
        (root / "before" / path.name).write_bytes(path.read_bytes())
    log = []
    runs = [("before", case) for case in CASES] + [("default", case) for case in CASES]
    for mode, case in [*runs, ("default", "burn_rewrites_reject_at_the_kept_range_check")]:
        env = {
            **os.environ,
            "NOCTIUM_TRANSFER_ARTIFACTS": str(root / mode),
            "NOCTIUM_TOKEN_REWRITE_DIR": str(root),
        }
        output = run(
            "cargo",
            "+1.100.0",
            "test",
            "--manifest-path",
            runtime / "Cargo.toml",
            "--locked",
            "--offline",
            "--no-default-features",
            "--features",
            "zkir-321",
            "--test",
            "token_current",
            case,
            "--",
            "--exact",
            "--include-ignored",
            "--nocapture",
            env=env,
        ).stdout
        require("test result: ok. 1 passed; 0 failed" in output, f"{case} did not run on {mode}")
        log.append(f"{mode}: {case} passed")
        log += [line for line in output.splitlines() if " rejected: " in line]
    return log


def compare(root: Path, binary: Path) -> dict:
    default, reuse = files(root / "default"), files(root / "reuse")
    require(default == reuse, "comparison reuse changed the token build")
    before = files(root / "before")
    require(
        set(before) == {name for name in default if name.endswith(".zkir")} and len(before) == 16,
        "expected sixteen paired relations",
    )
    operations = {}
    for name in sorted(before):
        old, new = before[name], default[name]
        check_only_covered_ranges_removed(name, instructions(old), instructions(new))
        pair = {"before": measure(binary, old, root), "default": measure(binary, new, root)}
        require(
            (old == new) == (pair["before"]["rows"] == pair["default"]["rows"])
            and pair["default"]["rows"] <= pair["before"]["rows"],
            f"unexpected size for {name}",
        )
        operations[name.removeprefix(PREFIX).removesuffix(".zkir")] = {
            **pair,
            "impactSha256": sha256(default[name.removesuffix(".zkir") + ".impact.json"]),
        }
    changed = [name for name, pair in operations.items() if pair["before"] != pair["default"]]
    require("burn" in changed, "the native rejection case needs a changed burn relation")
    burn = f"{PREFIX}burn.zkir"
    check_controls(instructions(before[burn]), instructions(default[burn]))
    return {
        "reuseMatchesDefault": True,
        "files": len(default),
        "changed": changed,
        "operations": operations,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tool", type=Path, help="pinned ZKIR 3.2.1 build directory")
    parser.add_argument("--keys", type=Path, metavar="SRS_DIR", help="also derive verifier keys")
    args = parser.parse_args()
    binary, tool = COST["checked_sizer"](args.tool.resolve(strict=True), COST["MACOS_ARM64_SIZER"])
    if args.keys:
        for k, pin in SRS.items():
            require(
                sha256((args.keys / f"bls_midnight_2p{k}").read_bytes()) == pin,
                f"wrong K{k} parameters",
            )
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=scratch, prefix="token-rewrite-cost.") as directory:
        root = Path(directory)
        emit(root)
        report = compare(root, binary)
        relations = {mode: files(root / mode) for mode in ("before", "default")}
        report["nativeChecks"] = native_checks(root)
        for name in report["changed"] if args.keys else ():
            for mode in relations:
                pair = report["operations"][name][mode]
                require(pair["k"] in SRS, f"no pinned parameters for K{pair['k']}")
                pair["verifierKeySha256"] = verifier_digest(
                    binary, relations[mode][f"{PREFIX}{name}.zkir"], args.keys.resolve(), root
                )
            keys = {report["operations"][name][mode]["verifierKeySha256"] for mode in relations}
            require(len(keys) == 2, f"{name} changed without a new verifier key")
    print(
        json.dumps(
            {
                "sourceSha256": sha256((ROOT / SOURCE).read_bytes()),
                "profileSha256": COST["PROFILE_PIN"],
                "tool": tool,
                "method": "zkir mock-compile",
                **report,
            },
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
