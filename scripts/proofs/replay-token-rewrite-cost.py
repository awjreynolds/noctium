#!/usr/bin/env python3
"""Compare all ConfidentialToken relations before and after the default rewrites.

Emits three builds from one source: no rewrites, the default, and
--dedup-range-checks. Sizes them with the pinned ZKIR mock compiler, then runs
accepted and rejected burns and transfers through the native checker. --keys also
derives verifier keys for changed relations (several minutes at K16). Row counts
and K do not measure proving time. Run after sourcing noctium-dev-env.sh.

--native-only needs no ZKIR build, so it runs on any host. It makes every check
except the sizes and keys.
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
REJECTIONS = (
    "burn_rewrites_reject_at_the_kept_range_check",
    "transfer_rewrites_reject_at_the_kept_checks",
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


def native_checks(root: Path, unoptimized: Path | None = None) -> list[str]:
    """Build the token driver against the fresh default artifacts, then test both relations.

    The unoptimized relations name the values whose 248-bit checks the control removes.
    """
    runtime = root / "runtime"
    fixtures = runtime / "tests/fixtures/confidential-token"
    fixtures.mkdir(parents=True)
    (fixtures / "321").symlink_to(root / "default")
    for name in ("Cargo.toml", "Cargo.lock"):
        (runtime / name).write_bytes((ROOT / "runtime" / name).read_bytes())
    for name in ("src", "web", "examples", "tests/common"):
        (runtime / name).symlink_to(ROOT / "runtime" / name)
    native = ROOT / "scripts/proofs/native"
    parts = [
        ROOT / "runtime/tests/confidential_token.rs",
        *(
            native / f"{name}.rs"
            for name in (
                "approve",
                "burn",
                "burn_from",
                "burn_from_proof",
                "burn_rewrite",
                "transfer_rewrite",
            )
        ),
    ]
    (runtime / "tests/token_current.rs").write_text("".join(part.read_text() for part in parts))
    (root / "unchecked").mkdir()
    for operation in ("burn", "transfer"):
        relation = f"{PREFIX}{operation}.zkir"
        unchecked = json.loads((root / "default" / relation).read_bytes())
        plain = instructions(((unoptimized or root / "before") / relation).read_bytes())
        dropped = {
            row["val"] for row in plain if row["op"] == "constrain_bits" and row["bits"] == 248
        }
        unchecked["instructions"] = [
            row
            for row in unchecked["instructions"]
            if not (row["op"] == "constrain_bits" and row["val"] in dropped)
        ]
        (root / "unchecked" / relation).write_text(json.dumps(unchecked))
    # Impact plans and witness controls do not depend on the rewrite mode.
    for path in (root / "default").glob("*.json"):
        (root / "before" / path.name).write_bytes(path.read_bytes())
    log = []
    runs = [("before", case) for case in CASES] + [("default", case) for case in CASES]
    for mode, case in [*runs, *(("default", case) for case in REJECTIONS)]:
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
            "--test",
            "token_current",
            case,
            "--",
            "--exact",
            "--include-ignored",
            "--nocapture",
            env=env,
        ).stdout
        require("test result: ok. 1 passed; 0 failed" in output
                and output.splitlines().count(f"test {case} ... ok") == 1, f"{case} did not run on {mode}")
        log.append(f"{mode}: {case} passed")
        log += [line for line in output.splitlines() if " rejected: " in line]
    return log


def paired(root: Path) -> tuple[dict[str, bytes], dict[str, bytes]]:
    """Return the relations before the rewrites and the default files, after comparing them."""
    default = files(root / "default")
    require(default == files(root / "reuse"), "comparison reuse changed the token build")
    before = files(root / "before")
    require(
        set(before) == {name for name in default if name.endswith(".zkir")} and len(before) == 16,
        "expected sixteen paired relations",
    )
    for name in sorted(before):
        check_only_covered_ranges_removed(
            name, instructions(before[name]), instructions(default[name])
        )
    for operation in ("burn", "transfer"):
        relation = f"{PREFIX}{operation}.zkir"
        require(
            before[relation] != default[relation],
            f"the native rejection case needs a changed {operation} relation",
        )
    burn = f"{PREFIX}burn.zkir"
    check_controls(instructions(before[burn]), instructions(default[burn]))
    return before, default


def compare(
    before: dict[str, bytes], default: dict[str, bytes], binary: Path, scratch: Path
) -> dict:
    operations = {}
    for name in sorted(before):
        old, new = before[name], default[name]
        pair = {"before": measure(binary, old, scratch), "default": measure(binary, new, scratch)}
        require(
            (old == new) == (pair["before"]["rows"] == pair["default"]["rows"])
            and pair["default"]["rows"] <= pair["before"]["rows"],
            f"unexpected size for {name}",
        )
        operations[name.removeprefix(PREFIX).removesuffix(".zkir")] = {
            **pair,
            "impactSha256": sha256(default[name.removesuffix(".zkir") + ".impact.json"]),
        }
    return {
        "reuseMatchesDefault": True,
        "files": len(default),
        "changed": [name for name, pair in operations.items() if pair["before"] != pair["default"]],
        "operations": operations,
    }


def native_only(scratch: Path) -> None:
    with TemporaryDirectory(dir=scratch, prefix="token-rewrite-native.") as directory:
        root = Path(directory)
        emit(root)
        paired(root)
        print("\n".join(native_checks(root)))
    print("Token rewrites: native checks passed. No sizes or keys were checked.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path, nargs="?", help="the published zkir-v4 program")
    parser.add_argument("--native-only", action="store_true", help="check no sizes or keys")
    parser.add_argument("--keys", type=Path, metavar="SRS_DIR", help="also derive verifier keys")
    args = parser.parse_args()
    runpy.run_path(str(ROOT / "scripts/cargo_target.py"))["check_runtime_profile"]()
    if args.native_only == bool(args.program or args.keys) or (args.keys and not args.program):
        parser.error("give the published zkir-v4 program, or --native-only alone")
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    if args.native_only:
        native_only(scratch)
        return
    binary, tool = COST["published_program"](args.program)
    if args.keys:
        for k, pin in SRS.items():
            require(
                sha256((args.keys / f"bls_midnight_2p{k}").read_bytes()) == pin,
                f"wrong K{k} parameters",
            )
    with TemporaryDirectory(dir=scratch, prefix="token-rewrite-cost.") as directory:
        root = Path(directory)
        emit(root)
        before, default = paired(root)
        relations = {"before": before, "default": default}
        report = compare(before, default, binary, root)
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
