#!/usr/bin/env python3
"""Replace the six current SDK readback records and their digests with those of a complete run.

The argument is the directory that scripts/proofs/replay-sdk-scalar.sh keeps when it stops. This
reads every row again and writes all six records and digests, or none. No other command writes them.
"""
import argparse
import os
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
COVERAGE = runpy.run_path(str(HERE / "sdk-operation-coverage.py"))
ROOT = COVERAGE["SDK"]["ROOT"]
SPECS = COVERAGE["READBACKS"]
NAMED = COVERAGE["CONFORMANCE"]["NAMED"]
CHECKS = {
    "check-sdk-constructor-conformance.py": COVERAGE["CONFORMANCE"],
    "check-sdk-inspect-readback.py": COVERAGE["INSPECT_CONFORMANCE"],
    "check-sdk-scalar-readback.py": COVERAGE["SCALAR_CONFORMANCE"],
    "check-sdk-pair-readback.py": COVERAGE["PAIR_ABI_REPLAY"],
    "check-sdk-caller-readback.py": COVERAGE["CALLER_ABI"],
}


def measured(run):
    """Return the bytes of each new record after its rows gave the same values again."""
    identity = NAMED["committed_identity"](ROOT)
    directory = run / "readbacks"
    NAMED["inventory"](directory, SPECS)
    counts = {Path(spec["RUNTIME"]).name: spec["COUNT"] for spec in SPECS}
    reports, records = [], {}
    for check in CHECKS.values():
        for name, body in check["measure"](run).items():
            path = directory / name
            report = NAMED["parse"](path, counts[name], ROOT)
            NAMED["same_compiler"](path, report, identity["compilerDigest"])
            NAMED["linked"](directory, name, report)
            again = {"schemaVersion": NAMED["SCHEMA"], **identity, **body}
            NAMED["same_values"](path, report, again)
            reports.append(report)
            records[name] = NAMED["render"](report)
    NAMED["check_commits"](reports, ROOT)
    return records


def replacements(records):
    """Return the new content of each record and of each script with its digest, and the changes."""
    contents = {ROOT / spec["RUNTIME"]: records[Path(spec["RUNTIME"]).name] for spec in SPECS}
    scripts = {HERE / name: (HERE / name).read_text() for name in CHECKS}
    lines = []
    for spec in SPECS:
        old = spec["READBACK"]
        new = COVERAGE["SDK"]["digest"](records[Path(spec["RUNTIME"]).name])
        holders = [path for path, text in scripts.items() if text.count(f'"{old}"') == 1]
        if len(holders) != 1:
            raise ValueError(f"expected one script with the digest {old}, found {len(holders)}")
        path, = holders
        scripts[path] = scripts[path].replace(f'"{old}"', f'"{new}"')
        lines.append(f"{spec['RUNTIME']}: {old} -> {new}")
    return contents | {path: text.encode() for path, text in scripts.items()}, lines


def replace_all(contents):
    """Put every new file in place. Restore the old files if one of them fails."""
    before = {path: path.read_bytes() for path in contents}
    waiting = {path: path.with_name(f".{path.name}.new") for path in contents}
    try:
        for path, content in contents.items():
            waiting[path].write_bytes(content)
            waiting[path].chmod(path.stat().st_mode)
        for path in contents:
            os.replace(waiting[path], path)
    except BaseException:
        for path, content in before.items():
            path.write_bytes(content)
        raise
    finally:
        for path in waiting.values():
            path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("run", type=Path, help="the directory that the stopped replay named")
    args = parser.parse_args()
    try:
        contents, lines = replacements(measured(args.run.resolve()))
        replace_all(contents)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{parser.prog}: {error}\nNo record or digest was changed.\n")
    print("\n".join(lines))
    print("Wrote six records and their digests. Commit them, then run the replay again.")


if __name__ == "__main__":
    main()
