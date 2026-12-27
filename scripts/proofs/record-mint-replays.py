#!/usr/bin/env python3
"""Join two fresh mint replays of one revision into the public record that the join check reads."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
JOIN = runpy.run_path(str(HERE / "check-funded-mint-evidence-join.py"))
CHECKER, DUST = JOIN["CHECKER"], JOIN["DUST"]
CASE = runpy.run_path(str(HERE / "replay-confidential-token-mint-case.py"))
MARKERS = ("NOCTIUM_MINT_DUST_PUBLIC=", "NOCTIUM_MINT_FUNDED_PUBLIC=")


def join(case, funded, artifacts, paths):
    """Return the record and the pins of its three parts, or refuse replays that do not belong together."""
    capture = "".join(line + "\n" for line in funded.splitlines() if line.startswith(MARKERS)).encode()
    pins = {"funded": hashlib.sha256(capture).hexdigest()}
    report, dust = DUST["read_capture"](capture, pins["funded"])
    evidence = CHECKER["child_runner_evidence"](case)
    revision = CHECKER["validate_nonfunded_record"](evidence)["revision"]
    CASE["validate_funded_public"](funded, revision, CHECKER["compiler_digest"](ROOT, revision), artifacts,
                                   CHECKER["MINT_CHECKER_PINS"], CHECKER["ARTIFACT_SHA256"], ROOT)
    sources = {path: CHECKER["git_blob_sha"](str(ROOT), revision, path)
               for path in sorted({*paths, *CHECKER["CURRENT_FILE_SHA256"]})}
    encode = DUST["canonical_bytes"]
    pins["nonfunded"] = hashlib.sha256(encode(evidence) + b"\n").hexdigest()
    pins["source"] = hashlib.sha256(encode(sources)).hexdigest()
    record = {"schemaVersion": 1, "nonfunded": evidence, "funded": report, "dust": dust, "sourceSha256": sources}
    JOIN["verify"](record, artifacts, pins=pins)
    return record, pins


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("case", "funded", "artifacts"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    try:
        earlier = CHECKER["load_report"](JOIN["RECORD"])["sourceSha256"]
        record, pins = join(args.case.read_text(), args.funded.read_text(), args.artifacts, earlier)
    except (OSError, ValueError, RuntimeError, TypeError, LookupError) as error:
        sys.exit(f"mint replays not recorded: {error}")
    JOIN["RECORD"].write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    JOIN["RECORD_PINS"]["save"]("mint-replays", pins)
    print(json.dumps({"recorded": JOIN["RECORD"].name, "pins": pins}, sort_keys=True))


if __name__ == "__main__":
    main()
