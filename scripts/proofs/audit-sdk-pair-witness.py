#!/usr/bin/env python3
"""Replay PairWitness and independently audit its public deployment and call."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import signal
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPLAY = runpy.run_path(str(HERE / "replay-sdk-pair-witness-call.py"))
ROOT = REPLAY["ROOT"]
AUDIT = REPLAY["AUDIT"]
COUNTER = REPLAY["COUNTER"]
SDK = REPLAY["SDK"]
require = REPLAY["require"]
FIELDS = AUDIT["FIELDS"]
SCOPE = "independentPublicLedgerReceiptAndProof"


def project(report):
    """Keep only the closed public receipt schema accepted by the Rust auditor."""
    return {"deployment": {key: report["deployment"][key] for key in FIELDS},
            "call": {key: report["receipt"][key] for key in FIELDS}}


def retained_report():
    raw = SDK["ART"]["safe_artifact"](ROOT, REPLAY["RETAINED"], "retained PairWitness claim")[1]
    require(REPLAY["digest"](raw) == REPLAY["REPORT_PIN"], "changed retained PairWitness claim")
    return SDK["ART"]["strict_json"](raw, REPLAY["RETAINED"])


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def exact_json(left, right):
    return json.dumps(left, sort_keys=True, separators=(",", ":"), allow_nan=False) == json.dumps(
        right, sort_keys=True, separators=(",", ":"), allow_nan=False)


def validate_audit_report(report, *, retained=None):
    """Validate a saved public audit without access to a node or private inputs."""
    require(type(report) is dict and set(report) ==
            {"schemaVersion", "releaseCredit", "auditScope", "originalReport", "auditedPair"}
            and type(report["schemaVersion"]) is int and report["schemaVersion"] == 1
            and report["releaseCredit"] is False and report["auditScope"] == SCOPE,
            "wrong PairWitness audit scope")
    original = report["originalReport"]
    require(type(original) is dict and original.get("schemaVersion") == 1
            and type(original.get("schemaVersion")) is int and original.get("releaseCredit") is False
            and original.get("registrySha256") == SDK["registry_pin"],
            "wrong PairWitness original scope")
    other = retained_report() if retained is None else retained
    require(type(other) is dict and set(other) == set(original), "wrong retained PairWitness report")
    REPLAY["validate_receipts"](original, original["start"])
    pair = project(original)
    require(type(report["auditedPair"]) is dict and set(report["auditedPair"]) == {"deployment", "call"}
            and all(type(row) is dict and set(row) == FIELDS for row in report["auditedPair"].values())
            and exact_json(report["auditedPair"], pair),
            "independent PairWitness audit differs from SDK receipts")
    volatile = {"deployment", "receipt", "recovery", "exactState", "start"}
    require(all(exact_json(original[key], other[key]) for key in set(original) - volatile)
            and exact_json(original["exactState"]["bytes"], other["exactState"]["bytes"])
            and exact_json(original["deployment"]["contractStateBytes"],
                           other["deployment"]["contractStateBytes"])
            and all(original[key]["contractStateSha256"] == other[key]["contractStateSha256"]
                    for key in ("deployment", "receipt")),
            "changed PairWitness identity or canonical state")

    def identities(data):
        return {data[key][field] for key in ("deployment", "receipt")
                for field in ("transactionId", "intentId", "extrinsicHash", "blockHash", "finalizedHash")}

    require(identities(original).isdisjoint(identities(other)), "reused retained PairWitness receipt")
    require(original["deployment"]["contractAddress"] != other["deployment"]["contractAddress"],
            "reused retained PairWitness contract")
    return pair


def audit_pair(auditor, endpoint, srs, projected):
    negative = json.loads(json.dumps(projected))
    value = negative["call"]["extrinsicHash"]
    negative["call"]["extrinsicHash"] = ("0" if value[0] != "0" else "1") + value[1:]
    rejected = subprocess.run([str(auditor), endpoint, str(srs)],
                              input=json.dumps(negative, separators=(",", ":")).encode(),
                              stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=180, env={})
    require(rejected.returncode == 1 and rejected.stdout == b"",
            "PairWitness public auditor accepted a false extrinsic")
    result = subprocess.run([str(auditor), endpoint, str(srs)],
                            input=json.dumps(projected, separators=(",", ":"), allow_nan=False).encode(),
                            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, check=True, timeout=180, env={})
    require(len(result.stdout) <= 4096, "oversized PairWitness public audit")
    audited = SDK["ART"]["strict_json"](result.stdout, "PairWitness public audit")
    require(exact_json(audited, projected) and type(audited) is dict
            and set(audited) == {"deployment", "call"}, "PairWitness public audit mismatch")
    return audited


def run(work, bundle, registry, auditor, env, *, preflight=False, retained=None):
    bundle = bundle.absolute()
    inputs = REPLAY["bundle_inputs"](bundle, registry)
    REPLAY["prepare"](work, bundle, env)
    REPLAY["run_case"](REPLAY["PREFLIGHT"], env)
    if preflight:
        return None
    auditor = auditor.resolve(strict=True)
    require(auditor.is_file(), "missing PairWitness public auditor")
    auditor_pin = file_digest(auditor)
    srs = work / "params" / "bls_midnight_2p9"
    with COUNTER["CHAIN"]["disposable_node"]("noctium-sdk-pair-audit-", separate_relay_bridge=True) as endpoint:
        require(endpoint == AUDIT["ENDPOINT"], "wrong PairWitness endpoint")
        start = AUDIT["capture_start"](endpoint)
        env["NOCTIUM_TYPED_WITNESS_NODE"] = endpoint
        original = REPLAY["run_case"](REPLAY["CASE"], env)
        REPLAY["validate_report"](original, inputs)
        rows = REPLAY["validate_receipts"](original, start)
        COUNTER["check_chain"](rows, start)
        projected = project(original)
        audited = audit_pair(auditor, endpoint, srs, projected)
        require(file_digest(auditor) == auditor_pin, "changed PairWitness public auditor")
        require(REPLAY["bundle_inputs"](bundle, registry) == inputs, "changed PairWitness inputs")
    original.update(start=start, registrySha256=SDK["registry_pin"], schemaVersion=1, releaseCredit=False)
    output = {"schemaVersion": 1, "releaseCredit": False, "auditScope": SCOPE,
              "originalReport": original, "auditedPair": audited}
    validate_audit_report(output, retained=retained)
    return output


def main():
    signal.signal(signal.SIGTERM, COUNTER["GUARDED"]["terminate"])
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("registry", type=Path)
    parser.add_argument("auditor", type=Path)
    parser.add_argument("--preflight", action="store_true")
    parser.add_argument("--call", type=Path, help="compare with this fresh call record, not with the retained one")
    args = parser.parse_args()
    call = SDK["ART"]["strict_json"](args.call.read_bytes(), args.call.name) if args.call else None
    base = ROOT / "build/experiments"
    base.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=base, prefix="pair-witness-audit.") as temporary:
        result = run(Path(temporary), args.bundle, args.registry, args.auditor,
                     dict(os.environ, CARGO_NET_OFFLINE="true"), preflight=args.preflight, retained=call)
    if result is not None:
        print(json.dumps(result, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, KeyError, TypeError, subprocess.SubprocessError):
        sys.exit("PairWitness replay or public audit failed")
