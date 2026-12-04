#!/usr/bin/env python3
"""Read one exact capability-register entry without loading related evidence."""

import argparse
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
REGISTERS = {
    "compact": ("docs/compatibility/compact-feature-matrix.json", "features"),
    "zkir": ("docs/compatibility/zkir-feature-matrix.json", "entries"),
}
SAMPLE_LIMIT = 6


def compact_summary(row):
    summary = {
        key: row[key]
        for key in ("id", "surface", "noctiumStatus", "equivalence", "requiredEvidence", "source")
    }
    evidence = row["observedEvidence"]
    cases = row.get("conformanceCases", [])
    summary["observedEvidence"] = evidence[:SAMPLE_LIMIT]
    summary["observedEvidenceCount"] = len(evidence)
    summary["conformanceCaseIds"] = [case["id"] for case in cases[:SAMPLE_LIMIT]]
    summary["conformanceCaseCount"] = len(cases)
    return summary


def zkir_summary(row):
    summary = {key: row[key] for key in ("id", "symbol", "sources", "requirements")}
    summary["backendStatus"] = row["backend"]["status"]
    summary["safeLeanSourceSupport"] = {
        key: row["safeLeanSourceSupport"][key] for key in ("status", "fullyVerified")
    }
    summary["caseIds"] = [case["id"] for case in row["expectedCases"]]
    if "jsonOpcode" in row:
        summary["jsonOpcode"] = row["jsonOpcode"]
        summary["lifecycle"] = {key: row["lifecycle"][key] for key in ("status", "replacement")}
        qualification = "completeOverloadQualification"
    else:
        summary["jsonType"] = row["jsonType"]
        qualification = "completeTypeQualification"
    evidence = row["evidence"]
    summary["evidence"] = {
        "ids": evidence["ids"],
        "workloadsObserved": [
            stage for stage in ("keygen", "checker", "proof", "ledger")
            if evidence[f"{stage}WorkloadObserved"]
        ],
        qualification: evidence[qualification],
    }
    return summary


def zkir_snapshot(row, snapshot):
    result = {key: snapshot[key] for key in ("checkedOn", "sourceCommit")}
    if "jsonOpcode" in row:
        opcode = row["jsonOpcode"]
        result["registeredOpcode"] = opcode in snapshot["registeredOpcodes"]
        result["notExposedOpcode"] = opcode in snapshot["notExposedOpcodes"]
    else:
        symbol = row["symbol"]
        result["explicitNativeValueType"] = symbol in snapshot["explicitNativeValueTypes"]
        # Restricted entries begin with the type name followed by prose or parameters.
        result["restrictedInternalValueType"] = any(
            entry.startswith((f"{symbol} ", f"{symbol}("))
            for entry in snapshot["restrictedInternalValueTypes"]
        )
    return result


def query(register, capability_id, full, case_id=None):
    source_path, row_key = REGISTERS[register]
    matrix = json.loads((ROOT / source_path).read_text(encoding="utf-8"))
    matches = [row for row in matrix[row_key] if row["id"] == capability_id]
    if not matches:
        raise ValueError(f"ID not found in {source_path}: {capability_id}")
    if len(matches) != 1:
        raise ValueError(f"duplicate ID in {source_path}: {capability_id}")

    row = matches[0]
    if register == "compact":
        if case_id is not None:
            cases = [case for case in row.get("conformanceCases", []) if case["id"] == case_id]
            if not cases:
                raise ValueError(f"case ID not found under {capability_id}: {case_id}")
            if len(cases) != 1:
                raise ValueError(f"duplicate case ID under {capability_id}: {case_id}")
            baseline = matrix["baseline"]
            return {
                "sourcePath": source_path,
                "registerPins": {
                    key: baseline[key]
                    for key in ("featureToolchain", "sourceCommit", "compactRuntimeReferenceOnly",
                                "bundledZkir", "bundledZkirCommit")
                },
                "row": row if full else compact_summary(row),
                "case": cases[0],
            }
        return {
            "sourcePath": source_path,
            "compactToolchain": matrix["baseline"]["featureToolchain"],
            "compactSourceCommit": matrix["baseline"]["sourceCommit"],
            "row": row if full else compact_summary(row),
        }
    if case_id is not None:
        raise ValueError("--case is only supported for the compact register")
    return {
        "sourcePath": source_path,
        "zkirRevision": matrix["target"]["zkirRevision"],
        "historicalRowCheckedOn": matrix["checkedOn"],
        "currentSourceSnapshot": zkir_snapshot(row, matrix["currentSourceSnapshot"]),
        "row": row if full else zkir_summary(row),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("register", choices=REGISTERS)
    parser.add_argument("id", help="exact matrix row ID")
    parser.add_argument("--full", action="store_true", help="include the exact stored row")
    parser.add_argument("--case", dest="case_id", help="exact conformance case ID within a Compact row")
    args = parser.parse_args()
    try:
        result = query(args.register, args.id, args.full, args.case_id)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
