#!/usr/bin/env python3
"""Read one exact capability-register entry without loading related evidence."""

import argparse
from collections import Counter
from fnmatch import fnmatchcase
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
REGISTERS = {
    "compact": ("docs/compatibility/compact-feature-matrix.json", "features"),
    "zkir": ("docs/compatibility/zkir-feature-matrix.json", "entries"),
    "composition": ("docs/compatibility/zkir-compositions.json", "rows"),
}
SAMPLE_LIMIT = 6


def compact_summary(row):
    summary = {
        key: row[key]
        for key in ("id", "surface", "noctiumStatus", "equivalence", "compared", "requiredEvidence",
                    "source")
    }
    if "pausedHosts" in row:
        summary["pausedHosts"] = row["pausedHosts"]["status"]
    summary["compactRun"] = row["compactRun"]["result"]
    if "LEDGER" in row["requiredEvidence"] and not row["compared"]["ledgerTargets"]:
        summary["ledger"] = "needs evidence"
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
    summary["overloads"] = Counter(overload["status"] for overload in row["overloads"])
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


def composition_summary(row):
    """Count the combinations behind each verdict and list the distinct diagnostics."""
    admitted, refused, diagnostics = {}, 0, []
    for outcome in row["outcomes"]:
        combinations = sum(len(types) or 1 for types in outcome["combinations"].values())
        count = combinations * len(outcome["contexts"])
        if outcome["verdict"] == "refused":
            refused += count
            if outcome["diagnostic"] not in diagnostics:
                diagnostics.append(outcome["diagnostic"])
            continue
        proof = outcome.get("proof")
        label = f"reverse {proof['reverse']}, forward {proof['forward']}" if proof else "declared"
        admitted[label] = admitted.get(label, 0) + count
    return {
        "id": row["id"],
        "admitted": admitted,
        "refused": refused,
        "diagnostics": diagnostics[:SAMPLE_LIMIT],
        "diagnosticCount": len(diagnostics),
    }


def composition_details(matrix, row):
    """Attach the claims and diagnostic owners that a full row refers to."""
    claims = {name for outcome in row["outcomes"] for name in outcome.get("claims", [])}
    messages = {outcome.get("diagnostic") for outcome in row["outcomes"]}
    return {
        "row": row,
        "claims": [claim for claim in matrix["claims"] if claim["id"] in claims],
        "diagnostics": [item for item in matrix["diagnostics"] if item["message"] in messages],
    }


def open_proofs(matrix, row):
    """The reason and owner for each combination without a proof in both directions."""
    statuses = {
        status for outcome in row["outcomes"] for status in outcome.get("proof", {}).values()
    }
    if not statuses - {"proved"}:
        return []
    return [
        {key: family[key] for key in ("reason", "issue")}
        for family in matrix["openProofs"]
        if any(fnmatchcase(row["id"], pattern) for pattern in family["rows"])
    ]


def query(register, capability_id, full):
    source_path, row_key = REGISTERS[register]
    matrix = json.loads((ROOT / source_path).read_text(encoding="utf-8"))
    matches = [row for row in matrix[row_key] if row["id"] == capability_id]
    if not matches:
        raise ValueError(f"ID not found in {source_path}: {capability_id}")
    if len(matches) != 1:
        raise ValueError(f"duplicate ID in {source_path}: {capability_id}")

    row = matches[0]
    if register == "compact":
        return {
            "sourcePath": source_path,
            "compactToolchain": matrix["baseline"]["featureToolchain"],
            "compactSourceCommit": matrix["baseline"]["sourceCommit"],
            "row": row if full else compact_summary(row),
        }
    if register == "composition":
        details = composition_details(matrix, row) if full else {"row": composition_summary(row)}
        return {
            "sourcePath": source_path,
            "launchAdmitted": matrix["launchAdmitted"],
            "openProofs": open_proofs(matrix, row),
            **details,
        }
    return {
        "sourcePath": source_path,
        "zkirRevision": matrix["target"]["zkirRevision"],
        "rowCheckedOn": matrix["checkedOn"],
        "currentSourceSnapshot": zkir_snapshot(row, matrix["currentSourceSnapshot"]),
        "row": row if full else zkir_summary(row),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("register", choices=REGISTERS)
    parser.add_argument("id", help="exact matrix row ID")
    parser.add_argument("--full", action="store_true", help="include the exact stored row")
    args = parser.parse_args()
    try:
        result = query(args.register, args.id, args.full)
        inventory = ROOT / "docs/compatibility/pending-evidence.json"
        if inventory.exists():
            for entry in json.loads(inventory.read_bytes())["pending"]:
                if entry["record"] == result["sourcePath"]:
                    result["pending"] = True
                    if args.full:
                        result["qualification"] = "needs evidence"
                        result["renewal"] = entry["step"]
    except (OSError, ValueError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
