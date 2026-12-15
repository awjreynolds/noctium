#!/usr/bin/env python3
"""Shared deterministic proof-role and assumption report contract, version 1."""
from __future__ import annotations

import hashlib
import json
import re
from typing import Any


SCHEMA = "noctium-proof-profile-v1"
_DIGEST = re.compile(r"[0-9a-f]{64}\Z")
_PROFILE_KEYS = {"name", "sha256"}
_ROLE_KEYS = {
    "schemaVersion", "role", "obligationDeclaration", "policyDeclaration",
    "proofDeclaration", "proposition", "policyNormalizedProposition", "axioms",
}
_PROVENANCE_KEYS = {
    "sourceSha256", "modelSha256", "proofExportSha256", "artifactSha256",
    "relatedEvidenceSha256",
}


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(f"{SCHEMA}: {message}")


def _digest(value: Any, label: str) -> str:
    _require(isinstance(value, str) and _DIGEST.fullmatch(value) is not None,
             f"invalid_{label}_sha256")
    return value


def _stable(value: Any) -> str:
    return json.dumps(value, ensure_ascii=True, sort_keys=True, separators=(",", ":"))


def _role_identity(role: dict[str, Any]) -> dict[str, Any]:
    return {key: role[key] for key in (
        "schemaVersion", "role", "obligationDeclaration", "policyDeclaration", "proofDeclaration",
        "proposition", "policyNormalizedProposition", "axioms")
    }


def _checked_provenance(provenance: dict[str, Any]) -> dict[str, Any]:
    _require(isinstance(provenance, dict) and set(provenance) == _PROVENANCE_KEYS,
             "invalid_provenance_fields")
    sources = provenance["sourceSha256"]
    artifacts = provenance["artifactSha256"]
    related = provenance["relatedEvidenceSha256"]
    _require(isinstance(sources, dict) and sources, "missing_source_provenance")
    _require(isinstance(artifacts, dict) and artifacts, "missing_artifact_provenance")
    _require(isinstance(related, dict), "invalid_related_evidence_provenance")
    for label, collection in (("source", sources), ("artifact", artifacts), ("related_evidence", related)):
        for name, digest in collection.items():
            _require(isinstance(name, str) and name, f"invalid_{label}_provenance_name")
            _digest(digest, label)
    return {
        "sourceSha256": dict(sorted(sources.items())),
        "modelSha256": _digest(provenance["modelSha256"], "model"),
        "proofExportSha256": _digest(provenance["proofExportSha256"], "proof_export"),
        "artifactSha256": dict(sorted(artifacts.items())),
        "relatedEvidenceSha256": dict(sorted(related.items())),
    }


def _expected_role_provenance(expected_roles: list[dict[str, Any]],
                              shared: dict[str, Any] | None = None) -> dict[str, dict[str, Any]] | None:
    """Read explicit role pins while retaining the original shared-pin contract."""
    declared = ["provenance" in role for role in expected_roles]
    _require(not any(declared) or all(declared), "partial_role_provenance_expectations")
    if not any(declared):
        return None

    result = {}
    for role in expected_roles:
        name = role["role"]
        result[name] = _checked_provenance(role["provenance"])
    first = next(iter(result.values()))
    _require(all(item["sourceSha256"] == first["sourceSha256"]
                 and item["artifactSha256"] == first["artifactSha256"]
                 for item in result.values()), "inconsistent_role_source_or_artifact_provenance")
    if shared is not None:
        _require(all(item["sourceSha256"] == shared["sourceSha256"]
                     and item["artifactSha256"] == shared["artifactSha256"]
                     for item in result.values()), "role_source_or_artifact_provenance_mismatch")
    return result


def _check_roles(records: Any, expected_roles: list[dict[str, Any]]) -> list[dict[str, Any]]:
    _require(isinstance(records, list), "roles_must_be_array")
    expected_names = [item.get("role") for item in expected_roles]
    _require(bool(expected_names) and all(isinstance(name, str) and name for name in expected_names),
             "invalid_expected_roles")
    _require(len(expected_names) == len(set(expected_names)), "duplicate_expected_role")
    actual_by_name: dict[str, dict[str, Any]] = {}
    for record in records:
        _require(isinstance(record, dict), "invalid_role_record")
        role_name = record.get("role")
        _require(isinstance(role_name, str) and role_name, "invalid_role_name")
        _require(role_name not in actual_by_name, f"duplicate_role:{role_name}")
        actual_by_name[role_name] = record
    _require(set(actual_by_name) == set(expected_names),
             f"role_set_mismatch:missing={sorted(set(expected_names) - set(actual_by_name))},"
             f"extra={sorted(set(actual_by_name) - set(expected_names))}")

    checked = []
    for expected in expected_roles:
        name = expected["role"]
        record = actual_by_name[name]
        _require(set(record) == _ROLE_KEYS, f"invalid_role_fields:{name}")
        _require(type(record["schemaVersion"]) is int and record["schemaVersion"] == 1,
                 f"unsupported_role_schema:{name}")
        for field in ("obligationDeclaration", "policyDeclaration", "proofDeclaration", "proposition"):
            _require(isinstance(record[field], str) and record[field], f"missing_{field}:{name}")
        for field in ("role", "obligationDeclaration", "policyDeclaration", "proofDeclaration", "proposition"):
            if field in expected:
                _require(record[field] == expected[field], f"role_identity_mismatch:{name}:{field}")
        normalized = record["policyNormalizedProposition"]
        _require(isinstance(normalized, str) and normalized.strip(), f"missing_normalized_proposition:{name}")
        if "policyNormalizedProposition" in expected:
            _require(normalized == expected["policyNormalizedProposition"],
                     f"role_identity_mismatch:{name}:policyNormalizedProposition")
        axioms = record["axioms"]
        _require(isinstance(axioms, list) and all(isinstance(item, str) and item for item in axioms),
                 f"invalid_axioms:{name}")
        _require(len(axioms) == len(set(axioms)), f"duplicate_axiom:{name}")
        if "axioms" in expected:
            _require(axioms == expected["axioms"], f"role_identity_mismatch:{name}:axioms")
        checked.append({key: record[key] for key in (
            "schemaVersion", "role", "obligationDeclaration", "policyDeclaration",
            "proofDeclaration", "proposition", "policyNormalizedProposition", "axioms")
        })
    return checked


def _check_assumptions(assumptions: Any, roles: list[dict[str, Any]]) -> list[dict[str, Any]]:
    _require(isinstance(assumptions, list), "assumptions_must_be_array")
    proof_names = {role["proofDeclaration"] for role in roles}
    checked: list[dict[str, Any]] = []
    ids: set[tuple[str, str]] = set()
    for item in assumptions:
        _require(isinstance(item, dict)
                 and set(item) == {"kind", "identity", "status", "description", "usedBy"},
                 "invalid_assumption_fields")
        for field in ("kind", "identity", "status", "description"):
            _require(isinstance(item[field], str) and item[field], f"invalid_assumption_{field}")
        used_by = item["usedBy"]
        _require(isinstance(used_by, list) and used_by, "assumption_missing_role_bindings")
        _require(all(isinstance(proof, str) for proof in used_by), "assumption_unknown_proof_binding")
        _require(all(proof in proof_names for proof in used_by), "assumption_unknown_proof_binding")
        _require(len(used_by) == len(set(used_by)), "duplicate_assumption_role_binding")
        identity = (item["kind"], item["identity"])
        _require(identity not in ids, f"duplicate_assumption:{identity}")
        ids.add(identity)
        checked.append({**item, "usedBy": sorted(used_by)})

    by_axiom = {item["identity"]: set(item["usedBy"])
                for item in checked if item["kind"] == "kernel-axiom"}
    expected_axioms: dict[str, set[str]] = {}
    for role in roles:
        for axiom in role["axioms"]:
            expected_axioms.setdefault(axiom, set()).add(role["proofDeclaration"])
    _require(by_axiom == expected_axioms, "kernel_axiom_assumption_mismatch")
    _require(all(set(item["usedBy"]).issubset(proof_names) for item in checked),
             "assumption_unknown_role")
    return sorted(checked, key=lambda item: (item["kind"], item["identity"]))


def kernel_axiom_assumptions(role_records: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Build assumption rows from the axiom lists in freshly checked role records."""
    used_by: dict[str, set[str]] = {}
    for role in role_records:
        _require(isinstance(role, dict) and isinstance(role.get("role"), str)
                 and isinstance(role.get("proofDeclaration"), str), "invalid_role_record")
        axioms = role.get("axioms")
        _require(isinstance(axioms, list) and all(isinstance(item, str) and item for item in axioms),
                 f"invalid_axioms:{role['role']}")
        _require(len(axioms) == len(set(axioms)), f"invalid_axioms:{role['role']}")
        for axiom in axioms:
            _require(isinstance(axiom, str) and axiom, f"invalid_axiom:{role['role']}")
            used_by.setdefault(axiom, set()).add(role["proofDeclaration"])
    return [
        {"kind": "kernel-axiom", "identity": axiom, "status": "trusted-by-kernel",
         "description": "The fresh Lean axiom report lists this dependency for the bound proof roles.",
         "usedBy": sorted(proofs)}
        for axiom, proofs in sorted(used_by.items())
    ]


def _check_gates(gates: Any) -> list[dict[str, Any]]:
    _require(isinstance(gates, list) and gates, "gates_must_be_nonempty_array")
    checked: list[dict[str, Any]] = []
    names: set[str] = set()
    for gate in gates:
        _require(isinstance(gate, dict)
                 and set(gate) == {"name", "status", "evidence", "repairAction"},
                 "invalid_gate_fields")
        name, status = gate["name"], gate["status"]
        _require(isinstance(name, str) and name, "invalid_gate_name")
        _require(name not in names, f"duplicate_gate:{name}")
        names.add(name)
        _require(status in ("checked", "missing"), f"invalid_gate_status:{name}")
        _require(isinstance(gate["evidence"], str) and gate["evidence"], f"missing_gate_evidence:{name}")
        repair = gate["repairAction"]
        if status == "missing":
            _require(isinstance(repair, str) and repair.strip(), f"missing_gate_repair_action:{name}")
        else:
            _require(repair is None, f"checked_gate_has_repair_action:{name}")
        checked.append(dict(gate))
    return checked


def build(*, operation: str, profile: dict[str, Any], role_records: list[dict[str, Any]],
          expected_roles: list[dict[str, Any]], provenance: dict[str, Any],
          assumptions: list[dict[str, Any]], gates: list[dict[str, Any]]) -> dict[str, Any]:
    """Validate a fresh checker result and produce the shared canonical profile."""
    _require(isinstance(operation, str) and operation, "invalid_operation")
    _require(isinstance(profile, dict) and set(profile) == _PROFILE_KEYS, "invalid_profile_identity")
    _require(isinstance(profile["name"], str) and profile["name"], "invalid_profile_name")
    _digest(profile["sha256"], "profile")
    checked_roles = _check_roles(role_records, expected_roles)
    checked_provenance = _checked_provenance(provenance)
    role_provenance = _expected_role_provenance(expected_roles, checked_provenance)
    checked_assumptions = _check_assumptions(assumptions, checked_roles)
    checked_gates = _check_gates(gates)
    role_entries = []
    for role in checked_roles:
        identity = _role_identity(role)
        selected_provenance = (checked_provenance if role_provenance is None
                               else role_provenance[role["role"]])
        role_entries.append({
            **identity,
            "provenance": {
                "operation": operation,
                "profile": dict(profile),
                "roleIdentitySha256": hashlib.sha256(_stable(identity).encode()).hexdigest(),
                **selected_provenance,
            },
        })
    report = {
        "schema": SCHEMA,
        "schemaVersion": 1,
        "operation": operation,
        "profile": dict(profile),
        "roles": role_entries,
        "assumptions": checked_assumptions,
        "gates": checked_gates,
    }
    validate(report, expected_roles)
    return report


def validate(report: dict[str, Any], expected_roles: list[dict[str, Any]]) -> None:
    """Reject stale, partial, crossed, duplicated, or internally inconsistent profiles."""
    _require(isinstance(report, dict) and set(report) == {
        "schema", "schemaVersion", "operation", "profile", "roles", "assumptions", "gates",
    }, "invalid_report_fields")
    _require(report["schema"] == SCHEMA and type(report["schemaVersion"]) is int
             and report["schemaVersion"] == 1, "unsupported_report_schema")
    operation, profile = report["operation"], report["profile"]
    _require(isinstance(operation, str) and operation, "invalid_operation")
    _require(isinstance(profile, dict) and set(profile) == _PROFILE_KEYS, "invalid_profile_identity")
    _require(isinstance(profile["name"], str) and profile["name"], "invalid_profile_name")
    _digest(profile["sha256"], "profile")
    original_roles = report["roles"]
    _require(isinstance(original_roles, list), "roles_must_be_array")
    for role in original_roles:
        _require(isinstance(role, dict) and set(role) == _ROLE_KEYS | {"provenance"},
                 "invalid_profile_role_fields")
    roles = _check_roles([{key: value for key, value in role.items() if key != "provenance"}
                          for role in original_roles], expected_roles)
    expected_provenance = _expected_role_provenance(expected_roles)
    assumptions = _check_assumptions(report["assumptions"], roles)
    gates = _check_gates(report["gates"])
    _require(assumptions == report["assumptions"], "assumptions_not_canonical")
    _require(gates == report["gates"], "gates_not_canonical")
    shared_provenance: dict[str, Any] | None = None
    for role, checked_role in zip(original_roles, roles, strict=True):
        provenance = role.get("provenance")
        _require(isinstance(provenance, dict)
                 and set(provenance) == {"operation", "profile", "roleIdentitySha256", *_PROVENANCE_KEYS},
                 f"invalid_role_provenance:{role['role']}")
        _require(provenance["operation"] == operation and provenance["profile"] == profile,
                 f"crossed_role_provenance:{role['role']}")
        _require(provenance["roleIdentitySha256"] == hashlib.sha256(
            _stable(_role_identity(checked_role)).encode()).hexdigest(),
            f"role_provenance_identity_mismatch:{role['role']}")
        stripped = {key: provenance[key] for key in _PROVENANCE_KEYS}
        checked_provenance = _checked_provenance(stripped)
        _require(checked_provenance == stripped, f"invalid_role_provenance:{role['role']}")
        if expected_provenance is not None:
            _require(checked_provenance == expected_provenance[role["role"]],
                     f"role_provenance_mismatch:{role['role']}")
            if shared_provenance is None:
                shared_provenance = checked_provenance
            else:
                _require(checked_provenance["sourceSha256"] == shared_provenance["sourceSha256"]
                         and checked_provenance["artifactSha256"] == shared_provenance["artifactSha256"],
                         "inconsistent_role_source_or_artifact_provenance")
        else:
            if shared_provenance is None:
                shared_provenance = checked_provenance
            else:
                _require(checked_provenance == shared_provenance, "inconsistent_role_provenance")


def render_json(report: dict[str, Any]) -> str:
    """Render stable JSON without recalculating or replacing checked evidence."""
    return json.dumps(report, ensure_ascii=True, indent=2, sort_keys=True) + "\n"


def render_markdown(report: dict[str, Any]) -> str:
    """Render the human report from the same canonical profile object as JSON."""
    lines = [f"# {report['operation']}", "", f"Schema `{report['schema']}` version {report['schemaVersion']}",
             f"Profile `{report['profile']['name']}` SHA-256 `{report['profile']['sha256']}`", "",
             "## Proof roles", ""]
    for role in report["roles"]:
        lines.extend([
            f"### {role['role']}", "",
            f"`{role['proofDeclaration']}` proves `{role['proposition']}`.",
            f"Obligation `{role['obligationDeclaration']}`. Policy `{role['policyDeclaration']}`.",
            f"Normalized proposition `{role['policyNormalizedProposition']}`.",
            f"Kernel axioms: {', '.join(f'`{axiom}`' for axiom in role['axioms']) or 'none'}.",
            f"Role identity SHA-256 `{role['provenance']['roleIdentitySha256']}`.", "",
        ])
    lines.extend(["## Assumptions", ""])
    for assumption in report["assumptions"]:
        lines.append(f"- `{assumption['kind']}` `{assumption['identity']}` ({assumption['status']}), "
                     f"used by {', '.join(f'`{proof}`' for proof in assumption['usedBy'])}. "
                     f"{assumption['description']}")
    lines.extend(["", "## Gates", ""])
    for gate in report["gates"]:
        lines.append(f"- `{gate['name']}`: {gate['status']}. {gate['evidence']}")
        if gate["status"] == "missing":
            lines.append(f"  Repair: {gate['repairAction']}")
    lines.extend(["", "## Provenance", ""])
    provenance = report["roles"][0]["provenance"]
    for role in report["roles"]:
        role_provenance = role["provenance"]
        lines.extend([
            f"- Role `{role['role']}` model SHA-256 `{role_provenance['modelSha256']}`",
            f"  Proof export SHA-256 `{role_provenance['proofExportSha256']}`",
        ])
        for name, digest in role_provenance["relatedEvidenceSha256"].items():
            lines.append(f"  Related checked evidence `{name}` SHA-256 `{digest}`")
    for name, digest in provenance["sourceSha256"].items():
        lines.append(f"- Source `{name}` SHA-256 `{digest}`")
    for name, digest in provenance["artifactSha256"].items():
        lines.append(f"- Artifact `{name}` SHA-256 `{digest}`")
    return "\n".join(lines) + "\n"
