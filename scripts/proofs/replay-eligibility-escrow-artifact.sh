#!/usr/bin/env bash
# Prerequisites: lake build Noctium.Cli Noctium.Frontend Noctium.Verification \
#   Noctium.Verification.SourceEffects Noctium.Verification.ImpactScheduleComparison \
#   Noctium.Verification.NativeRelationJson
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."

mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/eligibility-escrow-artifact.XXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch"/lean/{examples,proofs} "$scratch"/{artifacts,variants}
unset LEAN_PATH LEAN_SRC_PATH
lean_path="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$scratch/lean:$lean_path"

for module in examples/EligibilityEscrow proofs/EligibilityEscrow \
    proofs/StoredOperands proofs/EligibilityEscrowArtifact proofs/EligibilityEscrowVerification \
    proofs/EligibilityEscrowArtifactProgress proofs/EligibilityEscrowArtifactPrivacy; do
  lean -D warningAsError=true -o "$scratch/lean/$module.olean" "$module.lean"
done

lean --run NoctiumMain.lean compile examples/EligibilityEscrow.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output "$scratch/artifacts"

python3 - "$scratch" <<'PY'
import copy
import json
import pathlib
import subprocess
import sys

root = pathlib.Path(sys.argv[1])
checker = ["lean", "-D", "warningAsError=true", "--run",
           "scripts/proofs/EligibilityEscrowArtifactCheck.lean"]
plan_path = root / "artifacts" / "EligibilityEscrow.release.impact.json"
call_path = root / "artifacts" / "EligibilityEscrow.release.zkir"
plan = json.loads(plan_path.read_text())
call = json.loads(call_path.read_text())
subprocess.run([*checker, plan_path, call_path], check=True)

variants = []

def add_variant(name, original, data):
    path = root / "variants" / f"{name}-{original.name}"
    path.write_bytes(data)
    if original == plan_path:
        variants.append((name, path, call_path, "Impact plan differs"))
    else:
        variants.append((name, plan_path, path, "ZKIR program differs"))

def changed_plan(name, mutate):
    changed = copy.deepcopy(plan)
    mutate(changed)
    add_variant(name, plan_path, json.dumps(changed).encode())

def changed_call_document(name, mutate):
    changed = copy.deepcopy(call)
    mutate(changed)
    add_variant(name, call_path, json.dumps(changed).encode())

def changed_call(name, mutate):
    changed_call_document(name, lambda document: mutate(document["instructions"]))

def change_credit(document):
    row, = (row for row in document["operations"] if row["op"] == "push" and row["storage"]
            and row["expression"]["tag"] == "cast"
            and row["expression"]["value"].get("name") == "funded")
    row["expression"]["value"]["name"] = "previousCredit"

def change_registration_slot(document):
    row, = (row for row in document["operations"] if row["op"] == "index" and row["slot"] == 0)
    assert not row["pushPath"]
    row["slot"] = 1

def change_state_layout(document):
    state = document["state"]
    assert [item["name"] for item in state[1:3]] == ["locked", "credited"]
    state[1], state[2] = state[2], state[1]

def change_plan_visibility(document):
    credential, = (item for item in document["circuit"]["inputs"] if item["name"] == "credential")
    assert credential["visibility"] == "private"
    credential["visibility"] = "public"

def wrap_impact_operation(document):
    first = document["operations"][0]
    assert first["op"] == "push"
    document["operations"][0] = {
        "op": "guarded", "guard": {"tag": "bool", "value": True}, "operation": first,
    }

def equality_output(rows, left, right):
    condition, = (row["output"] for row in rows if row["op"] == "test_eq"
                  and row["a"] == left and row["b"] == right)
    return condition

def remove_assertion(rows, left, right):
    rows.remove({"op": "assert", "cond": equality_output(rows, left, right)})

def remove_nonzero_assertion(rows):
    remove_assertion(rows, equality_output(rows, "%input_funded", "0x00"), "0x00")

def change_range(rows):
    funded, = (row for row in rows if row["op"] == "constrain_bits" and row["val"] == "%input_funded")
    assert funded["bits"] == 64
    funded["bits"] = 65

def change_hash_domain(rows):
    row, = (row for row in rows if row["op"] == "transient_hash")
    assert row["inputs"][0] == "0x11"
    row["inputs"][0] = "0x12"

def change_payee(rows):
    payee, = (row for row in rows if row["op"] == "impact" and
              row["inputs"][0] == "0x11" and row["inputs"][-1] == "%input_beneficiary")
    payee["inputs"][-1] = "%input_tag"

def change_call_visibility(rows):
    credential, = (row for row in rows if row.get("output") == "%input_credential")
    assert credential["op"] == "private_input"
    credential["op"] = "public_input"

changed_plan("wrong-credit-operand", change_credit)
changed_plan("wrong-registration-slot", change_registration_slot)
changed_plan("reordered-balance-cells", change_state_layout)
changed_plan("wrong-target", lambda doc: doc.update(target="another-target"))
changed_plan("changed-target-profile", lambda doc: doc["targetProfile"].update(ledger="9.1.0.2"))
changed_plan("public-credential-in-plan", change_plan_visibility)
changed_plan("missing-plan-guard", lambda doc: doc["guards"].pop(0))
changed_plan("guarded-first-impact-operation", wrap_impact_operation)
changed_plan("missing-state-layout", lambda doc: doc.pop("stateLayout"))
changed_plan("state-layout-version-1", lambda doc: doc["stateLayout"].update(version=1))
changed_plan("extra-plan-field", lambda doc: doc.update(extra=True))
changed_call("missing-registration-assertion", lambda rows: remove_assertion(rows, "%input_registered", "%input_tag"))
changed_call("missing-nonzero-funding-assertion", remove_nonzero_assertion)
changed_call("missing-zero-prior-credit-assertion", lambda rows: remove_assertion(rows, "%input_previousCredit", "0x00"))
changed_call("wrong-funding-width", change_range)
changed_call("wrong-hash-domain", change_hash_domain)
changed_call("wrong-payee", change_payee)
changed_call("public-credential-in-zkir", change_call_visibility)
changed_call_document("wrong-zkir-version", lambda doc: doc["version"].update(minor=3))
changed_call_document("disabled-communications-commitment", lambda doc: doc.update(do_communications_commitment=False))
changed_call_document("extra-zkir-field", lambda doc: doc.update(extra=True))

for artifact, path, duplicate in (
    ("plan", plan_path, b'"schemaVersion":1'),
    ("zkir", call_path, b'"do_communications_commitment":true'),
):
    raw = path.read_bytes()
    assert raw.lstrip().startswith(b"{")
    add_variant(f"duplicate-{artifact}-key", path, raw.replace(b"{", b"{" + duplicate + b",", 1))
    add_variant(f"trailing-{artifact}-object", path, raw + b"\n{}")

for name, plan_file, call_file, expected in variants:
    trial = subprocess.run([*checker, plan_file, call_file], text=True, capture_output=True)
    if trial.returncode == 0 or expected not in trial.stdout + trial.stderr:
        raise SystemExit(f"{name}: expected rejection '{expected}', got {trial}")
    print(f"Rejected {name}")
PY
