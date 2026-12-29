#!/usr/bin/env bash
set -euo pipefail
if (( $# > 1 )); then
  echo 'usage: pair-private-caller.sh [artifact-directory]' >&2
  exit 2
fi
output=${1:-}
if [[ -n $output && $output != /* ]]; then
  output="$PWD/$output"
fi
cd "$(dirname "$0")/.."
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/pair-private-caller.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
if [[ -z $output ]]; then
  output=$scratch
else
  mkdir -p "$output"
fi
mkdir -p "$scratch/imports/contracts" "$scratch/imports/tests"
export LEAN_PATH="$scratch/imports:$(lake --no-build env printenv LEAN_PATH)"
# The isolated frontend invokes lean directly. Give the Linux loader the
# toolchain libraries normally supplied by lake env without reordering imports.
if [[ $(uname -s) == Linux ]]; then
  lean_lib="$(lean --print-prefix)/lib/lean"
  test -r "$lean_lib/libLake_shared.so"
  export LD_LIBRARY_PATH="$lean_lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
fi
export NOCTIUM_USE_LEAN_PATH=1
lean -D Elab.async=false -D warningAsError=true \
  -o "$scratch/imports/contracts/WitnessSource.olean" contracts/WitnessSource.lean
compiler=.lake/build/bin/noctium
target=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
"$compiler" compile tests/PairPrivateCaller.lean --target "$target" \
  --emit ledger --emit witness --output "$output/caller"
"$compiler" compile contracts/WitnessSource.lean --target "$target" \
  --emit ledger --emit witness --output "$output/callee"

python3 -B - "$output" <<'PY'
import json
from pathlib import Path
import sys

root = Path(sys.argv[1])
caller = root / "caller/TypedWitness.PairPrivateCaller.forward"
original = root / "callee/TypedWitness.PairCaller.forward"
callee = root / "callee/TypedWitness.PairCallArguments.claim"


def load(stem, suffix):
    return json.loads(Path(f"{stem}.{suffix}").read_bytes())


def claim(plan):
    found = [operation for operation in plan["operations"]
             if operation["op"] == "claimcontractcall"]
    assert len(found) == 1, "expected one contract-call claim"
    return found[0]


caller_plan = load(caller, "impact.json")
original_plan = load(original, "impact.json")
callee_plan = load(callee, "impact.json")
caller_claim = claim(caller_plan)
assert caller_claim == claim(original_plan), "claim differs from the typed PairCaller claim"
assert caller_plan["reads"] == original_plan["reads"], "route reads differ from PairCaller"
callee_arguments = ["request.amount", "request.okay"]
callee_returns = callee_plan["returns"]
assert callee_plan["callInputs"] == callee_arguments, "callee argument order changed"
assert [(entry["name"], entry["type"]) for entry in callee_returns] == [
    ("amount", "UIntRange<256>")
], "callee return ABI changed"

binding_bytes = Path(f"{caller}.witness.json").read_bytes()
binding = json.loads(binding_bytes)
control = load(caller, "witness.control.json")
relation = load(caller, "zkir")
assert control["mode"] == "native", "caller witness control is not native"
assert control["binding"].encode() == binding_bytes, "control embeds a different witness binding"
assert binding["nativeRelation"] == relation, "witness binding points to a different native relation"
assert binding["target"] == {
    "kind": "entrypoint",
    "contractName": caller_plan["contractName"],
    "entrypoint": caller_plan["entrypoint"],
    "nativeCircuitFile": caller_plan["nativeCircuitFile"],
    "targetProfile": caller_plan["target"],
}, "witness binding points to a different entrypoint"
assert binding["ledgerInputs"] == [
    {**field, "visibility": "public"} for field in caller_plan["reads"][0]["projections"]
], "witness binding dropped the route projections"
assert binding["circuitOutputs"] == [], "caller exposed a private witness as a circuit output"

body = next(entry["body"] for entry in control["functions"] if entry["id"] == control["entry"])
stages = [statement for statement in body if statement["tag"] == "stage"]
assert len(stages) == 1, "caller must stage one private write"
assert stages[0]["capability"] == "private_state:TypedWitness.CallerWallet"
assert stages[0]["key"] == "noctium/TypedWitness.CallerWallet/lastRequest"
assert stages[0]["type"] == "UIntRange<256>"
assert stages[0]["value"]["name"] == "authenticated", "caller staged a value other than the reply"
callbacks = [statement for statement in body if statement["tag"] == "bind"
             and statement["value"]["tag"] == "witnessCall"]
[callback] = callbacks
[call] = binding["calls"]
assert callback["name"] == "authenticated"
assert callback["value"]["site"] == call["site"]
assert callback["value"]["name"] == call["name"] == "TypedWitness.authenticateRequest"
assert [arg["name"] for arg in callback["value"]["arguments"]] == ["requestAmount"]
[private_slot] = call["inputs"]

callee_relation = load(callee, "zkir")
assert load(callee, "witness.json")["callInputs"] == callee_arguments
assert [field["name"] for field in callee_relation["inputs"]] == [
    f"%input_{name}" for name in callee_arguments
], "native callee header differs from its plan"
assert len(callee_relation["outputs"]) == len(callee_returns)
assert relation["do_communications_commitment"] and callee_relation["do_communications_commitment"]
assert relation["outputs"] == []
instructions = relation["instructions"]
assert {row["output"] for row in instructions if row["op"] == "private_input"} == {
    f"%input_{name}" for name in ("opening", "requestAmount", "requestOkay", "expected", private_slot)
}
asserted = {row["cond"] for row in instructions if row["op"] == "assert"}
assert any(row["op"] == "test_eq" and row["output"] in asserted
           and {row["a"], row["b"]} == {f"%input_{private_slot}", "%input_requestAmount"}
           for row in instructions), "native caller must constrain the reply to the claimed amount"
conditions = [statement["condition"] for statement in body if statement["tag"] == "assert"]
assert any(condition["tag"] == "eq"
           and {condition["left"]["name"], condition["right"]["name"]} == {"authenticated", "requestAmount"}
           for condition in conditions), "host caller must constrain the reply to the claimed amount"
[commitment] = [row for row in instructions if row["op"] == "transient_hash"]
assert commitment["inputs"] == ["%input_opening", "%input_requestAmount", "%input_requestOkay", "%input_expected"], (
    "native caller commitment differs from the ordered callee argument and return fields"
)
assert any(row["op"] == "impact" and commitment["output"] in row["inputs"] for row in instructions), (
    "native caller did not issue the typed commitment in its transcript"
)
print("Checked the staged caller witness, native relation, and ordered callee ABI.")
PY
