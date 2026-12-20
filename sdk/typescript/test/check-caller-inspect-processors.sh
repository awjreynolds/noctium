#!/usr/bin/env bash
# Compare source schedules, native proofs and installed TypeScript ABI fixtures.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../../.."
source scripts/noctium-dev-env.sh
work=$(cd "${1:?pass the prepared SDK directory}" && pwd -P)
export NOCTIUM_PAIR_ARTIFACT_DIR="$work/compiled"
export NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR="$work/ctor"
export NOCTIUM_CONSTRUCTOR_PROOF_SRS="$work/web/srs"
export NOCTIUM_PAIR_CALLER_PROOF_SRS="${NOCTIUM_REPLAY_PARAMETERS:?set the replay parameters directory}/bls_midnight_2p8"
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/caller-inspect.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
export NOCTIUM_CALLER_MATRIX="$scratch/caller.tsv" NOCTIUM_INSPECT_MATRIX="$scratch/inspect.tsv"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
mkdir -p "$scratch/imports/tests" "$scratch/imports/proofs"
for module in tests/WitnessSource tests/ConstructorPreflight \
    proofs/SDKPairWitnessPolicy proofs/SDKPairArgumentsPolicy proofs/SDKPairWitnessRelation \
    proofs/SDKPairArgumentsRelation proofs/SDKPairWitnessImpact proofs/SDKPairArgumentsImpact \
    proofs/SDKPairArgumentsBridge proofs/SDKPairWitnessVerification proofs/SDKPairArgumentsVerification \
    proofs/SDKPairArgumentsOperation proofs/SDKPairComposition proofs/SDKPairCallerPolicy \
    proofs/SDKPairCallerVerification proofs/SDKConstructorInspectPolicy proofs/SDKInitializerPolicy \
    proofs/SDKConstructorInspectVerification proofs/SDKInitializerVerification \
    proofs/SDKInitializerRelation proofs/SDKInitializerElaboration; do
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/$module.olean" "$module.lean"
done
for name in Caller Inspect; do
  lean -DElab.async=false -DwarningAsError=true --run "scripts/proofs/SDK${name}ProcessorMatrix.lean" > "$scratch/$(echo "$name" | tr 'A-Z' 'a-z').tsv"
done
verify_inputs() {
  PYTHONPATH=sdk/typescript/test python3 -B - "$work" "$scratch" <<'PY'
import hashlib
from pathlib import Path
import runpy
import sys
from installed.archive import verify_archive

work, scratch = map(Path, sys.argv[1:])
archive, = work.glob("*.tgz")
verify_archive(work, archive)
registry = runpy.run_path("scripts/proofs/check-sdk-operation-registry.py")
raw = registry["report"](work / "lean-registry.json", work / "compiled", work / "ctor")
if registry["digest"](raw) != registry["registry_pin"] or raw != (work / "sdk-registry.json").read_bytes():
    raise ValueError("changed operation registry")
for name, digest in [
    ("caller", "7b911b639eb8898087a35bebedfac553a21be68ef3ee3be2dcc6bf976ea5c565"),
    ("inspect", "8fbbed00d0fd8d9ba84e15b9275b2a744f90489425e7dc4f01131fbeffcf6b3e"),
]:
    path = scratch / (name + ".tsv")
    if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f"unexpected {name} matrix")
print(hashlib.sha256(archive.read_bytes()).hexdigest())
PY
}
archive=$(verify_inputs)
for name in caller inspect; do
  cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
    --no-default-features --features zkir-321 --test "sdk_${name}_matrix" \
    -- --ignored --exact --test-threads=2 --nocapture --color never --format pretty "${name}_processor_matrix" | tee "$scratch/$name.log"
  grep -Fxq "test ${name}_processor_matrix ... ok" "$scratch/$name.log"
done
grep -Fxq 'PairCaller K8 verified 72' "$scratch/caller.log"
grep -Fxq 'ConstructorPreflight K7 verified 6 rejected 18' "$scratch/inspect.log"
node sdk/typescript/test/caller-inspect-processor.mjs "$work" | tee "$scratch/abi.json"
expected='{"typeScriptAbi":{"PairCaller":{"inputFrames":72},"ConstructorPreflight":{"inputFrames":24,"decodedResultFixtures":6}}}'
[[ $(cat "$scratch/abi.json") == "$expected" ]]
after=$(verify_inputs)
[[ "$after" == "$archive" ]]
printf 'Checked installed SDK %s\n' "$archive"
