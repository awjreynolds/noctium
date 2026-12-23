#!/usr/bin/env bash
# Replace and lock a verifier from Chrome on a new local development ledger.
# Run after sdk/typescript/test/prepare-localnet.sh. The work directory holds the SDK package,
# its served WASM, the built ZKIR tool and the public K13 and dust parameters.
set -euo pipefail
cd "$(dirname "$0")/../../.."
source scripts/noctium-dev-env.sh
work=${1:?Pass the absolute qualification work directory}
: "${CHROME:?Set the absolute Chrome executable}"
package=("$work"/package/*.tgz)
[[ "$work" == /* && ${#package[@]} == 1 && -f "${package[0]}" ]]

# The bundle builder and the replay check every digest before using these files.
toolchain="$NOCTIUM_CHECKOUT/build/experiments/1608-zkir"
params="$NOCTIUM_CHECKOUT/build/verified-params/ledger-9-zkir-321"
mkdir -p "$params/dust" "$NOCTIUM_CHECKOUT/build/experiments" build/experiments
[[ -e "$toolchain" ]] || ln -s "$work/zkir" "$toolchain"
[[ -e "$params/dust/10" ]] || cp -R "$work/public-parameters/dust/10" "$params/dust/10"
[[ -e "$params/bls_midnight_2p13" ]] || cp "$work/public-parameters/bls_midnight_2p13" "$params/"
for k in 6 8 9 10 15; do
  [[ -e "$params/bls_midnight_2p$k" ]] ||
    curl --proto '=https' --proto-redir '=https' --fail --location --retry 3 \
      --max-time 60 --max-filesize 16777216 --silent --show-error \
      "https://srs.midnight.network/midnight-srs-2p$k" --output "$params/bls_midnight_2p$k"
done

cargo +1.100.0 fetch --locked --manifest-path runtime/Cargo.toml
bash scripts/proofs/build-verifier-maintenance-bundles.sh "$work/maintenance-bundles"
node runtime/web/tests/staged-target.mjs "$work/replay/web" "$work/maintenance-bundles"
digest=$(python3 -c 'import hashlib, sys; print(hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest())' \
  "${package[0]}")
python3 -B scripts/proofs/replay-staged-upgrade.py --live-browser-proposal "$work/maintenance-bundles" \
  --sdk-archive "${package[0]}" --sdk-sha256 "$digest" --chrome "$CHROME" >"$work/browser-maintenance.json"
npm ci --prefix scripts/zkir --ignore-scripts --no-audit --no-fund
node scripts/zkir/check-staged-upgrade.mjs "$work/browser-maintenance.json"
cat "$work/browser-maintenance.json"
