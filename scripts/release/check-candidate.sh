#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
clone=$(pwd -P)
common=$(git rev-parse --path-format=absolute --git-common-dir)
tmp=$(mktemp -d /private/tmp/noctium-TEST.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp"/{home,tmp,downloads,work}
cp -c build/release/*-rehearsal-macos-arm64.tar.xz "$tmp/downloads/"
for key in TEST-key TEST-wrong; do
  ssh-keygen -q -t ed25519 -N '' -C "$key" -f "$tmp/$key"
  printf 'noctium-release namespaces="noctium-release" %s\n' "$(cat "$tmp/$key.pub")" >"$tmp/$key.signers"
done
scripts/release/sign.sh --rehearsal "$tmp/downloads" "$tmp/TEST-key"
policy="(version 1)(allow default)(deny network*)(deny file-read* file-write* (subpath \"$clone\") (subpath \"${common%/.git}\"))"
cp -cR "${NOCTIUM_PARAMETER_SOURCE:-${common%/.git}/build/verified-params}" "$tmp/import"
cd "$tmp/downloads"
isolated() {
  /usr/bin/env -i HOME="$tmp/home" TMPDIR="$tmp/tmp/" PATH="$tmp/home/noctium-macos-arm64/bin:/usr/bin:/bin" \
    /usr/bin/sandbox-exec -p "$policy" "$@" 2>&1 | cat
}
reject() {
  local expected=$1 status=0
  shift
  isolated "$@" >"$tmp/rejected" 2>&1 || status=$?
  if ((status == 0 || status > 127)) || ! grep -F "$expected" "$tmp/rejected"; then
    cat "$tmp/rejected" >&2
    exit 1
  fi
  echo "PASS refused $expected"
}
lists=(noctium-*.sha256)
archives=(noctium-*.tar.xz)
[[ ${#lists[@]} == 1 && ${#archives[@]} == 1 ]]
list=${lists[0]}
archive=${archives[0]}
key=$tmp/TEST-key.signers
dest=$tmp/home/noctium-macos-arm64
isolated ssh-keygen -Y verify -f "$key" -I noctium-release -n noctium-release -s "$list.sig" <"$list"
isolated shasum -a 256 -c "$list"
install=(bash install.sh --rehearsal install .)
reject 'REFUSED there is no public key' "${install[@]}" "$tmp/TEST-absent" "$dest"
reject 'REFUSED the signature is not valid' "${install[@]}" "$tmp/TEST-wrong.signers" "$dest"
mv "$archive" "$tmp/original"
reject 'is not in' "${install[@]}" "$key" "$dest"
cp -c "$tmp/original" "$archive"
printf '\000' | dd of="$archive" bs=1 count=1 conv=notrunc 2>/dev/null
reject 'is changed or incomplete' "${install[@]}" "$key" "$dest"
mv "$tmp/original" "$archive"
xattr -w com.apple.quarantine '0081;00000000;TEST;' "$archive"
reject 'REFUSED a browser marked the archive' "${install[@]}" "$key" "$dest"
xattr -d com.apple.quarantine "$archive"
test ! -e "$dest"
isolated "${install[@]}" "$key" "$dest"
cd "$tmp/work"
isolated noctium new Faucet
check_starter() {
  isolated noctium test Faucet | tee "$tmp/result"
  grep -F '3 passed, 0 failed' "$tmp/result"
  grep -F 'PASS compiled circuit replay (21 calls)' "$tmp/result"
}
check_starter
cp Faucet/Contract.lean "$tmp/contract"
sed -i '' '/assert eq(current, seen)/d' Faucet/Contract.lean
reject 'FAIL unit reject stale price: expected refusal: stale price' noctium test Faucet
mv "$tmp/contract" Faucet/Contract.lean
check_starter
cd Faucet
isolated noctium compile Contract.lean
reject 'offline, missing' env NOCTIUM_OFFLINE=1 noctium prove-one build/noctium
isolated noctium parameters import "$tmp/import"
prove=(env NOCTIUM_OFFLINE=1 noctium prove-one build/noctium)
call='{"operation":"reprice","constructor":{},"inputs":{"seen":"5","next":"8"},"before":{"price":"5"},"after":{"price":"8"},"outputs":{},"refused":false}'
reject 'expected one call' "${prove[@]}" <<<"[$call,$call]"
reject 'state after call' "${prove[@]}" <<<"[${call/\"price\":\"8\"/\"price\":\"9\"}]"
isolated "${prove[@]}" <<<"[$call]" | tee "$tmp/proof"
grep -F 'PASS offline proof Faucet.reprice k=9 verified, changed commitment rejected' "$tmp/proof"
