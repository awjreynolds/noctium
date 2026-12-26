#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
compiler=${1:-compactc}
runtime=${2:?usage: language-version.sh <compactc-0.38.0> <compact-runtime-0.23.0>}
runtime=$(cd "$runtime" && pwd)
case "$("$compiler" --version)" in
  '0.38.0 (d542da7d7 '*) ;;
  *) echo 'expected pinned Compact 0.38.0 (d542da7d7)' >&2; exit 1 ;;
esac
test "$("$compiler" --language-version)" = 0.30.0
test "$("$compiler" --runtime-version)" = 0.23.0
node -e 'const p = require(process.argv[1]); if (p.name !== "@midnightntwrk/compact-runtime-v2" || p.version !== "0.23.0") process.exit(1)' "$runtime/package.json"

mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/compact-language-version.XXXXXX")
trap 'rm -rf "$scratch"' EXIT

write_circuit() {
  printf '%s\n' "$1" 'export circuit value(): Field { return (7 as Field); }' > "$scratch/Main.compact"
}

compile() {
  "$compiler" --feature-ledger-10 --skip-zk "$scratch/Main.compact" "$scratch/$1" > "$scratch/compiler.log" 2>&1
}

reject() {
  if compile "$1"; then
    echo "Compact version case $1 unexpectedly compiled" >&2
    exit 1
  fi
  grep -F "$2" "$scratch/compiler.log" > /dev/null
}

write_circuit 'pragma language_version 0.30;'
compile exact
write_circuit 'pragma language_version >= 0.29 && <= 0.31;'
compile bounded
write_circuit 'pragma language_version >= 0.29 || >= 0.31;'
compile either
write_circuit $'pragma language_version 0.30;\npragma language_version >= 0.31;'
reject conflicting 'language version 0.30.0 mismatch'
write_circuit 'pragma language_version 0.29;'
reject old 'language version 0.30.0 mismatch'

cat > "$scratch/Main.compact" <<'COMPACT'
pragma language_version 0.30;
import Inner;
export { value };
COMPACT
cat > "$scratch/Inner.compact" <<'COMPACT'
pragma language_version >= 0.30;
module Inner {
  export circuit value(): Field { return (7 as Field); }
}
COMPACT
compile matching_import
sed 's/>= 0.30/>= 0.31/' "$scratch/Inner.compact" > "$scratch/updated.compact"
mv "$scratch/updated.compact" "$scratch/Inner.compact"
reject incompatible_import 'language version 0.30.0 mismatch'
grep -F 'Inner.compact' "$scratch/compiler.log" > /dev/null

cat > "$scratch/Main.compact" <<'COMPACT'
pragma language_version 0.30;
import Relay;
export { value };
COMPACT
cat > "$scratch/Relay.compact" <<'COMPACT'
pragma language_version >= 0.30;
module Relay {
  import Inner;
  export { value };
}
COMPACT
cat > "$scratch/Inner.compact" <<'COMPACT'
pragma language_version >= 0.30;
module Inner {
  export circuit value(): Field { return (7 as Field); }
}
COMPACT
compile transitive_import
mkdir -p "$scratch/transitive_import/node_modules/@midnightntwrk"
ln -s "$runtime" "$scratch/transitive_import/node_modules/@midnightntwrk/compact-runtime-v2"
node --input-type=module -e '
  import { pathToFileURL } from "node:url";
  const { pureCircuits } = await import(pathToFileURL(process.argv[1]).href);
  if (pureCircuits.value() !== 7n) throw new Error("transitive import did not return Field 7");
' "$scratch/transitive_import/contract/index.js"

sed 's/>= 0.30/>= 0.31/' "$scratch/Inner.compact" > "$scratch/updated.compact"
mv "$scratch/updated.compact" "$scratch/Inner.compact"
if compile incompatible_transitive_import; then
  echo 'incompatible transitive Compact import unexpectedly compiled' >&2
  exit 1
else
  status=$?
fi
test "$status" -eq 255
expected=$(printf 'Exception: Inner.compact line 1 char 1:\n  language version 0.30.0 mismatch')
test "$(cat "$scratch/compiler.log")" = "$expected"
test ! -e "$scratch/incompatible_transitive_import"
echo "Compact language version checks passed"
