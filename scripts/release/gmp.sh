#!/bin/bash
set -euo pipefail
stage=$1
kit=$stage/relink
mkdir "$kit"
work=$(mktemp -d build/install/gmp.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
revision=eb6cafb7290e8bd5f2937522d8d804f58f02bafc
source_archive() {
  local url=$1 pin=$2 file=$3
  if [[ -n ${NOCTIUM_RELEASE_SOURCES:-} ]]; then
    cp "$NOCTIUM_RELEASE_SOURCES/${file##*/}" "$file"
  else
    echo "Downloading $url"
    curl -q --fail --silent --show-error --proto '=https' --max-time 300 "$url" -o "$file"
  fi
  printf '%s  %s\n' "$pin" "$file" | /usr/bin/shasum -a 256 -c -
}
source_archive https://ftp.gnu.org/gnu/gmp/gmp-6.3.0.tar.xz \
  a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898 "$kit/gmp-6.3.0.tar.xz"
source_archive "https://codeload.github.com/leanprover/lean4/tar.gz/$revision" \
  a947ac7d535edf26ca5a2542615f8ba4b50756e099cd6c8913f789de96b6b92c "$work/lean.tar.gz"
tar -xf "$work/lean.tar.gz" -C "$work" "lean4-$revision/src"
tar -xf "$kit/gmp-6.3.0.tar.xz" -C "$work"
cp "$work/gmp-6.3.0"/{COPYINGv3,COPYING.LESSERv3} "$kit/"
cp scripts/release/{relink.sh,RELINK.md,InstalledMain.lean.in} "$kit/"
objects=()
while IFS= read -r path; do
  [[ $path != */NoctiumMain.c.o.export ]] || continue
  objects+=(".lake/build/ir/${path#*/.lake/build/ir/}")
done < <(sed -n 's/^"\(.*\.c\.o\.export\)"$/\1/p' .lake/build/bin/noctium.rsp)
(( ${#objects[@]} > 0 ))
"$stage/toolchain/bin/llvm-ar" rcs "$kit/libNoctium.a" "${objects[@]}"
rm "$stage/toolchain/bin/"{lean4lean,con-leche}
bash "$kit/relink.sh" "$work/gmp-6.3.0" "$work/lean4-$revision/src"
