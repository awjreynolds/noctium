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
    curl -q --location --proto-redir '=https' --fail --silent --show-error --proto '=https' --max-time 300 "$url" -o "$file"
  fi
  printf '%s  %s\n' "$pin" "$file" | /usr/bin/shasum -a 256 -c -
}
source_archive https://ftp.gnu.org/gnu/gmp/gmp-6.3.0.tar.xz \
  a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898 "$kit/gmp-6.3.0.tar.xz"
source_archive "https://codeload.github.com/leanprover/lean4/tar.gz/$revision" \
  a947ac7d535edf26ca5a2542615f8ba4b50756e099cd6c8913f789de96b6b92c "$work/lean.tar.gz"
source_archive https://dist.libuv.org/dist/v1.53.0/libuv-v1.53.0.tar.gz \
  cb0d6dd2128d5a95bd242c6cc982a24fe608fa93da57b6b4ec763b0018c53e64 "$work/libuv-v1.53.0.tar.gz"
source_archive https://github.com/openssl/openssl/releases/download/openssl-3.6.2/openssl-3.6.2.tar.gz \
  aaf51a1fe064384f811daeaeb4ec4dce7340ec8bd893027eee676af31e83a04f "$work/openssl-3.6.2.tar.gz"
tar -xf "$work/libuv-v1.53.0.tar.gz" -C "$work"
tar -xf "$work/openssl-3.6.2.tar.gz" -C "$work"
(
  unset CFLAGS CXXFLAGS LDFLAGS
  cd "$work"
  export CFLAGS="-ffile-prefix-map=$PWD=/noctium"
  cmake -S libuv-v1.53.0 -B uv -DCMAKE_BUILD_TYPE=Release -DLIBUV_BUILD_SHARED=OFF \
    -DCMAKE_OSX_DEPLOYMENT_TARGET="$MACOSX_DEPLOYMENT_TARGET" -DLIBUV_BUILD_TESTS=OFF
  cmake --build uv --target uv_a -j3
  unset CFLAGS
  cd openssl-3.6.2
  ./Configure darwin64-arm64-cc no-shared no-tests no-module no-pinshared
  make -j3 build_libs
) > "$work/support.log" 2>&1 || { tail -50 "$work/support.log" >&2; exit 1; }
cp "$work/uv/libuv.a" "$work/openssl-3.6.2/"lib{ssl,crypto}.a "$stage/toolchain/lib/"
cp "$work/libuv-v1.53.0/LICENSE" "$kit/libuv-LICENSE"
cp "$work/openssl-3.6.2/LICENSE.txt" "$kit/openssl-LICENSE"
tar -xf "$work/lean.tar.gz" -C "$work" "lean4-$revision/src"
tar -xf "$kit/gmp-6.3.0.tar.xz" -C "$work"
cp "$work/gmp-6.3.0"/{COPYINGv3,COPYING.LESSERv3} "$kit/"
cp scripts/release/{relink.sh,RELINK.md,InstalledMain.lean.in,macos-target} "$kit/"
objects=()
while IFS= read -r module; do
  object="$work/${module//\//_}.o"
  "$stage/toolchain/bin/leanc" -c -O3 -DNDEBUG -DLEAN_EXPORTING \
    "-mmacosx-version-min=$MACOSX_DEPLOYMENT_TARGET" "-ffile-prefix-map=$PWD=/noctium" \
    ".lake/build/ir/$module.c" -o "$object"
  objects+=("$object")
done < build/install/front
(( ${#objects[@]} > 0 ))
"$stage/toolchain/bin/llvm-ar" rcs "$kit/libNoctium.a" "${objects[@]}"
rm "$stage/toolchain/bin/"{lean4lean,con-leche}
bash "$kit/relink.sh" "$work/gmp-6.3.0" "$work/lean4-$revision/src"
