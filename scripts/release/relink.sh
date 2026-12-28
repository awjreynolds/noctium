#!/bin/bash
set -euo pipefail
[[ ($# == 1 || $# == 2) && -f $1/configure ]] || { echo 'usage: bash relink/relink.sh PATH_TO_GMP_SOURCE' >&2; exit 2; }
source_dir=$(cd "$1" && pwd -P)
if [[ $# == 2 ]]; then src=$(cd "$2" && pwd -P); fi
cd "$(dirname "$0")/.."
root=$(pwd -P)
MACOSX_DEPLOYMENT_TARGET=$(< relink/macos-target)
export MACOSX_DEPLOYMENT_TARGET
work=$(mktemp -d "$root/.relink.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
unset LEAN_PATH LEAN_SYSROOT CFLAGS CXXFLAGS LDFLAGS
(
  cp -R "$source_dir" "$work/source"
  cd "$work/source"
  ./configure --disable-shared --enable-static --disable-assembly --with-pic
  make -j3
) > "$work/build.log" 2>&1 || { tail -50 "$work/build.log" >&2; exit 1; }
if [[ $# == 2 ]]; then
  touch "$work/githash.h"
  /usr/bin/clang++ -std=c++20 -O2 -DNDEBUG -DLEAN_MULTI_THREAD -DLEAN_USE_GMP \
    -I"$work" -I"$work/source" -I"$src" -Itoolchain/include -c "$src/util/shell.cpp" -o relink/shell.o
fi
cp "$work/source/.libs/libgmp.a" toolchain/lib/libgmp.a
(
  cd toolchain/lib/lean
  /usr/bin/clang++ -dynamiclib -Wl,-install_name,@rpath/libleanshared.dylib \
    -o "$work/libleanshared.dylib" "$root/relink/shell.o" \
    -Wl,-force_load,libInit.a -Wl,-force_load,libStd.a -Wl,-force_load,libLean.a \
    -Wl,-force_load,libleancpp.a -Wl,-force_load,libleanrt.a \
    ../lib{gmp,uv,ssl,crypto}.a
)
mv "$work/libleanshared.dylib" toolchain/lib/lean/
toolchain/bin/lean --run scripts/ProjectImports.lean template | grep -F '"Contract"'
find LICENSE libexec template profiles noctium scripts sdk toolchain -type f -print0 |
  LC_ALL=C sort -z | xargs -0 /usr/bin/shasum -a 256 > SHA256SUMS
digest=$(/usr/bin/shasum -a 256 SHA256SUMS | cut -d' ' -f1)
sed "s/@DIGEST@/$digest/" relink/InstalledMain.lean.in > "$work/InstalledMain.lean"
LEAN_PATH="$root/noctium/.lake/build/lib/lean" toolchain/bin/lean --root="$work" -c "$work/main.c" "$work/InstalledMain.lean"
toolchain/bin/leanc -O3 "-mmacosx-version-min=$MACOSX_DEPLOYMENT_TARGET" "-ffile-prefix-map=$root=/noctium" -o "$work/noctium" "$work/main.c" relink/libNoctium.a
mv "$work/noctium" bin/noctium
/usr/bin/shasum -a 256 bin/noctium > FRONT.sha256
bin/noctium --version
