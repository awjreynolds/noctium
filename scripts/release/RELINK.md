# Replace GNU MP on Apple silicon

Noctium and Lean use GNU MP 6.3.0 under LGPLv3. See COPYING.LESSERv3 and COPYINGv3.
The source archive here comes from https://ftp.gnu.org/gnu/gmp/gmp-6.3.0.tar.xz.
SHA-256 is a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898.
The release builds this source without patches. You are free to modify GNU MP,
relink the combined programs and reverse engineer them to debug your changes.

Work on a writable copy of the entire installation. Use macOS with Xcode command line
tools and make. Start at the copy’s root. Extract a fresh source tree outside the kit.

```sh
tar -xf relink/gmp-6.3.0.tar.xz -C ..
bash relink/relink.sh ../gmp-6.3.0
```

Edit the extracted source before the second command or supply another compatible
source tree. The script builds a static library and links the Lean shared runtime
from toolchain/lib/lean archives and shell.o (Lean 4.35.0 src/util/shell.cpp).
It rebuilds the installed entry point from InstalledMain.lean.in, the bundled Lean
modules and libNoctium.a. The local manifest and front digest change. The original
signed release record and contents list no longer describe your copy. No signing key
or network access is required. Keep the original archive for signature checks.
