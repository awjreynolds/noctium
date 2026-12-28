# What a Linux x86_64 release needs

There is no Linux release and nobody has run the installed product on Linux. This list comes from reading the scripts and from the macOS build.

## In the product

- `Noctium/Installation.lean` starts `/usr/bin/shasum` for every command. Many Linux systems have only `sha256sum`. Choose the program per platform, or hash in the front itself.
- The same file starts `/bin/ln`. That path exists on common distributions, but not on all of them.
- `scripts/project-node.mjs` starts the node in Docker. Check the socket path and file ownership with Docker on Linux.
- Run the front, the three programs in `libexec` and the bundled Lean on the oldest supported distribution. Lean brings its own linker and C library files. The Rust programs take the C library of the build machine.

## In the build

- `build-local.sh` refuses everything except macOS. It uses `cp -c`, `/usr/bin/shasum` and the output folder `noctium-macos-arm64`.
- Build on Linux x86_64 with an old C library, for example in a pinned container. Record the lowest version that the programs ask for with `objdump -T`. A build under emulation on a Mac proves less than a run on real hardware.
- Take Node from the nodejs.org archive for `linux-x64`, with its digest checked. A distribution's Node uses shared libraries of that distribution.
- Take the Lean toolchain for `linux_x86_64`. The compiled `.olean` files need a comparison between both platforms before anyone calls them equal.
- `release.sh` maps the checkout and Cargo paths out of the programs. The same flags work with GCC and Clang.

## In the archive and the installer

- `archive.py` reads Mach-O headers. It needs the ELF counterpart: processor, and the lowest C library in place of the lowest macOS.
- `notices.py` asks Cargo for the crates of `aarch64-apple-darwin`. The Linux list differs, for example in the TLS and system crates. The GNU C library parts in Lean's toolchain are in its own `LICENSES`.
- `install.sh` uses `plutil`, `sw_vers`, `shasum` and macOS `tar`. Linux needs another JSON reader, `ldd --version`, `sha256sum`, and `tar` with `xz`.
- `ssh-keygen -Y verify` needs OpenSSH 8.1 or later, and 8.2 for a token key. Most distributions ship it, but small container images do not.
- The signed list already takes more than one archive. Put both in one folder before `sign.sh`.

## Checks before anyone names Linux as supported

1. `release.sh` in a clean checkout on Linux writes an archive without a problem.
2. A second Linux machine gives the same `CONTENTS.sha256`.
3. `check-local.sh` has a Linux form that blocks the network and the checkout. It uses `sandbox-exec` today, which exists only on macOS.
4. `tests/project-release.py` passes on Linux with an ELF case for each Mach-O case.
5. A person without a checkout installs on two distributions, tests the starter and runs the token guide on a local node.
