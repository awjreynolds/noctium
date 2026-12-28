# Local macOS arm64 build

Use a clean worktree with the pinned Lean and Rust toolchains and the locked Cargo dependencies cached. For packaging, use Node 24, jq, Python 3 and a local ZKIR build manifest under `build/zkir`. Cache the pinned SRS degrees 9 and 12 and DUST spend files in `build/verified-params`. The builder reads both directories from `NOCTIUM_CHECKOUT` when set. It stops below 60 GiB of free space. Set `NOCTIUM_MIN_FREE_GIB` for another limit. From the checkout root, run

```sh
source scripts/noctium-dev-env.sh
scripts/release/build-local.sh
scripts/release/check-local.sh
```

The builder refuses to overwrite build/noctium-macos-arm64. The check copies the directory, clears the environment, blocks network and checkout access with macOS sandbox-exec, then runs a trusted starter project. The check expects three source tests and 21 compiled circuit calls. Replay generates no proof and touches no ledger.

Copy the complete directory to a permanent location. For example, with the copy at $HOME/noctium-macos-arm64, run from an empty directory

```sh
export PATH="$HOME/noctium-macos-arm64/bin:$PATH"
noctium new Price
cd Price
noctium test
noctium compile Contract.lean
noctium cost build/noctium
```

Keep the Lake files and lean-toolchain with your project. Leave .lake untracked. The CLI links the pinned package there on first use. After moving the installation, remove the generated package link before running noctium test again. The starter currently requires the generated Lake configuration unchanged. Use the bundled toolchain/bin/lake for a direct Lake build.

Follow [the token guide](../../docs/guide/README.md) for authority, the optional Docker deployment and report comparison. The installation includes Node, the compiler, native tools and faucet parameters. Neither Python nor a checkout is required on the developer machine. The report identifies the installed compiler by the SHA-256 of the checked component manifest and lists the imported module digests. The executable has a separate checksum. The local package assumes a trusted builder and directory.

To exercise the live guide as a builder, start Docker with both pinned images cached and run the following test. The Python driver copies the release and reads the guide. macOS denies the guide commands access to Python and both checkouts. The test creates and removes its own node and relay.

```sh
NOCTIUM_RELEASE="$PWD/build/noctium-macos-arm64" NOCTIUM_TRIAL=1 python3 -B tests/test_guide_examples.py TokenGuide -v
```

Only run trusted Lean projects. The local build uses checksums for consistency and has no signature. Linux x86_64 packaging and the proof scaffolder are outside this build. To turn the folder into an archive with notices and a signature, see [release Noctium](release-guide.md).
