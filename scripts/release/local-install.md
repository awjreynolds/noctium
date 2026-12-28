# Local macOS arm64 build

Use a clean worktree with the pinned Lean and Rust toolchains and the locked Cargo dependencies cached. For packaging, use Node 24, jq, Python 3 and a local ZKIR build manifest under `build/zkir`. The builder needs Xcode command line tools, CMake, Perl and make. The builder downloads pinned GNU MP 6.3.0, Lean 4.35.0, libuv 1.53.0 and OpenSSL 3.6.2 sources over HTTPS. For an offline build, set `NOCTIUM_RELEASE_SOURCES` to a directory containing `gmp-6.3.0.tar.xz`, `lean.tar.gz`, `libuv-v1.53.0.tar.gz` and `openssl-3.6.2.tar.gz` from [the pinned sources](gmp.sh). Both paths verify SHA-256. The builder reads the manifest from `NOCTIUM_CHECKOUT` when set. It stops below 60 GiB of free space. Set `NOCTIUM_MIN_FREE_GIB` for another limit. From the checkout root, run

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

Follow [the token guide](../../docs/guide/README.md) for authority, the optional Docker deployment and report comparison. The installation includes Node, the compiler, native tools and a list of six proving files. [Fetch or import the files](../../docs/guide/README.md) before offline proofs. Neither Python nor a checkout is required on the developer machine. The report identifies the installed compiler by the SHA-256 of the checked component manifest and lists the imported module digests. The executable has a separate checksum. The local package assumes a trusted builder and directory.

To exercise the live guide as a builder, start Docker with both pinned images cached and run the following test. The Python driver copies the release and reads the guide. macOS denies the guide commands access to Python and both checkouts. The test creates and removes its own node and relay.

```sh
NOCTIUM_RELEASE="$PWD/build/noctium-macos-arm64" NOCTIUM_TRIAL=1 python3 -B tests/test_guide_examples.py TokenGuide -v
```

Only run trusted Lean projects. The local build uses checksums for consistency and has no signature. Linux x86_64 packaging and the proof scaffolder are outside this build. To turn the folder into an archive with notices and a signature, see [release Noctium](release-guide.md).

## Prepare the Owned sequence

Run `python3 -B tests/owned-candidate.py` after the rehearsal build to install a fresh TEST copy, exercise the [Owned guide](../../docs/guide/owner.md) offline and check the review pack after removing the original. The test uses public example keys and two empty caches. Only the first explicit fetch has network access. The second walk imports the first cache offline. Set `NOCTIUM_SAVE_PARAMETERS` to a new directory to preserve the checked first fetch. For a retry without network, set `NOCTIUM_PARAMETER_SOURCE` to this directory. The first walk restores the saved cache, and the second imports from it. Both walks deny checkout access. It starts no node.

For a separate local run, put the matching installation on PATH. Start in the repository root. Choose a new directory. The first command creates a project, runs seven tests with 16 replay calls and locks circuit replacement. Stop here to prepare without Docker.

```sh
scripts/release/prepare-owned.sh build/experiments/OwnedTrial
```

After the [disposable node prerequisites](../../docs/guide/localnet.md) are ready, run the following from the same repository root.

```sh
cd build/experiments/OwnedTrial/Owned
unset LEDGER_PORT
noctium localnet . --save-evidence
```

Check localnet.txt for one finalized deployment and two distinct finalized calls at increasing heights. Supply starts at zero. The client drops the mint reply, reopens the journal and recovers by observation without resubmission. Alice must hold 40 once. Her transfer leaves 25 for Alice and 15 for Bob, supply 40. Call 3 uses Bob’s secret against Alice’s balance. Expect a local refusal before submission, the same ledger state and no third call receipt. The typed test checks the refusal message. The node never receives the refused transfer. Keep the two verifier files and localnet.txt with the project. The development chain gives no rc.2 network qualification.
