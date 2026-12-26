# Independent native ZKIR toolchain

Noctium's key generation uses the `midnightntwrk/midnight-zkir` project. No other
source-language compiler is needed. The `zkir` CLI makes proving and verifying keys
from the relation that Noctium emits. The [release list](../../midnight-releases.json)
holds the version, repository and commit. The current version is 4.0.0-rc.2.

There are two ways to get the CLI. Each script that needs it names the one it accepts.

## Build from source

Install Rust 1.100.0, Git and a native C toolchain. Then run:

```sh
node scripts/zkir/bootstrap-native.mjs OUTPUT_DIRECTORY
```

The script builds the release that the release list names. It clones the upstream source, checks its exact commit and refuses modified
tracked files. It builds with the upstream lockfile and checks the version that the
CLI reports. It writes `bin/zkir` and `build-manifest.json` to the output directory.
The manifest holds the commit, the Rust version, the host and the SHA-256 of the
binary and of `Cargo.lock`. The script also prints the manifest. The binary digest
belongs to that host's build. Another host can give another digest.

The build command is:

```sh
cargo +1.100.0 build --release --locked --package midnight-zkir --features binary
```

Set `NOCTIUM_ZKIR_SOURCE` to reuse a clean checkout at the pinned commit.
`NOCTIUM_CARGO` chooses the Cargo executable.

Repeated installs share `runtime/target/zkir/<revision>` in the primary checkout.
Two revisions can publish the same version and binary name. Separate revision
directories prevent Cargo from reusing an executable from the other source tree.
`NOCTIUM_CHECKOUT` selects the primary checkout. An explicit `CARGO_TARGET_DIR`
sets the cache root instead. A separate `CARGO_BUILD_BUILD_DIR` selects the
intermediate build root. The script adds `zkir/<revision>` to each root.
Relative Cargo paths resolve from the upstream source directory.
Run `python3 -B tests/test_zkir_bootstrap_cache.py` for offline path checks.

## Get the published program

```sh
python3 scripts/zkir/published_tool.py DIRECTORY
```

The script downloads Midnight's release archive for this machine, checks it against
the release list and writes `DIRECTORY/zkir-v4`.

## Generate keys

`MIDNIGHT_PP` names the directory with the official proof parameters.

```sh
MIDNIGHT_PP=PARAMETER_DIRECTORY OUTPUT_DIRECTORY/bin/zkir compile \
  RELATION.zkir RELATION.prover RELATION.verifier
```

Ledger acceptance needs separate evidence.
