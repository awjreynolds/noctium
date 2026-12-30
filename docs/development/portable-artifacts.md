# Public entrypoint bundles

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.
Steps that run a ZKIR 3.2 tool or checker do not accept current output.

The native Rust `noctium-bundle` tool assembles and verifies a versioned public bundle for one contract entrypoint. Lean still implements compilation and primary lowering. Bundling neither invokes Compact nor executes the circuit, generates a proof or submits a transaction.

The target profile is `midnight-ledger-10-zkir-4.0.0-rc.2`: ledger 10.1.0.0-rc.2, native ZKIR 4.0.0-rc.2 at `57039d9cb4648424f563197b07be89dd198df704`, and Lean 4.35.0. A consumer rejects a bundle for any other profile.

## Artifact stages

1. Lean compilation emits the circuit, symbolic Impact plan and `noctium.json` schemas. Compilation does not generate keys.
2. The bundler selects public files and checks their associations. The build manifest of the pinned native ZKIR tool records source, executable and lockfile identities.
3. The bundler makes the prover and verifier keys from the checked circuit and writes canonical manifest bytes. Private execution belongs outside this directory.

Required roles are explicit source files, native contract ZKIR, its `.impact.json` plan, compiler metadata, one ABI header, target profile and native tool provenance. The header must match `runtime/include/noctium_native.h` byte for byte, including the version 1 declaration. The bundler adds the prover and verifier key itself. A recipe that selects a key is refused. Only source selections permit multiple entries. The chain's ledger parameters are not part of a bundle. The host reads them from the chain for each call, because the chain can change them. The recipe stays outside the bundle. File selection never recursively copies an input directory.

| Role | Bundle path |
| --- | --- |
| source | `source/<explicit logical source name>` |
| circuit | `circuit/entrypoint.zkir` |
| plan | `plan/entrypoint.impact.json` |
| metadata | `schema/noctium.json` |
| abi | `schema/noctium_native.h` |
| profile | `profile/target.json` |
| proverKey, verifierKey | `keys/entrypoint.prover`, `keys/entrypoint.verifier` |
| toolchain | `provenance/native-zkir.json` |
| witnessBinding, optional pair | `witness/entrypoint.binding.json` |
| witnessControl, optional pair | `witness/entrypoint.control.json` |
| rustBinding, optional generated module | `bindings/rust/<selected module name>` |

Each manifest entry records its role, logical name, relative path, byte size and lowercase SHA-256. Logical circuit and plan names preserve the compiler's original filenames even though bundle paths are fixed. The selected plan must name the selected native circuit. Compiler metadata must agree on the contract, entrypoint, state schema, plan name and complete circuit schema. Target/component/source identities must match the supported profile. Public JSON artifacts reject unknown top-level fields.

When circuit outputs share an exact leading chain of local bindings, Impact plan schema 2 records it once as `circuit.sharedBindings`. The ordered `[name, value]` pairs run before the remaining output expressions, once per evaluation pass. The bindings stay local to the circuit. A missing private input defers dependent outputs. In constraint metadata, `sharedLets` expands to the same binding chain at its original lexical position. All Impact plans use schema 2. Plans without a shared prefix use an empty `sharedBindings` array. The native ZKIR and witness artifacts stay byte-identical.

A selected typed-witness entrypoint requires both optional witness roles. Their logical names preserve the compiler's `.witness.json` and `.witness.control.json` filenames. Verification checks the exact embedded sidecar bytes, source input and signature schemas, ordered fresh-input bindings, actual CALL relation and selected target identity. Unreferenced, incomplete or mismatched pairs reject. Existing bundles without typed witnesses retain the same canonical bytes. See [typed source witnesses](typed-witnesses.md).

## Select compiler outputs

```sh
lake exe noctium compile examples/PrivateStateCounter.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output build/private-counter
```

Repeat `--emit` to select artifact roles. The target profile still selects the ledger and ZKIR versions. The compiler checks the full source and emits the selected products into a new or empty directory. It removes repeated range checks and assertions by default. Generate fresh keys whenever a circuit changes.

### Pin the target in the source

Noctium has one target. `noctium_require_target "midnight-ledger-10-zkir-4.0.0-rc.2"`, or
`set_option noctium.requiredTarget` with the same name, makes a source file fail to compile
when a later compiler moves to another target. The
[source target test](../../tests/source-target-requirement.sh) covers both forms, imported
requirements and other manifests. For a handoff, record the compiler digest, the profile file
and the SHA-256 of each emitted file alongside `noctium.json`, whose `targetProfile` repeats the
profile.

| Compiler role | Files |
| --- | --- |
| `ledger` | Entrypoint `.zkir` and `.impact.json` |
| `standalone` | Standalone `.zkir` |
| `witness` | `.witness.json` and `.witness.control.json` for selected ledger or standalone relations |
| `control` | Host-only `.control.json` |
| `specialization` | `.specialization.json` |
| `observations` | `.observations.json` |

Ledger entrypoints with host witnesses require `--emit witness`. Without explicit roles the compiler emits all applicable files. `noctium.json` has schema version 4, the only one that the Rust bundler reads. `roles` lists the selected roles, or all of them when none was named, and `artifacts` lists every emitted file with its role. Without `standalone` in `roles`, the `circuits` array is empty, the plan holds the circuit schema and the plan file has the canonical bytes that its digest covers. With `standalone`, exactly one row of `circuits` has the `file` that the plan names. Its `name` is the declaration in that file name. For a contract from a module this is the name with the contract, while the plan keeps the short circuit name. Its `assertionDiagnostics` are the first messages of the entrypoint, at most one for each check of the circuit, and the other messages are at most one for each check of the entrypoint. A check is a constraint, a guard or an assertion inside an expression. Some checks have no message. There the bundler cannot tell which check a message belongs to, so it does not find a message that moved between the circuit and the entrypoint within these limits. Every other field equals the circuit of the plan. Only the plan of a migration names no standalone file, because a migration has no standalone circuit. Such a plan has `priorState`, the entrypoint `migrate` and the circuit `<contract>.migrate`, and no row of `circuits` has that name or file. The Rust bundler checks the inventory alongside the contract and witness associations. The public bundle has its own version 2 manifest.

`stateLayout` names the rule that turns a state declaration into ledger cells, and its version. A host refuses metadata with a layout that it does not read. The version rises whenever the same declaration becomes other cells, keys or nesting. Contract state on the ledger does not carry this version, so a host cannot see from the state alone that an older compiler wrote it.

Every entrypoint in `noctium.json` records `nativePlanSha256` and `nativeCircuitSha256`. Each is the SHA-256 of the exact bytes of the file, so do not reformat it. Bundle assembly, bundle verification, `noctium-assemble` and `noctium-runtime` refuse a plan or circuit with another digest, and metadata without the digests. This stops a mix-up of files from two compiler runs. It does not stop someone who builds a false bundle, because that person can also write the digests. To show that a deployed contract belongs to a source, rebuild the circuit and its keys from that source and compare the verifier key with the deployed one. The digests also say nothing about key files. [Keys come from the circuit](#keys-come-from-the-circuit) covers those.

The witness files provide a language-neutral interface for the Rust runtime and C/C++ ABI. Add `--bindings rust` to generate Rust modules for the selected ledger witness entrypoints. Each module appears under `bindings/rust/` and has a `rustBinding` inventory entry with a SHA-256 of the exact emitted bytes, including the final newline. A bundle recipe may select one module as the `rustBinding` role. The bundler requires its path and basename to match the selected witness control file and checks its bytes against the compiler inventory digest. At a trusted manifest boundary, the manifest pin binds the included Rust source bytes to the compiler inventory. Rust module emission remains opt-in. [Generated Rust witness modules](typed-witnesses.md#generate-a-rust-witness-module)

## Build and use

Build the runtime with its pinned Rust toolchain and lockfile:

```sh
cargo build --manifest-path runtime/Cargo.toml --locked --bin noctium-bundle
cargo test --manifest-path runtime/Cargo.toml --locked --test artifacts
```

The local recipe uses schema version 2, a compiler digest and a file array. This example shows all required selections. Replace each `input` with the corresponding public input file, and take the digest from the checkout whose compiler produced the output:

```sh
lake build noctium
python3 scripts/compiler_identity.py built examples/PrivateClaim.lean
```

The script prints `compilerDigest` for the recipe and `compilerRevision`, the checkout commit, for your own record. It refuses uncommitted changes in the compiler sources, the header or the named files, and a compiler that is older than its sources.

```json
{
  "schemaVersion": 2,
  "compilerDigest": "b0a150c14723dca3a9c319ef6a47b522d1c77df391f9234bddf80d0f0eebec08",
  "files": [
    {"role":"source","name":"examples/PrivateClaim.lean","input":"examples/PrivateClaim.lean"},
    {"role":"circuit","name":"PrivateClaim.claim.zkir","input":"compiled/PrivateClaim.claim.zkir"},
    {"role":"plan","name":"PrivateClaim.claim.impact.json","input":"compiled/PrivateClaim.claim.impact.json"},
    {"role":"metadata","name":"noctium.json","input":"compiled/noctium.json"},
    {"role":"abi","name":"noctium_native.h","input":"runtime/include/noctium_native.h"},
    {"role":"profile","name":"target.json","input":"profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"},
    {"role":"toolchain","name":"native-zkir.json","input":"native-zkir/build-manifest.json"}
  ]
}
```

```sh
export MIDNIGHT_PP=/path/to/public/parameters
noctium-bundle assemble recipe.json new-public-bundle
noctium-bundle verify new-public-bundle TRUSTED_MANIFEST_SHA256
```

`assemble` requires a new output directory and reports `manifestSha256`. Input path strings never enter the manifest. Native provenance is normalized to public source/tool identities, hashes and build command. The local absolute `binary` path is removed. The verifier rejects changed or missing payloads, unsafe relative paths, path conflicts, symlinks and unlisted files/directories. Paths which differ only by case also conflict. Every shared directory prefix must use identical casing, so `Foo/A.lean` and `foo/B.lean` reject before the output directory is created. Exclusive file creation rejects additional aliases normalized by the host filesystem. Existing destinations are never overwritten. A failed write removes only the output directory created by that assembly attempt.

### Where trust in a bundle comes from

Trust comes from the manifest digest that you got through a separate trusted channel, not from the compiler record inside the bundle. The record shows that the plan and the circuit belong together. Anyone can write a matching record, and make matching keys, for a weaker circuit.

The verifier optionally accepts a trusted manifest digest, supplied through a separate trusted channel. Without this digest or another authentication scheme, verification establishes internal consistency only. An attacker who replaces both a payload and its unsigned manifest is not detected. Signing, release trust distribution and deployed-key agreement are separate work.

### Which compiler a bundle names

`compiler.sourceDigest` binds the compiler inputs for the named contracts. Lake supplies the executable and shared library roots and their build flags. Lean reads the import headers of those roots and the contracts, including the extra compiler import from the CLI. The digest covers every reachable project module, the Lake configuration and manifest, the toolchain pin and build settings. Contract source, header and profile bytes also have separate payload digests.

Record the run commit alongside the bundle. From a trusted checkout with the same Lake configuration, toolchain and flags, pass every contract in the run to reproduce the digest. The reader takes module contents from the named commit.

```sh
python3 scripts/compiler_identity.py at COMMIT examples/PrivateClaim.lean
```

The emission digest includes the values of `LEAN_CC`, `LEAN_AR`, `LEAN_OPTS`, `LEANC_OPTS`, `CFLAGS`, `CXXFLAGS` and `LDFLAGS`. A different shell setting changes this digest. Unset `LEAN_PATH`, `LEAN_SYSROOT`, `ELAN_TOOLCHAIN` and `NOCTIUM_USE_LEAN_PATH` before live replay or emission identification.

Proof and mixed audit records ignore shell flags and use the wider digest over all Noctium sources. Omit the contract arguments for those records. Both scopes use one SHA-256 field. The scope participates in the hash, so an emission digest cannot stand in for a proof digest. Neither digest includes the commit hash.

The digest is a statement of whoever assembled the bundle, as every other part of the compiler record. To check it, build the compiler at such a commit, compile the source again and compare the plan and the circuit.

The verifier refuses a version 1 manifest, whose compiler field held a commit.

### Keys come from the circuit

The ledger enforces the verifier key and never sees the circuit. A verifier key made from a weaker circuit would therefore remove checks that the plan and the circuit still show. So `assemble` makes both keys from the circuit that it has checked against `noctium.json`, and takes none from outside. `verify` makes them again and compares both files.

Both commands read the public proof parameters `bls_midnight_2p<k>` from `$MIDNIGHT_PP`, or from the local Midnight cache when that variable is unset. The ledger library compares each file with its own list of digests. Neither command downloads a file.

`artifacts::verify` in the Rust library reads files only and makes no keys. A host that creates a contract or replaces a verifier must run the key check once for each target:

| Host | Call |
| --- | --- |
| Rust | `WitnessContractTarget::check_keys(&parameters)`, or `VerifiedBundle::check_keys` before `PreparedProof::from_config`. The second returns the `CircuitVerifier` whose `operation()` goes into a deployment that you build yourself |
| C and C++ | `noctium_native_contract_target_check_keys` |
| Node | `target.checkKeys(descriptor, parameters)` |
| Browser | `target.checkKeys(parameters, k, sha256)` |

Without it, deployment and verifier replacement stop with an error. A host that only calls an existing contract does not need it, because each call compares the bundle's verifier key with the deployed one.

Ledger 10 checks a proof against the key slot that the proof names. A key in an older slot, such as that of Ledger 9, can therefore accept a false claim beside the right key in the current slot. Every comparison with a deployed operation refuses the operation if another slot holds a key.

### Distribute without the prover key

```sh
noctium-bundle assemble-without-prover-key recipe.json new-public-bundle
```

Use the same recipe during release. This command writes the complete bundle's exact manifest and omits `keys/entrypoint.prover`. The manifest still commits to its size and SHA-256.

Rust clients load this variant with `artifacts::verify_and_regenerate(directory, trusted_manifest_sha256, finalized_state, parameters)`. Supply the finalized contract state for the intended address from your ledger state provider and the trusted proving parameters. The loader verifies all shipped payloads, selects the plan's operation in the supplied state and checks its installed V4 verifier. The pinned native library independently generates the key pair from the retained circuit and supplied parameters. The loader checks the resulting verifier and the exact committed prover-key bytes before returning an ordinary `VerifiedBundle` with the key in memory. Use that bundle through the normal Rust proving and composition APIs.

The normal `verify` command still requires every listed file. Regeneration writes no key to disk and reports a mismatch when the deployed verifier, regenerated verifier or committed prover key differs. Fetching finalized state and retaining the regenerated bundle across calls belong to the host. The browser and mobile loaders still require complete bundles.

A successful `assemble` or `verify` prints the entry, its K and the size of its uncompressed prover key (`entry`, `k` and `proverKeyBytes`). A host needs at least that much memory to load the key. `assemble` also prints the number of rows that the circuit uses (`rows`).

Errors use JSON with stable `error.code` values, including `unsupported_version`, `unsupported_name`, `profile_mismatch`, `plan_mismatch`, `digest_mismatch`, `manifest_digest_mismatch`, `unsafe_path`, `private_artifact`, `missing_role` and `limit_exceeded`. Error messages omit input values and local paths.

## Canonical representation and limits

Manifest schema 2 uses UTF-8 compact JSON, object keys in ascending string order, unsigned decimal sizes, lowercase hexadecimal digests and one trailing LF. Entries follow the declared role order (`source`, `circuit`, `plan`, `metadata`, `abi`, `profile`, `proverKey`, `verifierKey`, `toolchain`, `witnessBinding`, `witnessControl`, `rustBinding`), then ascending logical name within a role. The verifier rejects alternate whitespace, unknown manifest fields and noncanonical entry ordering.

Logical artifact names use ASCII in this schema. Physical input paths and source contents still support UTF-8. This restriction follows a reproduced macOS filesystem mismatch: composed `é/A.lean` and decomposed `e\u0301/B.lean` shared one materialized directory, allowing assembly followed by verification failure. Both forms now reject before output creation. General Unicode logical names need a portable encoding or normalization contract in a later schema. This remains an explicit portability gap within the full feature goal. Circuit and plan logical names must still match compiler metadata, so Unicode-generated artifact names also remain unsupported by this first bundler.

There are no timestamps or absolute build paths in the generated manifest. Identical selected bytes and compiler digest produce identical bundles regardless of recipe selection order. This does not establish determinism for the external compiler or key generator. Proof bytes and runtime values are excluded.

Limits are 64 entries, 256 MiB per payload, 1 GiB total payloads and 2 MiB per JSON artifact. The prover key is outside the two payload limits: its circuit fixes its unpacked size, and Midnight's format stores the packed length in four bytes. The optional witness binding and control roles have smaller read limits of 512 KiB and 1 MiB. The optional Rust module has a 1 MiB read limit. Assembly and verification check these role limits before parsing their payloads. They retain bounded payload bytes in memory. These are interface limits, not a hostile filesystem or compiler sandbox. Filesystem inputs must stay under the caller's control during reading. Arbitrary source code or mislabeled binary data still requires a trusted producer.

Known private filenames, including `runtime-config.json`, witness JSON, preimages and private-state snapshots, reject even when selected under a public logical name. Physical input extensions must also match their selected role, such as `.lean`, `.zkir`, `.rs`, `.params`, `.prover` or `.verifier`. Extra bundle files reject. These checks prevent accidental inclusion of known execution files. They do not detect a secret embedded in a source constant, header, renamed binary or permitted program expression. The producer must select public programs and parameters. The tool does not resolve the Lean import closure or validate a build against its declared compiler digest.

## Circuit size and memory

Each step of K doubles the prover key and about doubles the memory that a host needs.
`noctium-bundle` prints both numbers for an entry when it assembles or verifies a bundle.

| K | Prover key file | Uncompressed key | Loading: time | Loading: peak memory | Proof and verification: time | Whole proof run: peak memory |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 15 | 10.4 MB | 45.1 MB | 0.8 s | 0.44 GB | 2.0 s | 0.60 GB |
| 16 | 20.6 MB | 90.2 MB | 1.9 s | 0.86 GB | 2.7 s | 1.07 GB |
| 17 | 40.6 MB | 180.4 MB | 3.1 s | 1.71 GB | 8.3 s | 2.16 GB |
| 18 | 81.2 MB | 360.7 MB | 7.9 s | 3.40 GB | 12.9 s | 4.13 GB |

Each row is one run on a MacBook Pro with an Apple M3 Max and 48 GB of memory, on 25 December 2026, with a
release build of the Rust runtime. Other work ran on the machine, so read the times as approximate. The
circuits hash one field 10, 20, 40 and 80 times. Every proof was verified. Loading checks the bundle
and reads both keys. The whole run also makes the verifier key again from the circuit, which took 5 to
38 seconds. These are not measurements of a phone.

Noctium accepts circuits up to K25, the largest that ZKIR 4.0.0-rc.2 accepts, and refuses a larger
one with the name of its entry. No real circuit above K25 was completed here, and a machine can run out
of memory before the refusal appears. Midnight's key file states
its packed length in four bytes, so a packed prover key can have at most 4,294,967,295 bytes. The key
files above double with K. By that calculation the same kind of circuit has a key file of about 2.6 GB
at K23 and about 5.2 GB at K24, so its keys for K24 and K25 do not fit in the file format. This is a
calculation. K18 is the largest size that was run.

## Two-entrypoint interface fixture

[`ArtifactManifestInterface.lean`](../../tests/ArtifactManifestInterface.lean) and the [Compact 0.38.0 source](../../tests/compact/ArtifactManifestInterface.compact) export `readAmount(request)` and `readFlag(flag)`. The [regeneration check](../../tests/compact/artifact-manifest-interface.py) compares fresh compiler output with the retained [interface fixture](../../tests/fixtures/artifact-manifest-interface/compact-contract-info.json). Compact `Uint<8>` with maximum 255 maps to Noctium `UIntRange<256>`, and Compact `Boolean` maps to Noctium `Bool`. Both operations have one argument and one result. Compact gives each result a type without a name; Noctium names the corresponding public return `value`. Compact classifies these source circuits as pure and emits interface metadata without ZKIR. Noctium emits native entrypoint relations and plans for the same public signatures. This fixture compares the exported interface, not proof behavior.

The [artifact regression](../../runtime/tests/artifacts.rs) rebuilds two bundles from the retained Noctium payloads and the current Lean source. It checks each selected plan and circuit association, the source digest, the linked profile and the authenticated manifest, then joins the two verified operations. Removing a required plan rejects as `missing_role`, selecting the sibling plan rejects as `plan_mismatch`, and using the default profile rejects as `profile_mismatch`. Each rejection happens before an output bundle is created. The test uses synthetic public keys and build provenance, so deployed-key correspondence stays outside this check.

## Fixed-byte constructor bundle

The pinned Compact compiler exposes `ConstructorBytePattern.initialState` with
one `Uint8Array` source argument and an `inspect` circuit returning two ordered
`Uint<8>` values. With `[1, 128, 255]`, the initialized cells and `inspect`
result are 1 and 255. A two-byte argument rejects at the Compact constructor.
The selected Noctium profile keeps one `Bytes<3>` parameter, initializes the
same two `UIntRange<256>` cells from positions 0 and 2, and returns the same
ordered values through the fresh native relation. Its typed constructor also
rejects two bytes.

The [focused artifact test](../../runtime/tests/artifacts.rs) assembles an
`inspect` bundle from the fresh source, profile, plan, circuit and compiler
metadata with public synthetic test keys. It checks each retained payload
against the selected source and compiler output. Changing the first
constructor initializer's state in the same-operation plan rejects during
assembly as `plan_mismatch` because the compiler metadata pins the original
plan bytes. Changing the packaged plan rejects verification as
`digest_mismatch` against the authenticated manifest. The [comparison runner](../../tests/compact/constructor-byte-bundle.mjs)
runs the Compact program. The synthetic keys make this a metadata and
integrity check, not a deployed-key claim.

## Rust consumer boundary

`artifacts::verify(root, trusted_digest)` returns `VerifiedBundle`. `manifest()` exposes immutable metadata. `file(Role::Plan)` and the other role getters return retained verified bytes. Source getters require an explicit logical source name. Consumers should execute these retained bytes instead of reopening mutable filesystem paths after verification.

The native assembler now accepts `noctium-assemble --bundle DIRECTORY --manifest-sha256 TRUSTED_DIGEST --chain-params CHAIN.params --config PRIVATE_CONFIG.json --ttl-unix UNIX_SECONDS NEW_OUTPUT_DIRECTORY`. This route verifies public inputs before reading private configuration, then passes retained bytes to `assembly::assemble_verified`. Rust callers use `artifacts::verify(root, Some(trusted_digest))` followed by the same consumer API. See [native assembler evidence](native-assembler.md) for the real-key checks, altered-plan/key/profile rejection and execution after deleting the verified bundle directory.

Low-level explicit-input assembly and the C ABI retain their documented trusted-artifact boundary. Hashes and matching schemas do not prove circuit/plan semantic equivalence, executable provenance, or correspondence with a deployed verifier key. The external source revisions and native-tool hashes are recorded declarations, not build attestations. Native parameter/key decoding and official checker/prover/ledger acceptance remain separate gates.

## Earlier private-claim bundle

An earlier isolated build compared fresh compiler output with retained private-claim artifacts. It did not establish a new proof, deployment, or current release evidence. The focused artifact tests use synthetic keys for integrity checks.

## Generate TypeScript from Lean

From the repository root, use Node 24 and a new output directory.

```sh
lake build noctium
npm ci --prefix sdk/typescript --ignore-scripts
npm test --prefix sdk/typescript
.lake/build/bin/noctium compile tests/WitnessSource.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --bindings typescript \
  --output build/experiments/witness-ts
.lake/build/bin/noctium compile tests/ConstructorPreflight.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --bindings typescript \
  --output build/experiments/constructor-ts
.lake/build/bin/noctium compile examples/PrivateStateCounter.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --emit control --bindings typescript \
  --output build/experiments/private-counter-ts
tests/typescript-bindings.sh
```

Each entrypoint gets one module under `bindings/typescript/`. For example,
`TypedWitness.ScalarWitness.claim.ts` exports `client`, `binding`, `schema`,
`Input`, `Constructor`, `State` and `Result`. Resolve `@noctium/sdk` to the
built local `sdk/typescript` package. Run TypeScript with `--declaration` to
emit declarations alongside JavaScript. The
[caller](../../sdk/typescript/test/generated/caller.ts) uses the same imports
under NodeNext and browser bundler resolution. The test script builds both
from fresh compiler output, runs the caller with an in-memory transport and
checks rejection of a stale caller after a Lean field rename.

The [funded inspection test](sdk-operation-coverage.md#generated-inspection-client)
runs the generated ConstructorPreflight client on Node with a test transport
backed by Rust. The test covers a named UInt16 return and two scalar cells.

The compiler reads witness parameters from the source control plan. A private
record stays under `input.private`. Only declared public keys reach
`call.public`. Integer inputs use bigint. Codecs check bounds before dispatch
and encode canonical decimal strings. ABI 1 supports scalar cells and
constructor parameters, named scalar returns, and structured witness records
with Boolean and unsigned integer leaves. A root map from Native to Bool provides
[a typed point lookup](typescript-sdk-replay.md#reading-a-spent-key)
on the recovered state. Other map layouts and constructor witnesses
fail compilation.

The [counter caller](../../sdk/typescript/test/generated/private-counter.ts)
uses the complete provider names as quoted keys under `input.witnesses`.
The private read uses `private_state.read.NoctiumExamples.Wallet.saved.v1`.
The next callback uses `NoctiumExamples.nextValue` and receives a bigint
named `previous`. The SDK dispatches by exact name, operation and capability.
Two namespaces may share a leaf name. A duplicate full name, an empty
component or a component named `__proto__` fails generation. Record fields
still require a single identifier. This in-memory test covers callback
dispatch. The [Rust replay](typed-witnesses.md#private-counter-recovery-on-ledger-10)
covers two finalized transactions and private journal recovery.
The [installed TypeScript replay](typed-witnesses.md#installed-counter-client-in-node-and-chrome)
recovered two calls on each of the Node and browser adapters on Ledger 10.

The `typescriptBinding` inventory row records the file, ABI version 1 and
SHA-256 of the emitted bytes. The bundle verifier checks the inventory row
format. The TypeScript source stays outside the native payload. Verify the
source digest against trusted metadata before using external generated code.
Default and Rust-only builds omit TypeScript.
