# Apple silicon link audit

Rust 1.100.0, locked macOS arm64 graph, feature `localnet`, optimized dev profile.
The [source review](upstream/SOURCES.md) records all six MIT declarations.
The public packer checks all six before the rehearsal inventory is narrowed.

| Package | Dependency path from noctium-runtime | Link result |
|---|---|---|
| base58 0.2.0 | scale-value 0.18.2, default parser-ss58 | Keep. All three maps assign live data to this object. native_client also retains three functions. |
| enum_index 0.2.0 | midnight-onchain-runtime 5.0.0 | No object or symbol in any of the three programs. |
| enum_index_derive 0.2.0 | midnight-onchain-runtime 5.0.0 | Host procedural macro. No linked object, symbol or derive use in the pinned runtime source. |
| objc2 0.6.5 | midnight-storage 4.0.0 and midnight-storage-core 1.3.0 via sysinfo 0.39.6 and objc2-core-foundation or objc2-open-directory | No sysinfo or objc2 object or symbol in any program. |
| objc2-encode 4.1.0 | objc2 through the preceding paths | No object or symbol. |
| objc2-foundation 0.3.2 | sysinfo via objc2-open-directory 0.3.2 | No object or symbol. |

The pinned on-chain runtime declares both enum dependencies but its Rust sources use neither trait nor derive. Storage's sysinfo calls live in the stress-test module. The build enables no stress-test feature. Storage-core declares sysinfo without calling the crate. The native client uses SCALE decoding. Rust also compiled the default SS58 parser. The linker discarded the parser functions, but retained allocation and drop routines from the base58 object. A search for a decoder symbol alone would miss those routines.

## Repeat the check

Run the [local build](../local-install.md) with the release flags. For each package run
`cargo +1.100.0 tree --manifest-path runtime/Cargo.toml --locked --offline --features localnet -e normal -i PACKAGE`.
For each program under libexec (noctium-replay, noctium-bundle and native_client), take its SHA-256 and open `build/install/SHA256.map`. Match each library in the object list to its bracketed file number in the Symbols section. Stop before Dead Stripped Symbols. Check `nm PROGRAM` as well. The local maps contain builder paths and stay outside the archive.

| Program | SHA-256 | base58 file number | Live entries | Dead entries |
|---|---|---:|---:|---:|
| noctium-replay | 84d46e11500ec9afdf61e41051694496309e65e393b2fa0aa6d549336972d868 | 51 | 1 | 56 |
| noctium-bundle | 7913c3526d6ca0ef0fac6f2e35db5405564ed1184c5be34db3cb543d6a26b580 | 41 | 1 | 56 |
| native_client | 2c3d10e6c0641ebc62eced2c1dcff679a5ba358613ab2136845e40fb895d7f2f | 51 | 10 | 49 |

These counts include literal strings. Only native_client has base58 names in nm. No program has enum_index or objc2 names in nm. A changed lock or absent map keeps the full notice inventory. The packer treats even an input object as grounds to keep a notice. Other dependencies retain their existing coverage.

## Unsent question for debris/base58

We plan to distribute a macOS binary linked with base58 0.2.0 from crates.io. Cargo.toml declares MIT, but the published crate has no copyright line. Which exact copyright line and MIT notice should we include for this version?
