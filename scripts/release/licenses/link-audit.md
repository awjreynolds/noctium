# Apple silicon link audit

Rust 1.100.0, locked macOS arm64 graph, feature `localnet`, optimized dev profile.
The runtime uses `scale_value::scale::decode_as_type` for events and calls. This decoder needs no optional features. Disabling defaults on scale-value 0.18.2 removes base58 0.2.0 and yap 0.12.0. All 443 retained packages keep their versions, sources and checksums.

The public packer still refuses five [unresolved MIT copyright lines](upstream/SOURCES.md). It checks the full Cargo graph before consulting link maps. The five enum and objc2 packages below appear in the graph but contribute no objects or symbols. The release command also requires the five [owner settings](../owner.json).

| Package | Dependency path from noctium-runtime | Link result |
|---|---|---|
| base58 0.2.0 | No path. The runtime disables parser-ss58. | No base58 crate object or live symbol in any program. |
| enum_index 0.2.0 | midnight-onchain-runtime 5.0.0 | No object or symbol in any of the three programs. |
| enum_index_derive 0.2.0 | midnight-onchain-runtime 5.0.0 | Host procedural macro. No linked object, symbol or derive use in the pinned runtime source. |
| objc2 0.6.5 | midnight-storage 4.0.0 and midnight-storage-core 1.3.0 via sysinfo 0.39.6 and objc2-core-foundation or objc2-open-directory | No sysinfo or objc2 object or symbol in any program. |
| objc2-encode 4.1.0 | objc2 through the preceding paths | No object or symbol. |
| objc2-foundation 0.3.2 | sysinfo via objc2-open-directory 0.3.2 | No object or symbol. |

The pinned on-chain runtime declares both enum dependencies but its Rust sources use neither trait nor derive. Storage's sysinfo calls live in the stress-test module. The build enables no stress-test feature. Storage-core declares sysinfo without calling the crate.

## Repeat the check

Run the [local build](../local-install.md) with the release flags. Check the complete tree with
`cargo +1.100.0 tree --manifest-path runtime/Cargo.toml --locked --offline --features localnet -e normal,build,dev`.
Search for `base58 v` and `yap v`. Neither should appear. Replace the edge options with
`-e features -i scale-value` to check the direct dependency, or `-e normal -i PACKAGE` to trace each remaining package.

For each program under libexec, take its SHA-256 and open `build/install/SHA256.map`. Search the full object list, live symbols and dead stripped symbols for `base58`, `enum_index` and `objc2`. Check `nm PROGRAM` for the same names. The local maps contain builder paths and stay outside the archive.

| Program | SHA-256 | base58 objects or live symbols | base58 nm matches |
|---|---|---:|---:|
| noctium-replay | ace6bc12df2ad0b641bfdb6e1442aca40b7bd78f08d66bfc8ee6fbcad7975991 | 0 | 0 |
| noctium-bundle | 7c2b7fb3bd84497ade2c713e4ac25aee6be87f3ebe7723816ab2128a8edc8be7 | 0 | 0 |
| native_client | 1670148948ac21e62c8a8a555e841ee33df97abc6f5eaa085216f4bc6683692f | 0 | 0 |

Each map contains one text match for `base58` under Dead Stripped Symbols. The file numbers (41, 31 and 41 in table order) point to `libbip32`. The linker discarded `bip32::ExtendedKey::write_base58` in all three programs.

A changed lock or missing map keeps the full notice inventory. The packer keeps a notice even when only an input object appears.
