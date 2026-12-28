# Upstream MIT notice sources

The table records the archive checksums from `runtime/Cargo.lock` at 53ddf94b7. The current lock retains every listed package except base58. The notice files in this directory are byte-for-byte copies from the pinned upstream URLs. No copyright owner was inferred from Cargo author metadata.

| Package | Cargo archive SHA-256 | Upstream source | Notice SHA-256 or result |
|---|---|---|---|
| `base58 0.2.0` | `6107fe1be6682a68940da878d9e9f5e90ca5745b3dec9fd1bb393c8777d4f581` | [source commit `72795451f9261c8b543bb6ce59117ba069497fdb`](https://github.com/debris/base58/tree/72795451f9261c8b543bb6ce59117ba069497fdb) | No LICENSE, NOTICE, COPYING, or copyright file exists in this tree. README has no license notice. No owner or year was added. |
| `blake2b_simd 1.0.5` | `3560a7b1951efe814fcd721938313adc56753ca39f4b23847d7e9a2402f5dbff` | [`LICENSE` at `47714dc3c424e82213d7f2eb4a833e3843017be5`](https://github.com/oconnor663/blake2_simd/blob/47714dc3c424e82213d7f2eb4a833e3843017be5/LICENSE) | `blake2b_simd-1.0.5-LICENSE.txt`, `27e0387973d6b8507cb15f825f6f26e0278d4d5857082c1f56b49a7b39a90183` |
| `enum_index 0.2.0` | `f5532bdea562e7be83060c36185eecccba82fe16729d2eaad2891d65417656dd` | [upstream repository](https://github.com/regresscheck/enum_index), version update commit `c3558aaa0fc66909f50ae1205443cd545b0988cc` | No LICENSE, NOTICE, COPYING, or copyright file exists in the version-update tree or the later `65bc051317d92732c53198812f2335dc53df9bac` and `2dd4839f2112cdacc951b1625b3371da45bd7db9` trees. No owner or year was added. |
| `enum_index_derive 0.2.0` | `8ab22c8085548bf06190113dca556e149ecdbb05ae5b972a2b9899f26b944ee4` | [same upstream repository](https://github.com/regresscheck/enum_index), version update commit `c3558aaa0fc66909f50ae1205443cd545b0988cc` | Shares the repository evidence above. No notice file was found. |
| `introspection 0.1.0` | `8aef96cc8e702a9107d35e7eb802f60c8f3babb94c5b1d5eac7c6b99116344ff` | [`LICENSE` at `76892e204c9ae74a2d292cbdb840e47b9e577297`](https://github.com/vityafx/introspection/blob/76892e204c9ae74a2d292cbdb840e47b9e577297/LICENSE) | `introspection-0.1.0-LICENSE.txt`, `186750c939ffa30d0f3a29a90ae50a130f0e4ac1f02d43f47a354fa8361582d4` |
| `introspection-derive 0.1.0` | `7f40c436bdcb61b4dcd7c302029c522150b45e4f048cacd0ad845b48ba3b1cac` | [same upstream LICENSE](https://github.com/vityafx/introspection/blob/76892e204c9ae74a2d292cbdb840e47b9e577297/LICENSE) | Shares `introspection-0.1.0-LICENSE.txt`. The upstream file names Victor Polevoy and 2017. |
| `objc2 0.6.5` | `08849bbd4767dfae9457696856ae1c84fe4e0281bbe4a7abff2d0e06fb7981f8` | [`LICENSE.md` at `d7d2fa23ceaa5e6096c923b081040e5d81b3b9df`](https://github.com/madsmtm/objc2/blob/d7d2fa23ceaa5e6096c923b081040e5d81b3b9df/LICENSE.md) | `objc2-0.6.5-LICENSE.md`, `7f976f7e9cb2d87df7230606feb932c3f21ac0e664045a775b600046ff850c54` |
| `objc2-encode 4.1.0` | `ef25abbcd74fb2609453eb695bd2f860d389e457f67dc17cafc8b8cbc89d0c33` | [`LICENSE.md` at `8d214f5477365ffcbcbb7de058c86ed9a518efb7`](https://github.com/madsmtm/objc2/blob/8d214f5477365ffcbcbb7de058c86ed9a518efb7/LICENSE.md) | `objc2-encode-4.1.0-LICENSE.md`, `7f976f7e9cb2d87df7230606feb932c3f21ac0e664045a775b600046ff850c54` |
| `objc2-foundation 0.3.2` | `e3e0adef53c21f888deb4fa59fc59f7eb17404926ee8a6f59f5df0fd7f9f3272` | [`LICENSE.md` at `7b1abfd750a2cacaea71d6a56ecfb83cb7de560b`](https://github.com/madsmtm/objc2/blob/7b1abfd750a2cacaea71d6a56ecfb83cb7de560b/LICENSE.md) | `objc2-foundation-0.3.2-LICENSE.md`, `7f976f7e9cb2d87df7230606feb932c3f21ac0e664045a775b600046ff850c54` |

The `objc2` upstream file is a crate license notice. It identifies these three crates as MIT licensed but refers to the MIT text by URL. It contains no copyright holder line. Copies above preserve that upstream file exactly.

The `introspection` and `enum_index` crate archives have no `.cargo_vcs_info.json`. Their source links therefore identify the upstream repositories and notice evidence, not an independently verified publication commit. The `introspection` notice was added to its upstream repository in 2017. The base58 and objc2 crate archives do include `.cargo_vcs_info.json`, and the commits above match those records.

## Earlier source history

The crates.io index lists earlier releases of the two unresolved families. Their source archives were checked against the index checksums and contain no LICENSE, NOTICE, COPYING, or copyright file:

| Earlier package | Version | Archive SHA-256 | Result |
|---|---|---|---|
| `base58` | `0.1.0` | `5024ee8015f02155eee35c711107ddd9a9bf3cb689cf2a9089c97e79b6e1ae83` | No notice file or source header found. |
| `enum_index` | `0.1.0` | `533636e5355faffe02227214a230df0944ed3cd642012a8ac3af33c556de6af6` | No notice file or source header found. |
| `enum_index` | `0.1.1` | `0b350733f68f271a666592e5f8918ea1026d206ddbeb383111882280580fcca5` | No notice file or source header found. |
| `enum_index_derive` | `0.1.0` | `4a73824117245323c223dc2d30b1b55fa9c13b4b2b7a0370dc6b52d1332d5015` | No notice file or source header found. |
| `enum_index_derive` | `0.1.1` | `ef2b1fb23b1581c78f8c8f6a2704f8463e5663917485da9a879d94293cdd6116` | No notice file or source header found. |

The upstream `objc2` tags `objc2-0.2.7`, `objc2-0.4.1`, and `objc2-0.5.3` each contain the same root `LICENSE.txt`, SHA-256 `e353f37b12aefbb9f9b29490e837cfee05d9bda70804b3562839a3285c1df1e5`. It names Steven Sheldon. The exact text from tag `objc2-0.5.3` is preserved in `objc2-0.5.3-LICENSE.txt` as historical evidence. The later upstream commit `cfb199226661ec6e4939fcd7cd7531b3c5453076` removed `LICENSE.txt` and added `LICENSE.md`; that file says `objc2`, `objc2-foundation`, and `objc2-encode` are MIT licensed and links the MIT text, with no holder line. It gives no explanation about the older copyright line. The three locked crate source commits include this later `LICENSE.md`.

The `objc2` locked crate sources contain no copyright headers. The one `objc2-foundation` search hit is an Apple documentation symbol name, not a source notice. No upstream owner was inferred for the locked package files.

The upstream `objc2` repository added `LICENSE-MIT.txt` in commit `ee9a7ada2131f5944b8750428e265c15632f2a19` on 18 March 2026. That later file says `Copyright 2026 Mads Marquart`. It is absent from all three locked source commits, so it is recorded here as later upstream history only.

Source headers were searched in all nine locked crate archives and in the five earlier archives above. No copyright or SPDX notice appeared. The BLAKE2b and introspection notice files and the exact `objc2` license files are the only notice files recovered here.
