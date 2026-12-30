# Local node and target ledger: the stop (#2723)

The live run used node 3.0.0-beta.1 (`d77a935fbbaa1dd3a95ca961e61f7c001bee17e8`),
whose advertised ledger is 10.1.0.0-rc.0. The target is ledger 10.1.0.0-rc.2
(`e95ea686c5c586be7607af360b24f8e296cf6114`). Assume the published image
was built from that node commit and lock file. This compares source text,
not running binaries, runtime state, or reproducible compilation.

## Which ledger resolves

Read [node Cargo.toml](https://github.com/midnightntwrk/midnight-node/blob/d77a935fbbaa1dd3a95ca961e61f7c001bee17e8/Cargo.toml#L127-L156)
and [Cargo.lock](https://github.com/midnightntwrk/midnight-node/blob/d77a935fbbaa1dd3a95ca961e61f7c001bee17e8/Cargo.lock).
The workspace aliases for ledger 10 select ledger 1.0.0, runtime/state/VM
5.0.0, storage/coin structure/transient crypto 4.0.0, zswap 10.0.0.
Ledger-v10 names those dependencies; runtime names state/VM 5.0.0, storage
names storage-core 1.3.0. Runtime and storage core enable layout-v2, gc-v1,
and parity DB. Older runtime 3.1.2/4.0.1, state 3.0.2/4.0.1, VM 3.1.2/4.0.1,
storage 2.0.5/3.0.0, coin structure 2.0.2/3.0.1, transient crypto 2.2.0/3.1.0,
static 9.0.0/10.0.0, zswap 8.1.3/9.0.1 and ZKIR 2.2.0/3.2.1 are separate
older entries. Ledger 10 includes some older compatibility dependencies;
V4 proof dispatch selects transient crypto 4. The two registry packages
base crypto 1.1.1 and serialize 1.2.1 each have only one lock entry.

Their public registry archives matched the lock checksums:
base crypto `6dab067703b7d562c8bd7146adb18fda49622a57d0519e135e964bb6225acb5f`,
serialize `08c3c1c593d3f7d690a725a0f03432039bdfc7c4c386f9b1550a3409756a9d9b`.
Both .cargo_vcs_info.json files record
`bd3a28ae1eaa9206cee5c5704fbda8f7ec2cebcf`, with paths base-crypto and
serialize. All their src bytes match that commit (15 and 6 files).
Other local Git commits come directly from the lock source fragments.
The target lock and midnight-releases.json select ledger rc.2 and ZKIR rc.2.

## Source trees

For each [table row](stop-node-ledger.json), using the ledger repository
(or ZKIR for its last row), set A to the local commit, B to target and
P to the source folder.

```sh
git rev-parse "$A:$P" "$B:$P"
git diff --name-only "$A" "$B" -- "$P"
git diff -U0 "$A" "$B" -- "$P"
```

Counts include test files. Runtime notes exclude test-only hunks. Equal
tree IDs establish identical src contents, not identical binaries, Cargo
features, dependency graphs, embedded parameters or database contents.

| Crate / folder | Node commit | Target commit | Node tree | Target tree | Changed files | Verdict and reason |
| --- | --- | --- | --- | --- | ---: | --- |
| `midnight-ledger-v10` / `ledger/src` | `43810fcfd5d6c698faa288d38803d0415da4e0b2` | `e95ea686c5c586be7607af360b24f8e296cf6114` | `a99c0171c74415c2e3ec15f41fb795c77648ef2b` | `a99c0171c74415c2e3ec15f41fb795c77648ef2b` | 0 | no change: Transaction well-formedness, public input formation and operation proof dispatch source is identical. |
| `midnight-onchain-runtime` / `onchain-runtime/src` | `08318f95c7699b2326136451e1bbbcd83d8b10bd` | `e95ea686c5c586be7607af360b24f8e296cf6114` | `9408b2695160576da53b3dc0ff20340269ecec26` | `9408b2695160576da53b3dc0ff20340269ecec26` | 0 | no change: Transcript and runtime source trees are identical. |
| `midnight-onchain-state` / `onchain-state/src` | `1233a36841124c35550f60ea85cafc57f68e54b5` | `e95ea686c5c586be7607af360b24f8e296cf6114` | `49a0df0e15dc5ccdf02c7073f42aa0d7d00f6b45` | `49a0df0e15dc5ccdf02c7073f42aa0d7d00f6b45` | 0 | no change: State representation and comparison source trees are identical. |
| `midnight-onchain-vm` / `onchain-vm/src` | `59817f00c4b577bbb2a73b53317636177441f7d8` | `e95ea686c5c586be7607af360b24f8e296cf6114` | `1abf1dce32c79b56f19ea1afe98e28a6830af2c4` | `1abf1dce32c79b56f19ea1afe98e28a6830af2c4` | 0 | no change: VM instruction source trees are identical. |
| `midnight-storage` / `storage/src` | `c93146e687114f1e2e410b47b5f617f0d70088f3` | `e95ea686c5c586be7607af360b24f8e296cf6114` | `4fe1f9fd15e37e1a141c2492b1e9b38cc8855f27` | `4fe1f9fd15e37e1a141c2492b1e9b38cc8855f27` | 0 | no change: Storage wrapper source is identical; storage-core differs. |
| `midnight-storage-core` / `storage-core/src` | `8b88a81a008b88614d5d4e4fe8ec78591cc1123a` | `e95ea686c5c586be7607af360b24f8e296cf6114` | `6943f6150acf0a78723adc8e160469fb6f03f1b9` | `e3dbef5a2ceb14eb16fbb06d75a196e400d83b4e` | 8 | cannot tell: Decoder, canonical graph refusal, root/ref counts and GC differ; no actual stop storage path or DB contents were traced. |
| `midnight-coin-structure` / `coin-structure/src` | `1582927389bb1fa1bf9da1339a801e82859b3862` | `e95ea686c5c586be7607af360b24f8e296cf6114` | `4d9fb25759578fb8fd05ddd6aa478489ed4e796f` | `4d9fb25759578fb8fd05ddd6aa478489ed4e796f` | 0 | no change: Coin structures have identical source trees. |
| `midnight-transient-crypto` / `transient-crypto/src` | `51492cbce2b51bf4ab7cf07a3975098a76cd193b` | `e95ea686c5c586be7607af360b24f8e296cf6114` | `7928f9c5fead439db6efacbb77ee15cc0483d383` | `928751b81d50170bf7b1c799e353c03f2fc6ae88` | 1 | another result: Same valid key and proof checking path, but malformed lazy verifier keys can now return errors or be cached invalid rather than panic or reparse. |
| `midnight-base-crypto` / `base-crypto/src` | `bd3a28ae1eaa9206cee5c5704fbda8f7ec2cebcf` | `e95ea686c5c586be7607af360b24f8e296cf6114` | `1959aa02a550e84240c3b0b729ce0651b7596922` | `1959aa02a550e84240c3b0b729ce0651b7596922` | 0 | no change: Registry archive checksum and all 15 src files match the recorded Git commit; its src tree equals target. |
| `midnight-serialize` / `serialize/src` | `bd3a28ae1eaa9206cee5c5704fbda8f7ec2cebcf` | `e95ea686c5c586be7607af360b24f8e296cf6114` | `09c9275c8f3538c272f14a6f29b6069e95aaa009` | `09c9275c8f3538c272f14a6f29b6069e95aaa009` | 0 | no change: Registry archive checksum and all six src files match the recorded Git commit; its src tree equals target. |
| `midnight-ledger-static` / `static/src` | `87224a8366a81a252facbd78673bf0a4f821e6d1` | `e95ea686c5c586be7607af360b24f8e296cf6114` | `7a0dd875d9a662b057264a15379dae6ab886e9ca` | `7a0dd875d9a662b057264a15379dae6ab886e9ca` | 0 | no change: Static src tree identical; this does not compare non-src embedded parameters. |
| `midnight-zswap` / `zswap/src` | `7e2db7a617d5652ffb916914318f773fff4a7ebd` | `e95ea686c5c586be7607af360b24f8e296cf6114` | `54793f0739b7a77faca8b2f58f48e2dacb79b101` | `54793f0739b7a77faca8b2f58f48e2dacb79b101` | 0 | no change: Zswap offer handling has identical src tree. |
| `midnight-zkir` / `zkir/src` | `3ec876c0a311e4979536ae432d2c810e324ace64` | `57039d9cb4648424f563197b07be89dd198df704` | `e9a8b1dedddfb717717559413abb4938f7958336` | `51a9e6b78509d6e924367799022f76087b5895d2` | 5 | cannot reach: Checking a supplied V4 proof uses the verifier key and transient crypto, not the ZKIR proving relation; separate proving behavior changed. |

## Changed storage core

Target-side coordinates within storage-core/src, from git diff -U0.
Eight files changed (1,340 insertions and 80 deletions including tests).
No claim is made that every storage operation ran during the stop.

| File, target lines | Classification | Reason |
| --- | --- | --- |
| arena.rs:327–394 | cannot tell | Iterative stored-child decoder removes old depth bound; equivalent within old bound, actual graph not traced. |
| arena.rs:424–433 | same result | refs_iter returns same child hashes without allocations. |
| arena.rs:759–765 | same result | Cache hit's Ref(key) unchanged; helper caller documentation updated. |
| arena.rs:1170–1172,1201–1220 | same result | Memo retains decoded typed values and heights rather than relying on global cache. |
| arena.rs:1353–1365 | same result | Reused wire-hash memo preserves canonical graph and height checks. |
| arena.rs:1384–1395,1398–1400 | another result | Early refusal of noncanonical node hash; old final normal-form check refused it later, error/work differs. |
| backend.rs:120–132,134–148,729–743,798,818–819,844 | same result | Batches distinct root counts with single-key fallback; consistent DB delta arithmetic unchanged. |
| backend.rs:874–886 | same result | Moves cache entries into vector, same keys written. |
| backend.rs:1092–1122 | cannot tell | Layout-v2 skips stored node refcount updates, handles unpaired decrements; promotion and underflow differ. |
| backend.rs:1329–1349 | cannot tell | Unbounded stored-child decode; deeper graphs can differ. |
| cache.rs:103,108–114 | same result | Clear becomes test-only; drain preserves MRU order. |
| db.rs:273–289,319–358 | same result | Default root counts, key scan and child lookup return previous object-derived information under DB contracts. |
| db/paritydb.rs:19,239–240 | cannot tell | Changed stored-child decode and error detail may restore formerly refused deep graphs. |
| db/paritydb.rs:418–451,460,463–464,470–471 | same result | Key-only/full scan share resume logic; clean key enumeration unchanged, deep object decode may differ. |
| db/sql.rs:76,476 | cannot reach | SQLite-specific change; workspace selects parity DB. |
| gc.rs:92–131 | cannot tell | Debug assertions compare child lists; depends on profile and GC. |
| gc.rs:210,228–240 | another result | Batches child references and marks missing requested keys, avoiding grey nodes; consistent DB reachable set unchanged. |
| gc.rs:260–265 | same result | Key-only scan deletes same unmarked keys under scan contract. |
| storage.rs:295–304,366–385 | same result | Wrapper delegates batches and scans to backend. |

Changed tests in arena.rs, backend.rs, cache.rs, db.rs and gc.rs counted
in figures, not treated as runtime. Storage wrapper/state/VM source
match, but storage-core differs.

## Changed verifier code

The identical ledger verify.rs:1963–2041 refuses malformed transcript,
forbidden Dust transfer, noncanonical noops and excess gas. Lines
2043–2075 verify operation proof against public inputs; structure.rs:586–605
selects V4 key, invokes transient crypto 4, maps errors to InvalidProof.
Old transient crypto proofs.rs:817–831,879–887 checks accumulator count,
initializes key. Actual proof arithmetic does not change in compared
source. proofs.rs changes 89 inserted and 16 removed lines.

| File / target lines | Classification | Reason |
| --- | --- | --- |
| proofs.rs:634–638 | same result | Documentation on lazy parse and unwind/abort. |
| proofs.rs:731–783 | another result | parse_verifier_key catches read panic when unwinding, reports bad encoding and retains error detail. Old also rejected unread bytes, but did not catch panic. |
| proofs.rs:892–903 | another result | Recovers poisoned mutex instead of panic. |
| proofs.rs:904–936 | another result | Parses outside lock and caches invalid or valid result; malformed key returns error/known invalid rather than panic/poison/retry. Well-formed key uses same parser and bytes. |
| proofs.rs:939,946 | same result | Serialization/original bytes preserved, poisoned lock handling differs. |

Node Cargo.toml:428 sets panic = "unwind"; actual image profile assumed,
not verified. Abort cannot be caught. No malformed key, proof, graph, GC
or runtime test executed. The difference is parser/refusal reliability,
not proof of another theorem about the contract.

## Proof side: ZKIR

Local ZKIR rc.1 and target rc.2 differ in five files, 89 inserted and
30 removed lines. The modern proofs, circuits, curves and zk-stdlib lock
entries all resolve to 4575056ad96a2e70321f0bd8577dea2cd8d8b2e3
(midnight-proofs 0.9.0-rc.2, circuits 8.0.0-rc.2, curves 0.4.0-rc.2,
zk-stdlib 3.0.0-rc.2). This compares pins, not their full source.
Ledger proving_versions.rs:104–173 dispatches witness checks/proving
to ZKIR. verify.rs:2043–2075 and structure.rs:586–605 verify a supplied
V4 proof through transient crypto; old proofs.rs:733–756 DummyRelation
has no executable circuit. The following changes cannot be reached when
the node verifies the supplied proof, but can affect proving.

| ZKIR file / target lines | Classification | Reason |
| --- | --- | --- |
| ir.rs:496,1318–1322,1346–1364 | cannot reach | Documents accumulator selection and inactive inner-proof witness consumption. |
| ir_instructions/accumulate.rs:111–112,130–133,214–222 | cannot reach | Selection may consume two accumulators, produce one. |
| ir_instructions/prepare_verification.rs:40,138–156 | cannot reach | Prover-side off-circuit inner proof verification/pairing. |
| ir_instructions/select.rs:14–25,44,78,132–135,144–170 | cannot reach | Accumulator support and selected encoding constraints. |
| ir_vm.rs:926–941,963,1781–1784 | cannot reach | Guarded-off witness not consumed, expected count and index advancement change. |

## Limits

The offline check validates coverage, identity pins, tree/count consistency
and verdicts. It cannot repeat upstream comparison without the upstream
repos, which are not part of the patch. Source identity is not binary
identity.

May say: The stop ran on node 3.0.0-beta.1 with ledger 10.1.0.0-rc.0, whose
ledger, runtime, state, VM and most compared source trees match target
10.1.0.0-rc.2; verifier-key parsing and storage-core differ, and changed
ZKIR proving code is outside supplied-proof verification.

May not say: The live stop ran on ledger 10.1.0.0-rc.2, or the two versions
are equivalent in proof, transaction refusal, state storage or all execution.
