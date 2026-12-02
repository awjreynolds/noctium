# Guarded top-level caller artifact comparison

`Caller.lookup` and `NativeCaller.lookup` read a public `enabled` flag. When
enabled, each reads the immediate caller and writes its presence to `recorded`.
This check selects the absent top-level caller. It starts with `recorded = true`,
executes the enabled branch, and observes `recorded = false` after finality.

Compact 0.36.1 at `7fa3a117c5e7efe9d2c51da04263e5f0b3509144` emits
ZKIR 3.1. Noctium at `54e68efd20c2e989fb9b34142e15f035e12e178e`
selects the Ledger 9 ZKIR 3.2.1 profile and emits ZKIR 3.2. The two relations
agree on ordered public caller roles, not on their byte encoding.

| Role | Compact | Noctium |
| --- | --- | --- |
| Input | `enabled: Boolean` | public `enabled: Bool` |
| Caller | guarded `Maybe<PublicAddress>` with `is_some`, `is_left`, contract bytes, user bytes | guarded `present`, `isContract`, contract bytes, user bytes |
| Result | six physical fields in Maybe order | six physical fields returned as four logical names |
| Effect | guarded caller read and `recorded` write | guarded `readCaller` and Cell write |
| Communication | commitment enabled | commitment enabled |

The pinned Compact source and runtime check cover absent, contract, and user
callers with both guard values. The selected native context test checks the
same six cases. The new funded test binds the absent caller to a fresh bundle,
its installed verifier, a checked statement, and one finalized Ledger 9 call.
It rejects a different caller at program replay, an altered circuit payload at
bundle authentication, and a changed public communication commitment at
Ledger 9 proof verification.

## Rebuild and check

Run from a checkout of the recorded Noctium revision with the pinned Compact
0.36.1 executable and runtime 0.21.0 package. The retained native toolchain
file records the official 3.2.1 source revision, Rust 1.100.0, and the local
binary SHA-256. The official CLI still reports 3.2.0 for this release. The
native verifier uses the public `bls_midnight_2p9` parameter file.

```sh
"$COMPACTC_0361" --version
"$COMPACTC_0361" tests/compact/Caller.compact build/experiments/1791-caller-artifact/compact
cmp build/experiments/1791-caller-artifact/compact/zkir/lookup.zkir tests/fixtures/caller-artifact/compact-lookup.zkir
cmp build/experiments/1791-caller-artifact/compact/compiler/contract-info.json tests/fixtures/caller-artifact/compact-contract-info.json
mkdir -p build/experiments/1791-caller-artifact/compact/contract/node_modules/@midnight-ntwrk
ln -s "$COMPACT_RUNTIME_0210" build/experiments/1791-caller-artifact/compact/contract/node_modules/@midnight-ntwrk/compact-runtime
NOCTIUM_COMPACT_RUNTIME_DIR="$COMPACT_RUNTIME_0210" node tests/compact/caller.mjs build/experiments/1791-caller-artifact/compact

lake exe noctium compile tests/NativeCaller.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --output build/experiments/1791-caller-artifact/native
NOCTIUM_CALLER_DIR="$PWD/build/experiments/1791-caller-artifact/native" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
    --no-default-features --features zkir-321 --test native_caller \
    -- --ignored --nocapture
mkdir -p build/experiments/1791-caller-artifact/keys
"$NATIVE_ZKIR_321" compile \
  build/experiments/1791-caller-artifact/native/NativeCaller.lookup.zkir \
  build/experiments/1791-caller-artifact/keys/entrypoint.prover \
  build/experiments/1791-caller-artifact/keys/entrypoint.verifier
cargo +1.100.0 run --manifest-path runtime/Cargo.toml --locked \
  --no-default-features --features zkir-321 --bin noctium-bundle -- \
  assemble tests/fixtures/caller-artifact/recipe.json \
  build/experiments/1791-caller-artifact/bundle
node tests/compact/caller-artifact.mjs \
  build/experiments/1791-caller-artifact/native \
  tests/fixtures/caller-artifact/finalized-receipt.json \
  build/experiments/1791-caller-artifact/bundle
```

The Compact source SHA-256 is
`527c22272bc46b027cddd6a20a0a7c8a2089c6d26525ad56dec9dbad70c1705d`;
its ZKIR is
`b573cf338e7cbd54906ed9aa4791e87f8fac851aba956b05f0ba13721927459b`.
The native source SHA-256 is
`4640d24ab905c49899954ca63e2495dd462dad590b233c8e14dd359c3cd77cdf`;
the circuit is
`bd764e1445894c73e5e4e06aba068f2a37acbf9863c42d783bb8a5d56449c78e`;
the plan is
`749013d2de6e4dda8e46a7e305d7e88f88b138d31da22e268a487a3344784667`;
and the verifier key is
`014cff0160a43ee149e1808febe744d95780545e9e665a8896d33be22423e0dc`.
The authenticated bundle manifest SHA-256 is
`c014db1269183c38ce451fcb48ed607dbee57b1847b827f0408249f1dc579959`.

## Funded replay

Use the owned development Ledger 9 loopback node and a verified public proof
parameter cache. The test creates a new synthetic deployment and call. It
reads the installed verifier from the deployed contract and compares its exact
bytes with the bundle key. It checks the native execution and then matches the
final state to the checked prediction.

```sh
NOCTIUM_CALLER_ARTIFACT_NODE=http://127.0.0.1:19944 \
NOCTIUM_CALLER_ARTIFACT_BUNDLE="$PWD/build/experiments/1791-caller-artifact/bundle" \
NOCTIUM_CALLER_ARTIFACT_PIN=c014db1269183c38ce451fcb48ed607dbee57b1847b827f0408249f1dc579959 \
NOCTIUM_CALLER_ARTIFACT_PARAMETER_CACHE=/path/to/public-parameter-cache \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
    --no-default-features --features localnet,zkir-321 --lib \
    caller_bundle_binds_absent_context_and_finalized_state -- --ignored --nocapture
```

The deployment finalized at block 59745 with transaction
`0ccf5d345cdccc1e9df15dad4aad869382478f69c2e013d608bb27a2d48823b5`.
The call finalized at block 59748 with transaction
`1c87bc671614579f62c38777ff5082915a85aabd89706fa1748cc86964ead90d`.
The final state SHA-256 is
`74ee5b656be5ca221e4a393f61537748b3c9073ae2c75cf58b93558cc80d4328`.
The retained receipt records both block hashes and every selected artifact
identity. The test passed once against the owned node. It does not establish
byte-for-byte Compact and native artifact equivalence or other caller offers.

## Distinct caller and self addresses

A separate checked A to B call pins A to 32 bytes of `11` and B to 32 bytes
of `22`. B returns its own address followed by the immediate contract caller,
so Compact and the selected native replay both return `[B, A]`. The native
assembly contains exactly two calls, with A as parent and B as child. A
parent commitment to `[A, B]` rejects. An alternate caller context fails
the call forest check even when the parent commits to its altered result.
An alternate child target address also rejects against A's claim.
[Source pair](../../tests/DistinctCallerSelf.lean) ·
[Compact comparator](../../tests/compact/distinct-caller-self.mjs) ·
[Native replay](../../runtime/tests/distinct_caller_self.rs) ·
[Commands and hashes](distinct-caller-self-receipt.json)
