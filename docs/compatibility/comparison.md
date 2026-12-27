# Noctium and Compact capabilities

This page compares Noctium with Compact 0.38.0, language 0.30, in its Ledger 10 mode (`--feature-ledger-10`). Noctium targets Ledger 10 with ZKIR 4.0.0-rc.2. Results from a proof, a local network or a host have not been repeated on that target and are open. Scope varies by operation, type and execution path. [Pinned releases and evidence](compact-feature-matrix.json) · [Parity workstreams and acceptance](compact-parity.md)

The published node 3.0.0-beta.1 and indexer 4.5.0-rc.0 are built from ledger 10.1.0.0-rc.0. Noctium's runtime uses 10.1.0.0-rc.2. A live run on Ledger 10 therefore shows that this node accepted the transaction. It does not test the rules of rc.2 on a node.

## Contract features

| Area | Noctium | Compact 0.38.0 |
| --- | --- | --- |
| Types and control | Scoped Lean syntax for fields, bounded integers, Booleans, bytes, records, tuples, vectors and enums. Typed helpers, modules, bounded generics and finite loops. | Field, Uint, Boolean, Bytes, structs, tuples, vectors and enums. Circuits, modules, generics and bounded iteration. |
| Private witnesses | Typed host providers and wallet-owned cells. Compiler checks private flows to public sinks. Staged writes travel through the host journal. | Witness signatures, host-supplied implementations, application-managed private state and explicit disclosure. |
| Ledger | Native Impact lowering for checked state effects, typed calls and events. Finalized composed calls and the token port are open on Ledger 10. | Ledger declarations, state operations, contract references and events through the supported compiler and runtime interfaces. |
| Cryptography | Typed Jubjub and foreign-field operations, byte and field hashing, and ECDSA, Schnorr and Ed25519 helpers with scoped evidence. | Hashing, typed curve operations and signature helpers through the standard library. Circuits for Ledger 10 can verify other proofs. |
| Contract specifications | Lean theorems and tactics. The one-time claim has scoped correctness and privacy evidence. General compiler preservation is open. | The pinned compiler's source and generated interfaces provide the comparison baseline for executable contracts. |

[Compact language and compiler](https://github.com/LFDT-Minokawa/compact/tree/d542da7d7b9ea109ecf73f44eca43e7bdeedcc56) · [Feature-level evidence and gaps](compact-feature-matrix.json) · [Noctium assurance scope](../designs/architecture.md#assurance-boundaries)

### Missing in Noctium

The [feature register](compact-feature-matrix.json) has a row for each of these with the status `missing` or `later`. They are in the order in which a contract author is likely to need them:

1. Order comparison `<`, `<=`, `>` and `>=` as a Boolean value.
2. Circuits that a contract defines and calls, in the contract source.
3. Enum values in ledger state, then Vector, tuple, Maybe and Either values.
4. A message on every failed check.
5. Local names and loops beside ledger operations.
6. A call of another contract in one expression.
7. `Counter.raiseTo` and `Counter.lowerTo`, and the ledger type `NumberedSet`.
8. Loops and Merkle tree inserts in a constructor, and default state without a constructor.
9. `serialize` and `deserialize` for an application, a formatter, and a tool that updates old source.
10. The source line of a step that fails in the host. Compact writes a source map beside its JavaScript.
11. Circuits that verify other proofs. They are planned for later.

### Different on purpose

| Compact 0.38.0 | Noctium |
| --- | --- |
| `=`, `+=`, `-=` and a bare field stand for `write`, `increment`, `decrement` and `read`. | One form for each operation. |
| `include` and `--compact-path` search folders for a file name. | Lean imports, which name a module of a package. |
| `--no-communications-commitment` leaves the commitment out of a circuit. | Every circuit binds it. |

### Narrower limits

Both compilers stop at 248 bits for an unsigned integer and at 16777216 bytes for a byte string. Compact also allows 16777216 elements in a vector and steps in a loop. Noctium writes loops out and stops at 65536 source nodes, so a loop of 4096 steps with one witness call does not compile. A composite value has at most 4096 parts.

### Ledger collection gaps

The feature register links implemented Map, Set, List and Counter paths to their source and checks. Expression-valued Counter updates and scalar Lists have matched native and Compact fixtures. One [finalized call](../development/coin-claims-localnet-receipt.json) on a local Ledger 10 node, `CoinPlaces.keep`, stores one shielded coin in a List and a Cell, a second in a Set and a third in a Map. A call that stores one coin in all four has no run on a node. A native query-context test also covers two-coin List ordering. Broader collection and SDK iterator cases remain open. [Counter checks](../development/native-counter.md) · [List checks](../development/native-lists.md)

Compact's List head returns `Maybe<T>`. Noctium's `headOrDefault` binds presence and typed defaults, while strict `head` requires a nonempty List. The scoped native examples cover Noctium's result shapes. Matched reference checks are still required for equivalence. [Pinned ledger ADT reference](https://github.com/LFDT-Minokawa/compact/blob/d542da7d7b9ea109ecf73f44eca43e7bdeedcc56/doc/ledger-adt.mdx) · [Noctium List examples](../development/native-lists.md)

### Stored Bool and UInt values

Noctium stores Bool, UInt and foreign curve values at the byte widths that Compact 0.38.0 uses. It also nests the ledger root in the same way from 16 fields. [State layout](../development/state-layout.md) gives the widths, the root rule and the types that were compared.

Replacing the circuits of a deployed Compact contract with Noctium's is not supported.

## Witness execution targets

✓ marks a host that has an execution path in this repository. No host has made a call on a Ledger 10 node, so that is open for each of them. The Compact column covers generated interfaces. An n/a entry refers to a compiler output target.

Swift, Kotlin and C/C++ hosts are paused until after 1.0.

| Host | Noctium execution path | Compact 0.38.0 compiler output |
| --- | --- | --- |
| Rust | ✓ Native witness runtime and client. Optional per-contract Rust wrappers. [Rust witness guide](../development/typed-witnesses.md) | n/a |
| C / C++ | ✓ C ABI and C++ witness execution. [Guide](../development/typed-witness-qualification.md) | n/a |
| Kotlin / Android | ✓ Native library for arm64. [Android guide](../development/android-witness-sdk.md) | n/a |
| Swift / Apple | ✓ Native library for macOS and iOS. [Swift guide](../development/swift-witness-sdk.md) | n/a |
| TypeScript / web | ✓ WASM witness execution and proving. [Web guide](../development/web-witness-sdk.md) | ✓ Generated JavaScript execution and TypeScript witness declarations. [Witness guide](https://docs.midnight.network/guides/private-state-witnesses) |

Noctium's host-neutral witness plan serves these runtimes. The OpenZeppelin timing command emits that plan and generates zero SDK bindings. [Benchmark](../development/oz-compile-performance.md)

## Pinned ZKIR 4 instruction inventory

The table lists the 40 active instructions that Noctium uses. ZKIR 4 has four more, `prepare_verification`, `inner_proof`, `accumulate` and `verify_accumulator`, for circuits that check other proofs. Noctium does not offer them yet. Noctium registers the 40 names through scoped source routes. Each instruction has separate type, semantics and execution requirements. [Pinned ZKIR inventory and scope](zkir-feature-matrix.json)

| Instruction group | Active ZKIR instruction names |
| --- | --- |
| Scalar arithmetic and comparison | `add`, `mul`, `neg`, `inv`, `test_eq`, `less_than` |
| Logic and selection | `not`, `and`, `or`, `xor`, `cond_select` |
| Constraints | `assert`, `constrain_bits`, `constrain_eq`, `constrain_to_boolean` |
| Inputs, outputs and ledger binding | `public_input`, `private_input`, `impact`, `output`, `copy`, `load_constant` |
| Bytes and encoding | `encode`, `to_bytes`, `from_bytes`, `bytes_from_natives`, `bytes_into_natives`, `nth`, `reverse`, `slice`, `concat` |
| Hashes | `transient_hash`, `persistent_hash`, `sha512`, `keccak256`, `hash_to_curve` |
| Curve operations | `jubjub_scalar_from_native`, `ec_mul_generator`, `ec_mul`, `from_coordinates`, `into_coordinates` |

The upstream inventory also records seven deprecated instructions. Noctium targets the active instruction set for new contracts.

`into_bytes32`, `from_bytes32`, `reverse_bytes`, `bytes32_into_low_high`, `bytes32_from_low_high`, `div_mod_power_of_two`, `reconstitute_field`

### Compact backend source audit

For Ledger 10, the lowering pass of Compact 0.38.0 writes ZKIR 4.0 and contains constructors for 33 of the 40 active names. It also writes the four instructions for proof verification and the deprecated `div_mod_power_of_two` and `reconstitute_field`. This count describes the compiler source. Equivalent operations often lower to different instruction sequences. For example, a Compact ledger toggle compiles Boolean negation into `cond_select`. [Compact lowering pass](https://github.com/LFDT-Minokawa/compact/blob/d542da7d7b9ea109ecf73f44eca43e7bdeedcc56/compiler/zkir-passes/reduce-to-zkir.ss) · [Compact JSON printer](https://github.com/LFDT-Minokawa/compact/blob/d542da7d7b9ea109ecf73f44eca43e7bdeedcc56/compiler/zkir-passes/print-zkir.ss)

The printer recognizes `not` and `reverse_bytes` without a constructor in the lowering pass. The compiler has no `and`, `or`, `xor`, `nth`, `reverse` and `load_constant`. These findings describe direct opcode emission. Source-level equivalence needs contracts that exercise the same behavior on both compilers.

The OpenZeppelin ports are one workload. The benchmark pairs entrypoints by name and reports timings and circuit size. The ports use different interfaces and state paths. [OpenZeppelin benchmark and limitations](../development/oz-compile-performance.md)

## Pinned ZKIR 4 type inventory

Noctium uses 15 of the 16 native types in scoped source or lowering paths. It does not offer `Accumulator` yet, the result of a check of another proof. Bool, Byte and Bytes also appear as derived encodings or internal intermediates. [Type and overload evidence](zkir-feature-matrix.json)

| Family | Native types |
| --- | --- |
| Scalars and bytes | `Native`, `Bool`, `Byte`, `Bytes` |
| Jubjub | `JubjubScalar`, `JubjubPoint` |
| Secp256k1 | `Secp256k1Base`, `Secp256k1Scalar`, `Secp256k1Point` |
| Secp256r1 | `Secp256r1Base`, `Secp256r1Scalar`, `Secp256r1Point` |
| Curve25519 | `Curve25519Base`, `Curve25519Scalar`, `Curve25519Point` |
