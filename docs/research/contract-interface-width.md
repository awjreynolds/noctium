# Contract interface width at the pinned Compact boundary

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Issue #1795 asks whether a contract with extra named circuits satisfies a narrower interface, and whether a value typed as one named interface converts to another. These are separate checks. The pinned Compact 0.36.1 compiler accepts the first and rejects the second when the interface names differ. Noctium has the same observed boundary in its typed source checks.

## Sources and observed behavior

The [Compact reference at `7fa3a117c`, lines 883 to 903](https://github.com/LFDT-Minokawa/compact/blob/7fa3a117c5e7efe9d2c51da04263e5f0b3509144/doc/compact-reference.mdx#L883-L903) describes contract type `B` as a subtype of `A` when `B` declares a superset of `A`'s circuits. Its examples say subtypes are accepted for circuit arguments and typed `const` bindings. The [pinned compiler design, lines 1332 to 1338](https://github.com/LFDT-Minokawa/compact/blob/7fa3a117c5e7efe9d2c51da04263e5f0b3509144/compiler.md#L1332-L1338) adds a same-name requirement and requires equivalent purity, argument types and result types for corresponding circuits. The executable compiler follows the narrower rule for two differently named interfaces in the probes below. This is a documentation and executable behavior mismatch, not evidence of an accepted cross-name conversion.

Noctium's [`noctium_implements` check](../../Noctium/Frontend/Core/Commands.lean#L94) visits each required interface entry and matches its ABI shape and nominal argument/result identities. Extra entries do not cause rejection. A `ContractRef` has a Bytes32 wire type plus a separate named interface identity in [`CircuitSourceType`](../../Noctium/Frontend/Core/Expression/Shared.lean#L198). [`checkedSourceValue`](../../Noctium/Frontend/Core/Expressions.lean#L249) requires the source and target interface names to match. The [existing typed reference fixture](../../tests/TypedContractReference.lean) checks direct and grouped reference identity, argument/result mismatches and typed call commitments.

The tracked [Compact fixture](../../tests/compact/ContractInterfaceWidth.compact), [Lean fixture](../../tests/ContractInterfaceWidth.lean) and [runner](../../tests/compact/contract-interface-width.mjs) cover the aligned `update(UInt8): UInt8` case and nine generated mutations. The runner prints the command and diagnostic of each mutation. It passed with `compactc` `0.38.0 (d542da7d7 2026-12-18)`:

Replace the two placeholders with local paths to the pinned compiler and runtime.

```sh
lake env lean tests/ContractInterfaceWidth.lean
node tests/compact/contract-interface-width.mjs \
  COMPACTC_0_38_0 COMPACT_RUNTIME_0_23_0
```

The accepted source declares `contract NarrowWidth { circuit update(amount: Uint<8>): Uint<8>; }`, then `contract implements NarrowWidth`, `export circuit update` with the matching signature, and an extra `export pure circuit extra`. The compiler exited 0. In `contract-info.json`, `contracts` lists `NarrowWidth` with only `update(Uint maxval 255): Uint maxval 255`. The exported circuit list contains `update`, `extra` and `forward`. The `forward` target argument retains the `NarrowWidth` name and its one method. Noctium's emitted manifest lists `update` and `extra` on `WidthImplementation` and `forward` on `NarrowWidthBridge`. The extra circuit did not erase or rename `update`.

Changed argument type `Uint<16>` failed with `the type of its first argument is Uint<16> rather than Uint<8>`. Zero arguments failed with `it takes 0 arguments rather than 1`. Changed result type failed with `its return type is Uint<16> rather than Uint<8>`. Marking the implementation of `update` pure failed because a circuit declared in a contract type requires a proof.

These runs used `--skip-zk`. They establish source admission and emitted interface metadata, not proof generation or ledger acceptance.

## Proof eligibility

[Compact 0.38 requires a proof for each interface method](https://github.com/LFDT-Minokawa/compact/blob/d542da7d7b9ea109ecf73f44eca43e7bdeedcc56/doc/compact-reference.mdx#L749-L751). Compact exposes the constant `extra` as an application function. Only `update` belongs to its narrow interface.

Noctium also registers the wider interface, which requires both methods. Each contract entry carries a circuit. The helper purity flag restricts effects and has no role in interface registration. The Lean check `interface_methods_have_proof_circuits` looks up both methods by name, lowers each to ZKIR and checks the compiler's key-generation restrictions. This check generates no keys or proofs.

If C-TOOL-PURE-CIRCUITS introduces proof-free application functions, keep them out of interface implementations and add a rejection test alongside the feature.

For the value conversion probe, the source declared separate `NarrowWidth` and `WideWidth` contract types, with `WideWidth` carrying the matching `update` plus `extra`. `const narrowed: NarrowWidth = value` failed with `mismatch between actual type contract WideWidth<update..., extra...> and declared type contract NarrowWidth<update...> of const binding`. Passing a `WideWidth` value to `forward(target: NarrowWidth, ...)` failed with `no compatible function named forward` and printed both named contract types. These probes did not emit executable output.

## Proposed decision CI-WIDTH-01

Recommendation: keep named `ContractRef` identity exact at assignment and typed call boundaries. Treat a concrete contract with extra entries satisfying its declared narrow interface as supported, because both compilers accept the bounded case. Record the broader reference sentence as an unqualified documentation claim until the pinned compiler accepts an explicit cross-name conversion. This decision is proposed. No maintainer acceptance is recorded.

The alternative is to add structural conversion between differently named `ContractRef` types. That would extend Noctium beyond the pinned executable behavior. If approved, the smallest implementation would inspect the source interface's named methods at typed value binding and typed call argument checking, require the destination methods as an exact ABI-compatible subset, and retain the destination interface identity in the resulting binding and call commitment. Extra source methods would be ignored for the narrowed value. The implementation must preserve distinct nominal UInt and Field identities, grouped argument/result labels and ordering, method purity/proof eligibility, and the selected target's metadata. It should not change `noctium_implements`, because that command already checks required entries and accepts extras.

This alternative assumes a value admitted as `ContractRef Wide` already has a trusted binding to a contract implementing `Wide`. The current source comparison does not establish that runtime property. If the binding is not enforced, a separate admission check is needed before any narrowing rule is safe to use for a native call.

The acceptance and rejection set for that alternative is: allow one `Wide` to `Narrow` binding and a call through `Narrow`; reject a missing method, changed argument or result type, changed arity, proof/purity mismatch, swapped grouped labels or order, and an unrelated nominal interface with coincidentally equal Bytes32 wire data. Check the emitted named interface and call commitment before native execution. Keep broad aggregate covariance and automatic conversion through unrelated expression forms outside this slice.

The maintainer decision is whether Noctium should follow the pinned executable compiler's nominal reference boundary (recommended) or implement the broader reference rule for differently named interfaces. Approval of the second choice is required before editing the typed reference boundary. No decision about generic contract subtyping follows from the bounded implementation check alone.
