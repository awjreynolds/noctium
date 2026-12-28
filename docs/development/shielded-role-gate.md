# Shielded role authorization

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

The [Lean port](../../examples/openzeppelin/ShieldedRoleGate.lean) implements one protected action from OpenZeppelin's pinned ShieldedAccessControl. It derives an account ID and role commitment, binds a depth-20 Merkle path to the commitment, checks the ledger root and revocation set, then increments `protectedActions`. The caller supplies a typed path through the native witness session. [Pinned OpenZeppelin source](https://github.com/OpenZeppelin/compact-contracts/blob/f85f1a23685c6bbedfc8c2589ae3aa128aff7c46/contracts/src/access/ShieldedAccessControl.compact)

The private inputs are the secret and the path. Lean requires an explicit disclosure for the path direction when used to select the order of the hash inputs. The ledger receives the candidate root and nullifier for its checks. The entrypoint returns no value. Compact's source applies `disclose(path)` to the aggregate. The scoped comparison checks accepted state and rejected inputs in each runtime.

The Compact 0.38.0 comparator and Noctium's native witness and relation checker both accept the enrolled role at index 1 and advance the counter from zero to one. They reject a valid path for another leaf, a changed sibling that computes a different root, and a revoked role. These checks use in-memory ledger state and cover the authorization action. Grant administration, key generation, funded execution and a proof of non-disclosure remain open.

The compiler keeps mirrored conditional hashes compact in the symbolic checker and preserves the original instruction, input and depth budgets. The checker requires the same condition and exactly swapped arms. It also recognizes reconstruction from the low and high chunks of the same Bytes32 value. These changes preserve value comparisons and leave the original bounds in force.

CI compiles the default ledger and witness artifacts and rejects a protectedAction Impact plan larger than 2 MiB. The previous size reduction and byte equality figures required a separate build and have no current paired check. [Impact artifact sharing](https://github.com/awjreynolds/noctium/issues/203)

Run the Compact oracle with the pinned compiler and runtime. Compile the Lean fixture, then point the focused native test at those artifacts.

```sh
node tests/compact/shielded-role-gate.mjs "$compactc" "$compact_runtime"
lake exe noctium compile examples/openzeppelin/ShieldedRoleGate.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output build/experiments/role-gate
NOCTIUM_SHIELDED_ROLE_GATE_DIR="$PWD/build/experiments/role-gate" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked --test shielded_role_gate -- --ignored
```
