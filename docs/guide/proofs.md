# Prove a property of one operation

`noctium proof` connects a Lean theorem to one entrypoint. `scaffold` prints
the exact statement to prove. `check` confirms that a finished theorem has that
statement and uses only permitted axioms.

To write a proof for a contract of your own, start with
[the first proof page](first-proof.md). This page is the command reference and
uses the [private claim](../../examples/PrivateClaim.lean) and its
[verification module](../../proofs/PrivateClaimVerification.lean). The commands
on this page were run on macOS. The
[proof workbench test](../../tests/proof-workbench.sh) covers the same
commands and their rejections.

## State the policy

A proof needs a policy written in Lean. It has three parts:

- a `Specification` with the initial state, invariant, precondition, enabled
  condition and postcondition;
- a `Subject` naming the contract, the entrypoint and the specification;
- an `AuditPolicy` with the guarantee text and, for privacy, the public
  observations and permitted releases.

The compiler cannot tell whether the policy states what the business needs. A
person has to review that. [Proof registration](../development/proof-registration.md)
defines each field. The [first proof page](first-proof.md#write-the-specification-policy-and-proof)
shows a complete one.

## Build the modules

`lake build` does not build the verification library, so request it. The proof
commands load compiled modules, which this example keeps in a build directory.

```sh
lake build
lake build Noctium.Verification Noctium.Claim
work=build/proof-guide
mkdir -p "$work/examples" "$work/proofs"
export LEAN_PATH="$PWD/$work:$(lake env printenv LEAN_PATH)"
for module in examples/PrivateClaim proofs/PrivateClaim proofs/PrivateClaimVerification; do
  lean -o "$work/$module.olean" "$module.lean"
done
```

For your own contract, list its file first, then each proof file after the
files it imports.

## Print the obligation

```sh
.lake/build/bin/noctium proof scaffold proofs.PrivateClaimVerification \
  PrivateClaim.claim Noctium.PrivateClaimVerification.policy functional
```

The arguments are the module, the operation, the policy and the role. The role
is `functional` or `privacy`. The output is a Lean file with the import, the
source position of the entrypoint, a theorem of the required type and a
registration line. Its proof has unfilled `?_` goals.

## Check the finished proof

```sh
.lake/build/bin/noctium proof check proofs.PrivateClaimVerification \
  PrivateClaim.claim Noctium.PrivateClaimVerification.policy functional \
  Noctium.PrivateClaimVerification.functional
```

It exits 0 and starts with
`Checked source functional proof Noctium.PrivateClaimVerification.functional`.
The report names the operation and prints the full proposition. It ends with:

```text
External model pin and export replay required for release.
```

The functional role covers accepted source runs. The privacy role compares two
successful runs under the policy's observer. Proof bytes, timing, host logs and
network traffic are outside that observer.

## When a check fails

| Message | Cause and fix |
| --- | --- |
| `unknown module prefix 'proofs'` | The compiled module is not on `LEAN_PATH`. Repeat [the build step](#build-the-modules) |
| `Noctium/Verification.olean` is missing | Run `lake build Noctium.Verification` |
| `proof_scaffold_operation_missing: PrivateClaim.nope` | The contract has no such entrypoint |
| ``Unknown constant `Nope.policy` `` | Use the policy's full name |
| `proof role must be functional or privacy` | Correct the fourth argument |
| `unknown_proof: Nope.x` | Use the theorem's full name |
| `wrong_obligation: …` | The theorem proves something else. Compare the two printed propositions |
| `forbidden_axiom` | Remove `sorry`, custom axioms or native computation from the proof |

## What a checked proof covers

A passing check covers the Lean source semantics. It does not show that the
compiled circuit agrees with the source, and it does not generate a
zero-knowledge proof. Those need separate evidence:

- **Source to circuit.** `PrivateClaim`, `BoundedScalars`, `GuardedWitness` and
  some [confidential token operations](../development/confidential-token.md)
  have their own correspondence theorems, each with stated assumptions. A new
  contract starts with none. See
  [the assurance boundaries](../designs/architecture.md#assurance-boundaries).
- **Release audit.** An independent model pin and a fresh-kernel replay are
  described in [proof registration](../development/proof-registration.md).
- **Offline review.** One [command](../review/runbook.md#6-review-one-operation-from-a-bundle)
  prints each theorem of an operation with its assumptions, artifact digests and
  deployment record.
- **Deployed identity.** The
  [deployment audit](../development/private-claim-deployment-audit.md) joins
  one claim's proofs, keys and local receipts.
