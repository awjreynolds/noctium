# Authoring the escrow release proof

The [release circuit and ledger operation](../../examples/EligibilityEscrow.lean)
are the executable source. The [author proof](../../proofs/EligibilityEscrowVerification.lean)
attaches functional and privacy proofs to the same typed policy for
`EligibilityEscrow.release`. The policy covers the
four modeled ledger cells and treats Poseidon as the oracle supplied by the
source evaluation context.

Admit all canonical arguments in `precondition`. Put the grant rules in
`enabled` and `postcondition`. For the progress proof, the oracle must
return the registered tag, locked funding must be positive, and prior
credit must be zero. For the preservation proof, derive those conditions
from a successful source run. Reuse `release_iff` in both directions.
The beneficiary receives the full credit, the sum of locked funds and
credit stays constant, and every subsequent canonical release fails.
The initial-state witness uses 42 units and a deterministic test oracle.

Try dropping the funding and prior-credit checks from `enabled`. The
resulting policy admits a matching credential after the payout. Lean proves
that the policy's progress requirement fails on the reachable state with
zero locked and 42 credited. Use `credential_only_progress_rejected` to
see why reusing the valid functional proof for this different policy fails.

The privacy proof compares named public outputs and the full public ledger
after successful requests. Public equivalence fixes the beneficiary, tag,
starting state and evaluation context. The proof compares different private
credentials without imposing equality on them or permitting additional
release. It derives the full public outcome from the same source success
criterion as the functional proof.

The checked example keeps beneficiary 7, tag 33 and 42 locked units fixed.
A test oracle accepts credentials 9 and 11. Both requests credit 42 units to
payee 7. Credential 8 has the same public inputs and admissible starting
state, but returns a circuit failure. Lean uses this observable refusal to
reject an all-outcomes policy with the original admissibility predicate. A
separate control changes the public beneficiary to 8 and adjusts the
credential to satisfy the test oracle. The ledger records payee 8. The two
accepted private credentials use a test double with a deliberate alias,
which supplies a witness pair without asserting a collision in Poseidon.

```sh
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Verification Noctium.Verification.SourceEffects
bash scripts/proofs/check-eligibility-escrow-authoring.sh
```

The replay checks both registered proofs for the exact source entrypoint
and rejects reuse under the credential-only progress and all-outcomes
privacy policies. The exercise provides local source evidence. Native
execution and its observable effects, model pin review and deployment
verification fall outside this exercise.
