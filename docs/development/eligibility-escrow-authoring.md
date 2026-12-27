# Authoring the escrow release proof

The [release circuit and ledger operation](../../examples/EligibilityEscrow.lean)
are the executable source. The [author proof](../../proofs/EligibilityEscrowVerification.lean)
attaches functional and privacy proofs to the same typed policy for
`EligibilityEscrow.release`. The policy covers the
four modeled ledger cells and treats Poseidon as the oracle supplied by the
source evaluation context.

The standalone constructor accepts the eligibility tag and locked amount. Credit and payee start at zero. The linked driver supplies the beneficiary and tag to the registry and the registry address and locked amount to the vault. The source theorems assume an entering state. They do not prove deployment or funding.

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

[The bounded source refusal observer](../../proofs/EligibilityEscrowSourceRefusal.lean)
releases one decision bit on every canonical call and includes the payout
only on success. For a fixed public request, entering ledger, and oracle,
its observations differ exactly when the decision changes. In the test
fixture, credentials 8 and 10 both refuse. The source returns a circuit
mismatch for 8 and the oracle's error for 10. Lean proves that publishing
those errors violates the decision-bit policy.

```sh
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Verification Noctium.Verification.SourceEffects
bash scripts/proofs/check-eligibility-escrow-authoring.sh
```

The replay checks both registered proofs for the exact source entrypoint
and rejects reuse under the credential-only progress and all-outcomes
privacy policies. It also checks the refusal observer, the raw source
failure cases, and their proof dependencies.

## Independent source replay

Export the model and both proof roles from fresh author modules. The exporter
first builds the library modules that they import. It writes its temporary
imports under `build/experiments` and removes them on exit.

```sh
python3 scripts/proofs/replay-eligibility-escrow-source-audit.py export \
  build/experiments/eligibility-escrow-exports
```

Obtain the model bytes and expected SHA-256 from a separately reviewed build
under the auditor's control. Use those inputs with the author's
`proofs.ndjson`. The producer's `model.ndjson` is available for byte
comparison during review. See the [model pin procedure](proof-registration.md#independent-model-pin-and-fresh-replay).

```sh
lake build Noctium.Verification.ExportAudit
python3 scripts/proofs/replay-eligibility-escrow-source-audit.py replay \
  --trusted-model-export "$REVIEWED_MODEL_EXPORT" \
  --trusted-model-sha256 "$REVIEWED_MODEL_SHA256" \
  --proof-export build/experiments/eligibility-escrow-exports/proofs.ndjson
```

The fresh kernel checks both roles for `EligibilityEscrow.release`. The
privacy role covers successful source runs with no declared release. The
report retains the exact obligations and their axiom dependencies. Native
preservation, artifact certificates, deployed identity and review of the
native observer remain separate gates.
