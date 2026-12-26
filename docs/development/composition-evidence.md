# Cross-contract evidence for issue 105

## What Lean proves

[Certified mint pairs](mint-proof.md#independent-operation-guarantees)
require separate caller and callee refinements. One accepted pair increments
the caller once and adds the same amount to supply and recipient credit under
the stated entering-state and curve assumptions. The same claim admits
different encrypted successors. The coordinator still compares shared private
arguments.

[Escrow](eligibility-escrow.md#atomic-pair-evidence) applies the shared
atomic rule to a vault and a registry. A fresh accepted pair installs both
successors and consumes its intent ID. A mismatched child, a late registry
failure or a spent ID leaves both ledgers and the spent list unchanged.
The theorem assumes the host authenticates the pair and orders decisions
against a single snapshot.

The [ticket pair](ticket-pair-evidence.md#the-theorem) joins two certificates
written against shared terms only. Every committed sale keeps tickets sold plus
tickets left constant, or its two calls are a hash collision.

## What the development ledger showed

The [ticket pair receipt](ticket-pair-evidence.md#the-receipt) records one
accepted intent that changes both contracts of the certified pair. It also
records seven refused transactions, among them a mismatched callee, an operation
without the certificate and a reversed call order. The ledger accepts two other
intents that change the sum, because no certificate covers them.

The [funded mint](confidential-token.md#funded-cross-contract-mint-on-localnet)
used separate owner processes with synthetic inputs. The owners supplied
public offers and detached proofs for a single ordered intent.
The [mint offer](observer-policy.md#linked-native-mint-observations)
exposes memo and epoch presence to its recipient before settlement.
The committed chain view alone does not describe this disclosure.

The [escrow audit](eligibility-escrow-funded-audit.md) records two separate
runs. At revision bd1a92cc both owners compared their entering snapshots
with deployment digests. An independent audit checked the installed keys,
both proofs, all 127 public statement fields and both finalized states.
Post-payment retries failed locally before submission. The saved receipt
digests support offline comparison. Rechecking proof bytes requires a live
replay with the original public bundle or a fresh run.

## What still needs independent evidence

The [mint review](../../scripts/proofs/MintReviewBytes.lean) uses fixture
authorities. An independent builder must authenticate build provenance and
the exact installed pair. The Lean results assume the execution refinements,
native proof verification and ledger atomicity. Separate processes alone
do not establish independent authorship or review. These records provide
development evidence only.
