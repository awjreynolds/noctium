# Ledger read bounds in Lean

No release uses this optimization. Noctium emits the strict relation.
The research replay compares two decoded relations in Lean. Only the
strict relation comes from the compiler.

Run `bash scripts/proofs/replay-ledger-read-transcript.sh`. The
[transcript theorems](../../proofs/LedgerReadTranscript.lean) cover a
UInt128 cell and a fixed-byte record Map lookup. For a given assignment,
the two relations agree on satisfaction with the same streams, public
groups and returns if the authenticated read supplies the exact indexed
Popeq group. Its header, byte widths, order and little-endian chunk
values matter. The result assumes authentication and partitioning.

The [cell check](../../tests/UInt128LedgerReadBoundArtifacts.lean) binds
the strict plan and relation to the probe and checks the one removed
range instruction in the research relation. The [record check](../../scripts/proofs/LedgerReadTranscript.lean)
binds the strict lookup and plan to the fixture, checks group 8 and
three chunks, and rejects a manifest carrying a read-bound assumption.
The replay provides no optimized release artifact, cost measurement,
verifier key, ledger acceptance or finality evidence.
