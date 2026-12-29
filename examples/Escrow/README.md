# A deadline for 100 credits

Run `.lake/build/bin/noctium test examples/Escrow` from a [built checkout](../README.md#build-and-test-a-project).

The buyer, seller and arbiter supply three distinct account hashes at deployment. The contract starts with 100 internal credits. Before Unix second 100 the buyer or arbiter releases all 100 to the seller. From second 100 only the buyer gets a refund. Both paths empty the same lock. No caller chooses an amount or recipient.

The last eligible release second is 99. A test uses `warp 99` to choose a block time. On Midnight the proof sets a bound, and the ledger checks the block time against the bound. A release prepared at 99 misses the deadline if included at 100. A refund is eligible at 100. Neither operation runs automatically.

These tests use public, repeated bytes as secrets. No wallet funds move. The hashes, amount and credited account are public. The tests exercise offline circuit replay without a proof or live ledger.
