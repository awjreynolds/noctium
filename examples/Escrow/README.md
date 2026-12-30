# A deadline for 100 credits

Run `.lake/build/bin/noctium test examples/Escrow` from a [built checkout](../README.md#build-and-test-a-project). Replay uses public test secrets, no proof or live ledger.

Deploy with distinct buyer, seller and arbiter hashes and a fixed Unix deadline in seconds, strictly between 1700000000 and 100000000000. Deployment accepts past dates. Sellers should check `deadline` before delivery.

Before the deadline the buyer or arbiter releases all 100 credits to the seller. From the deadline only the buyer gets a refund. Only one settlement succeeds. No funds move. Credits are unspendable.

The proof fixes whether block time precedes the deadline. The ledger checks again using the inclusion block’s whole second, set by the producer, with no tolerance. Send releases early.

Release hides which caller acted. Refund identifies the buyer. Reused hashes link escrows. Choose fresh random 32-byte secrets each time.
