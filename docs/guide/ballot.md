# Count two votes

[Run the ballot from a checkout](README.md#run-from-a-source-checkout). The [contract](../../examples/Ballot/Contract.lean) accepts one vote per member before the deadline. From the deadline onward, anyone with both openings may publish the count. Only the first valid tally succeeds.

## Check the deadline

The constructor stores a fixed cutoff in [Unix seconds](testing.md#test-a-deadline). Check the date yourself. A past date within the bounds still deploys. Put the comparison and assertion on separate lines inside the vote entry.

```lean ballot
    read cutoff as deadline
    blockTimeBefore(deadline) as live
    assert live, "expired"
```

The [last second test](../../examples/Ballot/Tests.lean) accepts a vote at 1893455999. At 1893456000 (midnight UTC on 1 January 2030) voting closes. A vote prepared earlier still misses the deadline if the block arrives then.

## Check a two-leaf path

Each leaf is the SHA-256 hash of a voter’s 32-byte secret. In the [test helper](../../examples/Ballot/Tests.lean), `acct 1` is voter 1’s leaf. The deployer hashes exactly 64 raw bytes, left leaf then right, without lengths or separators. Before you vote, check that both leaves are distinct and calculate the root again. The constructor sees only the root.

| Outside the contract | Inside the tally |
| --- | --- |
| `digest (acct 1 ++ acct 2)` | `persistentHash(tuple(left, right))` |

A voter supplies their own leaf and the other leaf, called the sibling. The vote checks both orders against the root. The number after `firstVote` selects the sibling. `firstVote 3` fails with “bad path”. `firstVote 2` succeeds. This public path hides nothing about membership. One vote reveals both leaves.

## Seal and count

Voter 1 votes yes. Voter 2 votes no. Each publishes a commitment, the SHA-256 hash of three 32-byte blocks in order. Use the voter leaf, a fresh salt and the choice (1 for yes or 0 for no, followed by 31 zero bytes). The vote uses `persistentHash(tuple(voter, salt, toBytes(choice, 32)))`. The last conversion keeps the choice at 32 bytes. A plain `UInt 8` would contribute one byte. A bad commitment leaves room to retry.

Use a new random 32-byte secret and an independent random 32-byte salt for every ballot. A guessed secret lets someone vote first in your place. With a weak salt, an observer needs only two hashes per guess to learn the choice before the count. Reusing a secret links ballots. Reusing a salt reveals the next vote to anyone who learned the salt. The vote prover sees the secret, salt and choice. A remote prover has everything needed to vote in your place.

An opening is the choice and salt. The tally prover learns both votes. A guessed second salt fails with “opening B”. With both correct openings, a total of 2 fails with “wrong total”. A successful tally sets the counted flag, even for zero yes votes. Observers see participation, commitments and the count. A count of 1 shows one yes and one no without identifying who voted yes. Each voter deduces the other vote. A unanimous count reveals both choices.

One voter can prevent a result forever. A missing vote stops the tally with `missingKey`. A lost salt or withheld opening also stops the count. Whoever gets the other opening first learns the vote and might then stay silent. The other voter learns nothing in return. There is no reset or second deadline. Avoid this design if anyone gains from no result.

## What the comparison covers

The [comparison tests](../../tests/EffectCallTime.lean) match both `vote` and `tally` to their circuits and ledger plans. They check which choice enters each hash, the order of the bytes and the eight-bit range check. The [whole-call theorem](../../proofs/EffectCallTime.lean) relates each accepted circuit to the typed source under the [model assumptions](../compatibility/whole-call-entries.md#what-a-pass-means), including where the ledger supplies the block time.

The [constructor theorem](../../proofs/CellFirstStates.lean), `ballot`, says what the constructor accepts and stores. Neither theorem guarantees a tally. One voter still has the power to stop the count. These checks use no real ledger, zero-knowledge proof or live block at the deadline.

## More voters

Require distinct leaves across the roster and reject duplicate votes.
Let each voter open separately until a second deadline, then count only those openings.
Mark each voter as counted once.
Use a wider total above 255 voters.

[Next, prove a rule about the faucet](proof.md)
