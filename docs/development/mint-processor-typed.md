# Mint typed processor segment

`proofs/ConfidentialTokenMintProcessorTyped.lean` executes the current mint rows
87–90. The checked `CreditLayout` and `SeedLayout` identify those rows in the
317-row decoded program. They convert the amount to a Jubjub scalar, multiply
the generator, hash the epoch, and split the 32-byte digest into two native
fields.

The interpreter starts with only the amount and epoch fields. It computes each
output into a write-once typed lane. Missing inputs, occupied outputs, failing
or invalid curve and hash results, and malformed digest lengths or bytes reject.
For any successful run, `runFour_sound` derives the four `NativeMeaning.Holds`
clauses from those computed values. `runFour_complete` gives the converse when
the two oracles return valid results. A distinct-limb control rejects a swapped
Bytes32 field order.

Replay with `lake env lean proofs/ConfidentialTokenMintProcessorTyped.lean`
after compiling its imported scalar module. The proof covers this four-row
segment and explicit oracles. It does not establish the full mint processor,
Rust implementation equivalence, or ledger settlement. The 377-row historical
fixture is not a premise.
