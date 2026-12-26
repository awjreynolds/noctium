# Generic ledger state checker fixture

These plans and relations come from `tests/Issue66GenericState.lean` and
`tests/Issue66OutputBinding.lean`. The sources cover Native, Bool and UInt 5 cells,
an untouched cell, two typed maps and a computed output used by a ledger write.

`python3 scripts/replay-native-220.py committed` compares them with fresh compiler output, and
`--update` writes the new output.

The checks cover native preparation, exact successor values, UInt constraints
and rejection of altered slots, map keys, values, operation order, read values
and absence guards. The output fixture also rejects changes to its public input
and later read binding. The tests do not generate proofs or submit ledger
transactions.
