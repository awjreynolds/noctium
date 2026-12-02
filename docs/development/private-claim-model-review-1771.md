# PrivateClaim model pin review for #1771

The constructor extension changes the exported model hash from
`37c879f94ef5f92a38361d553f80dfffed504b2771261b0e793acce405bf90e8`
to `c2f6ecf48bbde68baaa5ab83626520c1b3e865dfbe99a5b1b46b5f39474ca69f`.
Fresh source compilation on clean main reproduced the old pin. Fresh source
compilation at PR head `90449278b45bfffefce976ae373767dbbfecf5b1`
produced the new hash. The target profile hash stayed
`02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093`.

Parsing both kernel exports and comparing `ConstantInfo` by declaration name
found 10 changed declarations:

```text
Noctium.ConstructorAction
Noctium.ConstructorAction.counterIncrement
Noctium.ConstructorAction.initializeCellFromCounter
Noctium.ConstructorAction.initializeCellFromMapMember
Noctium.ConstructorAction.initializeRecordCell
Noctium.ConstructorAction.insertRecordKeyMap
Noctium.ConstructorAction.insertRecordMap
Noctium.ConstructorAction.insertRecordSet
Noctium.ConstructorAction.pushRecordList
Noctium.ConstructorAction.rec
```

The new export adds `Noctium.ConstructorAction.initializeNestedMap` and
`Noctium.ConstructorAction.insertNestedScalarMap`. It removes no declaration.
These declarations are in the transitive export closure because `Contract`
contains optional constructor metadata. `PrivateClaim` declares no constructor.
The actual `PrivateClaim`, `Noctium.PrivateClaimProofs.claimEntry`, policy
subject, specification, policy, functional theorem, privacy theorem, and both
obligation declarations compare equal as kernel `ConstantInfo`. The old and new
audit results have identical operation, policy, proof roles, axioms,
specification and role records.

Auditing the new model and new proof export with the new hash returned
`source-functional-and-scoped-privacy-checked`, with only `propext`,
`Classical.choice` and `Quot.sound` in the axiom set. Pairing the old pinned
model with the new proof export rejected with
`model_declaration_mismatch: Noctium.ConstructorAction.insertRecordMap`.
The pinned report then passed with both source proof roles checked. Its
PrivateClaim Impact and ZKIR hashes match the clean-main report exactly:
`24dfcc5374cbe947f5418c5f1afb3dbb9a14c7c4a8cdf43b19114c306e8fee1c`
and `8053020c4aad988696b0e22938d14747404646b772e08421d61aa71da779717e`.
The pin update records this reviewed constructor declaration delta. It does not extend the
source proof to native preservation or establish specification approval.

Reproduce the review with `python3 scripts/proofs/check-private-claim-audit.py
--report --output-dir DIR` on the old main revision and the PR head. Compare
`baseline-model.ndjson` from both runs by parsed declaration name and
`ConstantInfo`, then run the same report after the pin update. Export files
stay in ignored scratch and are not committed.
