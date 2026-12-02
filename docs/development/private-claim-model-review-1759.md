# PrivateClaim model review for #1759

A fresh clean-main export at `adb851b944823c05793180d20cde3f7550419fc1`,
after #1827 and before #1844 merged, reproduced model SHA-256
`c2f6ecf48bbde68baaa5ab83626520c1b3e865dfbe99a5b1b46b5f39474ca69f`.
The #1844 source head `3e875dab81f05b37388f18ba31deb7798aff2825`
merged into main at `8ed2731725afde3dacbe2f4a69c51197c91b4e08`.
The merged source reproduced the checked-in combined model SHA-256
`0e204838197cef8d44226f039c545b960175b778b51b867ab914c40531cb91ce`.
Both exports contain 6,813 declaration names. No name was added or removed.
The target profile stayed
`02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093`.

The direct #1759 schema change adds a fixed recipient-kind `Bool` argument to
`Noctium.Effect.sendShieldedFromMap`. Parsed kernel `ConstantInfo` records were
compared by resolved declaration name and structural expression record against
the current-main baseline, which already includes #1827's constructor change.
Exactly 100 model names changed: 78 in the `Effect` inductive group, 13
evaluator names, and 9 disclosure names. No `ConstructorAction` declaration
changed in this comparison. Group members are listed below. The shared
inductive export records its constructors and recursors together, so this
list does not imply each other Effect operation changed behavior.

## Effect group (78)

```text
Noctium.Effect
Noctium.Effect.readCell
Noctium.Effect.readMap
Noctium.Effect.readMember
Noctium.Effect.readContractAddress
Noctium.Effect.require
Noctium.Effect.writeCell
Noctium.Effect.writeMap
Noctium.Effect.requireAbsent
Noctium.Effect.claimContractCall
Noctium.Effect.claimShielded
Noctium.Effect.mintShielded
Noctium.Effect.receiveShieldedToMap
Noctium.Effect.insertShieldedCoinSet
Noctium.Effect.insertShieldedCoinSetTo
Noctium.Effect.insertShieldedCoinMap
Noctium.Effect.writeShieldedCoinCell
Noctium.Effect.writeShieldedCoinCellTo
Noctium.Effect.pushFrontCoin
Noctium.Effect.pushFrontCoinTo
Noctium.Effect.spendShieldedFromMap
Noctium.Effect.mergeShieldedFromMap
Noctium.Effect.sendShieldedFromMap
Noctium.Effect.relayShieldedImmediate
Noctium.Effect.mintUnshielded
Noctium.Effect.incUnshieldedInputs
Noctium.Effect.incUnshieldedOutputs
Noctium.Effect.claimUnshieldedCoinSpend
Noctium.Effect.requireContractCaller
Noctium.Effect.checkpoint
Noctium.Effect.readCaller
Noctium.Effect.readTokenBalance
Noctium.Effect.blockTimeCompare
Noctium.Effect.emitEvent
Noctium.Effect.readPath
Noctium.Effect.memberPath
Noctium.Effect.memberRecordSet
Noctium.Effect.readRecordMap
Noctium.Effect.readRecordMapComposite
Noctium.Effect.memberRecordMap
Noctium.Effect.writeRecordMap
Noctium.Effect.writeRecordMapComposite
Noctium.Effect.removeRecordMap
Noctium.Effect.mapIsEmpty
Noctium.Effect.mapSize
Noctium.Effect.counterRead
Noctium.Effect.counterLessThan
Noctium.Effect.counterAdjust
Noctium.Effect.counterReset
Noctium.Effect.insertPath
Noctium.Effect.writePath
Noctium.Effect.readCompositePath
Noctium.Effect.writeCompositePath
Noctium.Effect.listLength
Noctium.Effect.listHead
Noctium.Effect.listPushFront
Noctium.Effect.listPopFront
Noctium.Effect.listReset
Noctium.Effect.merkleTreeIsFull
Noctium.Effect.merkleTreeCheckRoot
Noctium.Effect.merkleTreeInsertHash
Noctium.Effect.merkleTreeInsertHashIndex
Noctium.Effect.merkleTreeReset
Noctium.Effect.merkleTreeResetHistory
Noctium.Effect.merkleTreeIsFullAt
Noctium.Effect.merkleTreeCheckRootAt
Noctium.Effect.merkleTreeInsertHashAt
Noctium.Effect.merkleTreeInsertHashIndexAt
Noctium.Effect.merkleTreeResetAt
Noctium.Effect.merkleTreeResetHistoryAt
Noctium.Effect.emptyMapPath
Noctium.Effect.setInsert
Noctium.Effect.setInsertRecord
Noctium.Effect.removeRecordSet
Noctium.Effect.removePath
Noctium.Effect.rec
Noctium.Effect.casesOn
Noctium.Effect.ctorIdx
```

## Evaluator (13)

```text
Noctium.runEffectWithEnv.match_9
Noctium.runEffectWithEnv.match_3
Noctium.runEffectWithEnv.match_5
Noctium.runEffectWithEnv.match_7
Noctium.runEffectWithEnv
Noctium.runEffectsWithGuardsAndEnv.match_11
Noctium.runEffectsWithGuardsAndEnv.match_6
Noctium.runEffectsWithGuardsAndEnv._sparseCasesOn_8
Noctium.runEffectsWithGuardsAndEnv.match_8
Noctium.runEffectsWithGuardsAndEnv.match_13
Noctium.runEffectsWithGuardsAndEnv._sparseCasesOn_1
Noctium.runEffectsWithGuardsAndEnv.match_1
Noctium.runEffectsWithGuardsAndEnv
```

## Disclosure (9)

```text
Noctium.Disclosure.entrypoint.match_10
Noctium.Disclosure.LedgerOperand
Noctium.Disclosure.LedgerOperand.selector
Noctium.Disclosure.LedgerOperand.path
Noctium.Disclosure.LedgerOperand.payload
Noctium.Disclosure.LedgerOperand.rec
Noctium.Disclosure.describeEffect.match_3
Noctium.Disclosure.describeEffect
Noctium.Disclosure.LedgerOperand.casesOn
```

The proof export has the same 100 changed model names and eight additional
changed helper proof declarations:

```text
Noctium.PrivateClaimProofs.effects_accept_unspent
Noctium.PrivateClaimProofs.effects_reject_recorded
Noctium.PrivateClaimProofs.runEffectsWithGuardsAndEnv_all_none
Noctium.PrivateClaimProofs.wrong_campaign_effects_rejected
Noctium.PrivateClaimProofs.wrong_root_effects_rejected
Noctium.PrivateClaimVerification.effects_reject_existing
Noctium.runEffectWithEnv.eq_32
Noctium.runEffectWithEnv.eq_33
```

`PrivateClaim`, `Noctium.PrivateClaimProofs.claimEntry`, the policy subject,
specification, `Noctium.PrivateClaimVerification.policy`,
`Noctium.Verification.FunctionalObligation`,
`Noctium.Verification.PrivacyObligation`, and the functional and privacy theorem
records compare equal. The accepted audit results have equal operation, policy,
role records, axioms, source coverage and specification. The exact
`PrivateClaim.claim` Impact and ZKIR hashes also match main:
`24dfcc5374cbe947f5418c5f1afb3dbb9a14c7c4a8cdf43b19114c306e8fee1c`
and `8053020c4aad988696b0e22938d14747404646b772e08421d61aa71da779717e`.

Auditing the merged model and proof export under the combined
`0e204838` hash returned `source-functional-and-scoped-privacy-checked`.
Both proof roles checked. The axiom set remained `propext`,
`Classical.choice`, and `Quot.sound`. Pairing the pre-merge main model with the new
proof export rejected at `model_declaration_mismatch: Noctium.Effect.rec`.
The full `python3 scripts/proofs/check-private-claim-audit.py --report`
passed on merged main with the checked-in combined pin.
The new proof export SHA-256 is
`09b7f2a3d58675b7221eaefa0c978407a25e884a697c7eb92c45fc9cad67b778`.
The report has `compiledContractVerified: false` and adds no native
preservation claim.

#1827's `ConstructorAction` declarations form the pre-merge baseline. The
combined pin includes both merged changes. Fresh exports stayed in ignored
scratch and are not committed.
