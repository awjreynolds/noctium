# Warn when a fresh deployment leaves a read cell at its default

Run the check after contract validation and disclosure checks, before registering the contract. At this point Lean has expanded helpers and macros and knows every entrypoint. Report each root cell once, including record cells. Ignore map elements, counters, unread cells and reads with a potential writer anywhere in the contract. Ordinary initializers, ordered record initializers, membership results and counter snapshots all count.

> warning: contract 'MissingConfig' reads cell 'route', but no constructor initializes it and no entrypoint writes it. Fresh deployments keep the default value.

Use a warning. A migration receives prior state, and several tests deliberately inspect defaults or start from a supplied state. A fresh counter needs no initializer. For an intentionally fixed scalar, write an explicit initializer such as `constructor() where initialize amount := 0 end` to document the choice. Existing errors take priority.

This check asks whether a writer exists. A guarded write counts even when the guard never holds. A write which only clears funds also counts. The escrow regression tests therefore check nonzero constructor inputs separately.

## Audit of the batch base

The original examples would warn for TokenMinter.route, PaymentCaller.route, EligibilityRegistry.eligibleBeneficiary, EligibilityRegistry.eligibilityTag, EscrowVault.registry and EligibilityEscrow.eligibilityTag. No other example or project template matched. The calls guide initializes its registry. The Settings guide fixture omitted fee.

Other repaired reads are ProtectedCallee.permitted and enforce, PairInterfaceCaller.route, TypedCaller.adminCommitment, acceptedCredential in both IndependentCaller and IndependentCallee, EffectCallLedger.chair, EffectCallReads.latest and reserve, Booth.quota and Voucher.voucherTag in both exercise versions, Quota.left and Voucher.remaining in the starters, and LooseQuota.left. Two exercise solutions also need initial amounts despite having writes.

## Warnings after the repairs

The following fixtures still read defaults, supplied test states or migrated values. The Booth starter leaves the sale update to the learner. The dedicated MissingConfig regression captures its warning.

| Contract | Cells |
| --- | --- |
| ArithmeticContract | value |
| Badge | count, flags, label, level, owner |
| Booth (exercise starter) | sold |
| ByteTotal | sum |
| ConstraintLimits | stored0, stored1000, stored248, stored254, stored8, storedBool, storedBytes, storedScalar |
| DefaultInitialization | amount, flag |
| DirectSet | pot |
| ImplicitDefaults | amount, enabled |
| InitializeOtherAfterRead | total |
| Issue43EffectBlocks | left, right |
| Issue66MixedState | untouched |
| KnownColors | accepted |
| Limited | left, limit |
| MacroSet | pot |
| Mapped | left |
| MixedGuardedScalarCandidateFrame | nonce |
| OrderedState | untouched |
| PrivateInitialization | flag |
| ReadBack | left |
| RefusalMessages | total |
| ShippedApplicabilityTests.CounterTree | totalSupply |
| ShippedApplicabilityTests.SupplyOnly | totalSupply |
| SkippedOpaqueReads | title |
| Split | label |
| StoredDesk | stored, storedOffice |
| TwoCalls | left, right |
| UInt128BoundProbe | totalSupply |
| UInt128LedgerReadBoundFixture | totalSupply |
| UnusedCallerDesk | stored, storedOffice |
| Wide | c0, c15 |
