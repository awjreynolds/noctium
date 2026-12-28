# Compact regression evidence audit

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](pending-evidence.json) names each one.

The [reviewed index](compact-regression-evidence-v1.json) maps 71 verified
rows and 198 required evidence entries at the
[#1549 baseline](https://github.com/awjreynolds/noctium/tree/f98cc06368d29302d96392290c7b9f4f97e32820).
The counts are 60 SEM, 61 ZK, 25 LEDGER, 43 ABI and 9 HOST. The baseline
verified rows have no required PROVENANCE entry.

"Verified" is the word that the register used at that commit. The Compact side of these rows is mostly its
generated JavaScript, compiled without keys. The current register says
[how far each row was compared](compact-parity.md#what-the-register-says-about-each-row).

Each group names the observed scope and identifies a test assertion,
reproduction command or retained receipt field for each evidence kind.
For shared fixtures, the index lists the rows exercised by that scope.
The checker reads the register and evidence at the pinned Git commit,
requires every kind for each row, and resolves source line references.
For host Merkle reads, the Rust test passes the same request, plan and
snapshot to the C++ runner. The documented command enables that runner.

```sh
python3 scripts/check-compact-capability-register.py
python3 scripts/check-compact-regression-evidence.py --checklist
python3 tests/test_compact_regression_evidence.py
```

The accepted control is `C-ADT-KERNEL-SELF`. The Compact fixture checks two
addresses and both guard outcomes. The native fixture checks those cases
and rejects replay under a different address and a changed result. The
retained Ledger receipt binds the active result to the deployed target
and verifies inactive state preservation. The three links establish
SEM, ZK and LEDGER without requiring evidence-kind tokens in the row.
[Control reproduction and receipt](../development/native-contract.md#read-the-current-contract-address)

The audit rejects a missing LEDGER link and a valid block-time receipt
substituted for the address receipt. It also rejects a field marker
absent from the pinned address receipt.

The strict block-time ledger receipt covers inactive and extreme cutoffs.
The native checker covers equality with an explicit clock. Finalized
equality and witness current-state binding need
additional evidence if the parity scope expands to those boundaries.
[Recorded ledger scope](../development/native-block-time-localnet-receipt.json) ·
[Block-time qualification](https://github.com/awjreynolds/noctium/issues/875) ·
[Parity follow-up](https://github.com/awjreynolds/noctium/issues/1549)
