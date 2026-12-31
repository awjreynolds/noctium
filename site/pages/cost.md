# Circuit size and proving cost

Run `noctium cost build/token-guide` after compiling the [Faucet example](../../docs/guide/testing.md). For your own contract, use its output directory. Find the entry you plan to call. The row count measures circuit work. The exponent `k` selects a proving domain with 2^k rows. A step from 9 to 10 doubles the domain, even for a small increase in work. The prover needs room for overhead too. Read k from the command.

To catch growth, add `--save sizes.json` once with a new filename. After your next compile, use `--baseline sizes.json` instead. A single extra row fails the comparison even when k stays the same. A new or missing entry also fails. These limits come from your saved file. In the untouched starter project, `Faucet.reprice` uses 56 rows at k 9. The guide replaces that entry with `Token.claim`. One local run reported 124 rows at k 9 for it. For the starter, lowering one saved value at a time produced `Faucet.reprice rows exceed baseline 55` and `Faucet.reprice k exceeds baseline 8`.

## Six offline calls

These measurements use Ledger 10.1.0.0-rc.2 and ZKIR 4.0.0-rc.2. All sizes are in bytes. The plus sign separates the two circuits in one intent, EscrowVault.release followed by EligibilityRegistry.authorize.

| Entry | Rows | k | ZKIR | Proof | PK | VK | State |
|---|---|---|---|---|---|---|---|
| Faucet.reprice | 56 | 9 | 1975 | 2986 | 139287 | 1356 | 87 |
| Token.debit | 68 | 9 | 3273 | 2986 | 147026 | 1356 | 203 |
| PrivateClaim.claim | 213 | 9 | 5772 | 2986 | 139898 | 1356 | 479 |
| Vault + registry | 171 + 98 | 9 + 9 | 7784 + 2599 | 2986 + 2986 | 143324 + 139317 | 1356 + 1356 | 326 + 299 |
| Owned (Mine.mint) | 2283 | 13 | 16465 | 4186 | 2953703 | 2124 | 478 |
| ConfidentialToken.transfer | 38474 | 16 | 65636 | 4538 | 23219832 | 2316 | 2457 |

ZKIR counts the emitted entry file. Proof, prover key (PK), verifier key (VK) and post-call public state use tagged serialization, in bytes. State includes charge tracking and excludes installed operations and wallet data.

## Time, memory and fees

All times measured on a busy Mac. Each time is the best of five trials for one stage on a 16-core Apple M3 Max with macOS 26.7.3. The one-minute load average ranged from 3.84 to 5.91 at trial start. The rows for Token.debit and Mine.mint were measured later, with a load average from 16.47 to 20.93.

| Entry | Compile (s) | Keys (s) | Proof (s) | Peak RSS (MiB) | Estimated fee (specks) |
|---|---|---|---|---|---|
| Faucet.reprice | 1.401 | 0.026 | 0.027 | 38.4 | 377540000000001 to 377590000000001 |
| Token.debit | 1.784 | 0.030 | 0.030 | 41.3 | 382720000000001 |
| PrivateClaim.claim | 1.401 | 0.030 | 0.034 | 38.8 | 436990000000001 |
| Vault + registry | 1.497 | 0.058 | 0.062 | 40.9 | 742060000000001 |
| Owned (Mine.mint) | 1.658 | 0.330 | 0.338 | 141.6 | 400820000000001 |
| ConfidentialToken.transfer | 4.822 | 3.034 | 2.822 | 1035.4 | 672360000000001 |

The pair costs more in estimated fees than the single transfer despite fewer rows. The fee column shows the lowest and highest observations, or one value when all five agree. The calculation uses the pinned default prices for one unfunded intent on the offline network label. Units are specks of DUST. The estimator prices the transaction before proof attachment. Funding, live prices and settlement fall outside this measurement. No transaction was sent.

## Repeat the measurements

From the source checkout on macOS, prepare the pinned Lean and Rust toolchains, cached Cargo dependencies and local Midnight proof parameters. Set `MIDNIGHT_PP` to the parameter directory with k 9, 13 and 16 available. Keep at least 80 GiB free for the benchmark disk check. Run `RAYON_NUM_THREADS=3 LEAN_NUM_THREADS=3 python3 scripts/offline_cost.py`. The command prints the table to standard output and individual samples with load averages to standard error.

Each trial compiles the whole source file with ledger and witness output. Key generation includes local parameter access. Proof time excludes verification. The driver checks each proof against the assembled call and rejects a changed commitment. For the pair, each trial adds the two key times and the two proof times before selecting minima. Peak RSS covers the largest native process across five trials, including fixture setup and verification, excluding compilation.

The faucet changes 5 to 8. The map debits 12 from 100. The private claim spends one nullifier. Owned mints another 40 to an existing account. The vault releases 42 against one authorization. ConfidentialToken transfers 5 from a balance of 12 to a recipient with 7 pending.

## First limits to check

Check input types before tuning circuit size. For a large batch, check constructor actions, interface fields and loop counts next. The following probes each exceed one limit by one.

| Probe | Diagnostic or CLI help |
|---|---|
| UInt 249 | Use UInt 248 or fewer bits for numbers. Use Bytes32 for 32 bytes of data. |
| UIntRange with bound 2^248 + 1 | Use an exclusive UIntRange bound of at most 2^248. |
| Bytes 16777217 | byte string length exceeds the maximum of 16777216 |
| 65 constructor inserts | Use at most 64 collection actions in a constructor. Count repeated inserts separately. |
| 257 Native arguments | contract interface ABI exceeds 256 fields |
| 16385 ledger iterations | Use at most 16384 ledger loop iterations in total. Count nested loops once per outer iteration. |
| 3376 root fields | a contract has 3376 ledger fields; the limit is 3375 |

Run `python3 tests/cost-limits.py` after the benchmark. The root check calls the layout planner directly at 3375 and 3376. The other probes use the source checker. These are separate ceilings. A valid declaration still needs to fit the compiler and runtime budgets.
