# Circuit size and proving cost

Run `noctium cost build/token-guide` after compiling the [Faucet example](../../docs/guide/testing.md). For your own contract, use its output directory. The command prints the rows and the exponent `k` of each entry. Rows count the circuit’s work, without custom gates and lookups. The proof system sets aside 2^k rows, including its overhead, so one step of `k` doubles them. The page about [local proofs](../../docs/guide/localnet.md) shows the numbers of one run.

To catch growth, add `--save sizes.json` once with a new filename. After your next compile, use `--baseline sizes.json` instead. A single extra row fails the comparison even when k stays the same. A new or missing entry also fails. The limits come from your saved file. The [source of the command](../../runtime/src/bin/noctium-replay.rs) shows each refusal.

## Measure time, memory and fees

This page gives no table of times, sizes or fees. The repository has no raw samples of our earlier measurements. Measure on your own computer.

From the source checkout on macOS, prepare the pinned Lean and Rust toolchains, cached Cargo dependencies and local Midnight proof parameters. Set `MIDNIGHT_PP` to the parameter directory with k 9, 13 and 16 available. Keep at least 80 GiB free for the benchmark disk check. Run `RAYON_NUM_THREADS=3 LEAN_NUM_THREADS=3 python3 scripts/offline_cost.py`. The [program](../../scripts/offline_cost.py) prints a table to standard output and the raw samples with load averages to standard error. Keep both, with the date and the commit.

It measures five single calls and one pair, each five times. Its [Rust part](../../scripts/offline_cost.rs) sets the inputs, makes each proof and checks it against the assembled call. It also expects that a changed commitment is refused. No transaction is sent.

- **Sizes.** ZKIR counts the emitted entry file. Proof, prover key (PK), verifier key (VK) and post-call public state use tagged serialization, in bytes.
- **Times.** Each is the best of five trials for one stage. Compiling covers the whole source file. Proof time excludes verification. For the pair, the two key times and the two proof times are added first.
- **Memory.** Peak RSS covers the largest native process across five trials, including fixture setup and verification, excluding compilation.
- **Fee.** An estimate in specks of DUST with the default prices of the pinned ledger, for a transaction without funding. It is not a price on a network.

A [test](../../tests/test_offline_cost.py) checks how the program chooses the best time, the peak and the range of fees.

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

Run `python3 tests/cost-limits.py` to repeat [these probes](../../tests/cost-limits.py). The root check calls the layout planner directly at 3375 and 3376. The other probes use the source checker. No probe covers nested loops. A contract within one limit can still exceed another.
