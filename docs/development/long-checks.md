# Long checks on GitHub's machines

[long-checks.yml](../../.github/workflows/long-checks.yml) runs our long checks on GitHub's free Linux machines. A person starts it. No push, pull request or schedule does. Start `published-theorems` before each step from `next` to `main`: no check of a pull request does this.

```sh
gh workflow run long-checks.yml -f commit=FULL_ID -f suite=build
```

`commit` is the full id of a commit on a branch of this repository. A commit that only a fork or a deleted branch holds is refused. A program that starts a run can add `request`, a number of its own with 16 digits from 0 to f. It stands at the end of the name of the run, so the program finds its run by it.

| Suite | Parts | What it runs |
| --- | --- | --- |
| `build` | 1 | The Lean library, `noctium`, short tests, the [reviewed compiler output](../../scripts/proofs/reviewed-emissions.json), the Rust programs, `cargo check` over every Rust target, and the [client journal](../../sdk/typescript/test/journal.sh) without a browser |
| `random-contracts` | 4 | Seeds 1001 to 3400 of the [random contracts](../designs/random-contracts.md). The planning job builds the shared Lean library, generator and replay program once. Each part verifies the build digest for the commit and run before unpacking |
| `stop-proof` | 1 | [replay-either-key.sh](../../scripts/proofs/replay-either-key.sh) and [check-either-key-plan.sh](../../scripts/proofs/check-either-key-plan.sh), both with `--kernel`. Together they are the eight parts of [the check of the emergency stop](../guide/emergency-stop.md). Then [replay-either-key-hostile.sh](../../scripts/proofs/replay-either-key-hostile.sh) puts false values before its constraints |
| `release-network` | 1 | [replay-either-key-localnet.sh](../../scripts/proofs/replay-either-key-localnet.sh) with `--release`: a local Midnight node in Docker, on which the two-code release is installed twice and attacked. First it downloads two public images and compares the running node with [its pins](../../scripts/check-development-node.py). The pinned development chain belongs to the arm64 image, so QEMU runs the node. The money is the test money of the local node. The part also uploads `release-live.json`, the record of the run |
| `stop-network` | 1 | The same script without `--release`, with the same images, parameters and node: the emergency stop is installed twice and stopped once with code A and once with code B. [What it shows](#the-record-of-stop-network). The part also uploads `either-key-live.json`, the record of the run |
| `bounded-network` | 1 | [replay-bounded-localnet.sh](../../scripts/proofs/replay-bounded-localnet.sh): the three ledger runs of the evidence step R9d-Bounded, with the images and the node of `release-network`. [What it shows](#the-record-of-bounded-network). The part also uploads `bounded-live.json`, the record of the runs |
| `usual-network` | 1 | [replay-usual-localnet.py](../../scripts/proofs/replay-usual-localnet.py) compiles six Noctium contracts and uses the development node of `bounded-network`. The part uploads [its record](#the-record-of-usual-network) as `usual-live.json`. At the end [compare-usual-ledger.py](../../scripts/proofs/compare-usual-ledger.py) makes the same calls in Compact's JavaScript, and a difference fails the part |
| `client-network` | 1 | The same run with [generated TypeScript clients on Node](#the-record-of-client-network) for Token, Mine, Vault, Escrow and Ballot. The part uploads `client-live.json` |
| `wallet-network` | 1 | [check-wallet.mjs](../../scripts/localnet/check-wallet.mjs) runs `noctium localnet` with a wallet callback. Six bad answers must stop before deployment. The accepted call must prove, finalize and read back 42. The test searches both output streams and all saved project files for the private answer. The suite also adapts a temporary copy of Owned for two wallets. It checks a mint, a refused mint, an ownership transfer and a mint by the new owner. Run `node scripts/localnet/check-wallet.mjs --offline` with the built tools and proving files to verify the three accepted calls without Docker. The job log holds the public receipts. The node uses the same images as `release-network` |
| `host-recovery` | 1 | [run-hosts.sh](../../scripts/localnet/run-hosts.sh): value wire and retained and staged WASM targets, then one generated TypeScript app on Node and in Chrome, and the same contract from Rust, on fresh local nodes with the images of `release-network`. [What it counts](#the-record-of-host-recovery). The part also uploads `host-run.json` |
| `core-promises` | 1 | The evidence step R6-core: [check-core-promises.py](../../scripts/proofs/check-core-promises.py) compares the [core promises](../review/core/README.md) with the compiler, and six kernels check them. First [install-comparator-sandbox.sh](../../scripts/proofs/install-comparator-sandbox.sh) installs the sandbox and compares one small theorem in it. The part uploads [its record](#the-records-of-the-evidence-steps) |
| `scalar-review` | 1 | The evidence step R6-i0: the reviewed pins and the signature of [the ScalarWitness review](../../sdk/typescript/test/scalar_review.py). The part uploads [its record](#the-records-of-the-evidence-steps) |
| `call-replays` | 2 | Part 1: [replay-cell-calls.sh](../../scripts/proofs/replay-cell-calls.sh), with the kernel proofs of the two-code release. Part 2: [replay-effect-calls.sh](../../scripts/proofs/replay-effect-calls.sh), the whole-call check. Both with `--kernel` |
| `published-theorems` | 1 | Lean compares the [published theorems](../proofs.md#what-each-theorem-assumes) and every definition below them with their list. Then planted changes of a statement must be refused |
| `all-tests` | 1 | Generated TypeScript host tests, the offline shell tests of [check-shell-tests.sh](../../scripts/check-shell-tests.sh) and automatic Python and Node tests without a pull request step, after a build of `noctium`, every module below `Noctium/`, the replay program and the check-in app. This suite has the whole Git history. A red file that lacks a build, a proving parameter or a commit is `NOT PREPARED`, with the name of what is missing. Of the others only the files in [known-red-tests.json](../../tests/known-red-tests.json) may be red, and of an entry with `tests` only those tests. A new entry needs `tests` and a commit line `Known-red: FILE CLASS.TEST STEP` for each |
| `planted-faults` | 12 | Every planted compiler fault of [lean-mutations.py](../../scripts/lean-mutations.py), dealt in turn. A pull request runs only the faults that it touches, with [planted-faults-early.py](../../scripts/planted-faults-early.py). A fault that is lost through another file shows only here |
| `lean-files` | 4 | Every Lean file of the repository, one at a time, with [check-unrun-lean.py](../../scripts/check-unrun-lean.py): files that must compile and files that must fail with their listed errors. The planning job builds `noctium` and every module below `Noctium/`. Each part verifies the archive against the digest for this commit and run before unpacking. The files that only `stop-proof` and `call-replays` compile, files that need a script's preparation, and the solutions of the exercises are not in it |

[long-checks.py](../../scripts/long-checks.py) holds the commands. `LEAN_PARTS` sets the number of parts for `lean-files`. `MACHINES` sets the count for `planted-faults`.

`RANDOM_PARTS` divides the estimated work of `random-contracts` into four contiguous ranges of 598, 628, 613 and 561 seeds. `SEED_SECONDS` lists the judging seconds in part order for runs 52687708433, 52702140667 and 52943006302. Each seed gets its share of the time for its part, averaged across the three runs. The boundaries fall nearest each quarter of the total time.

Leave `first_seed` empty for the fixed comparison. To judge a new range, choose `random-contracts` and enter a decimal first seed above 3400 (up to 15 digits). Use the next first seed from the previous summary. The workflow keeps no history of ranges. Use a commit whose judge reports seed names.

Eight machines each judge ten batches of 500. In [run 53045105748](https://github.com/awjreynolds/noctium/actions/runs/53045105748), the slowest part judged 561 seeds in 254 seconds. At this rate 5000 seeds take about 38 minutes. Each batch releases its contract results and scratch files before the next starts. The part saves counts, seed numbers and public failures after each batch. The last job lists missing ranges, counts distinct reported seeds and gives the first seed after all 40000. Repeat any missing ranges separately.

The Lean split uses [seconds per file](../../scripts/lean-file-seconds.json) from runs [52998860452](https://github.com/awjreynolds/noctium/actions/runs/52998860452), [53009405632](https://github.com/awjreynolds/noctium/actions/runs/53009405632) and [53013590746](https://github.com/awjreynolds/noctium/actions/runs/53013590746). For files added in [53022615413](https://github.com/awjreynolds/noctium/actions/runs/53022615413), only times above two seconds enter the list. Each weight is the median of the logged compilation times rounded to whole seconds. Unlisted files cost one second by default. Each part counts shared imports once. The timing list never selects files.

`build` runs the CLI and unsigned CLI checks, installs the pinned Compact tools and runs the event rollback and record lookup tests with Rust. It checks compilation of the other Rust targets. It does not run Clippy.

For a local run after building `noctium`, run `python3 -B scripts/compact_tools.py --install` in the main checkout, then `bash scripts/check-native-hosts.sh --portable`. On an Apple silicon Mac with Xcode, omit `--portable` to include the [paused hosts](paused-hosts.md). This runs the C address callback, compares the C++ Merkle client with the C ABI, builds the C++ composition owner and tests the packaged Swift snapshot pages. The composition step only links the program.

## Limits

- `planted-faults` takes 12 machines. Each run of `random-contracts` or `lean-files` uses one builder, then four machines (eight with `first_seed`). Each other suite takes one, so the two parts of `call-replays` run one after another.
- Runs work side by side. Only a run of the same suite and commit waits for the earlier one. Nothing in the workflow limits the machines of all runs together: whoever starts runs counts them. GitHub lets the jobs wait that it has no machine for.
- No job runs while the repository is private, because GitHub then charges for the machines.
- A part ends after 90 minutes. With `first_seed`, judging stops after 54 minutes to leave time for the upload.
- The workflow has no secret, no write permission and no cache. The Lean build archive belongs to one run. Later runs build from source.

## The record of stop-network

The run compiles the contract of the tested commit and installs it at two new addresses. At each address it reads the installed key and the first state back before the call, finalizes the stop, and sends a second stop that was proved before. The node must refuse that one.

[stop-trace.py](../../scripts/proofs/stop-trace.py) `try` checks the record twice: at the end of the run and in the last job. `write` uses the same check. It refuses another commit, contract, circuit, plan, key, state or order of blocks. Each run draws two new codes. The record names their fingerprints, and the check rebuilds both states from them. The check also reads older commits that the proof records name, so this suite has the whole Git history.

- It shows that the stop worked once with each code on a local node with ledger 10.1.0.0-rc.0. Our target is ledger 10.1.0.0-rc.2. No node with the target ledger took part.
- It shows nothing about a public network or other calls, and it proves no theorem. `stop-proof` runs the proofs.
- The run writes nothing into the repository. To renew [stop-trace.json](stop-trace.json), download the record within 3 days and give it to `stop-trace.py write` in a checkout with the same contract, circuit and plan.

## The record of bounded-network

Each run compiles its contract from the tested commit, proves its calls and sends them to a new local node. The money is the test money of that node.

| Contract | What is finalized | What is refused |
| --- | --- | --- |
| `BoundedScalars` | One call of `apply` that changes the total from 0 to 510 | A call that expects 509, before it is sent |
| `GuardedWitness` | One call for each branch of `claim`. The client of the first call is dropped before it gets the answer, and a new one finishes the call | Nothing |
| `EligibilityEscrow` | One transaction that calls the registry and the vault | Both calls again, by our check, after they are final |

[bounded-trace.py](../../scripts/proofs/bounded-trace.py) `try` checks the record twice: at the end of the runs and in the last job. It refuses a commit outside the history of the checkout, another node, source, circuit, plan or compiler, one digest that stands for two things, one state with two lengths, and calls in another order. The last job also compares the commit with the tested one. A `PASS` says only that the record fits this checkout. It cannot tell that the runs happened or that a call is final, and it names what it does not check.

These limits stay:

- A tested commit with changed programs can write a good record without a run. Read the change before you test a foreign commit.
- The test of the run requires that the first `GuardedWitness` client is dropped and that a new one finishes the call. The record does not hold this.
- The audit of `BoundedScalars` checks the receipt, the installed key and the state. It does not verify the proof again. The node did that when it took the call.
- The refused calls are checks before sending. No node refused them.
- After a second attempt of a run, GitHub names the last attempt. An artifact of a part that passed in the first attempt keeps its place.

The runs write nothing into the repository. To keep them, take the number of the run within 3 days. In a checkout of a branch that has the tested commit and the commit of the workflow, run:

```sh
source scripts/noctium-dev-env.sh
python3 -B scripts/pending_evidence.py --renew R9d-Bounded --run NUMBER
```

The command asks GitHub for the run and downloads its artifact itself. It takes no file from you. It writes [the receipt of BoundedScalars](bounded-scalars-funded-receipt.json), [the receipt of EligibilityEscrow](eligibility-escrow-funded-receipt.json) and their digests, keeps the artifact in `docs/compatibility/hosted-runs/`, and records the run in `docs/compatibility/pin-runs.json`. The `GuardedWitness` run has no receipt of its own, so only the kept artifact holds it. [The refresh guide](evidence-refresh.md#a-run-on-github) says what the command checks and what it cannot see.

The node has ledger 10.1.0.0-rc.0. Our target is ledger 10.1.0.0-rc.2. The runs show nothing about the target ledger or a public network.

## The records of the evidence steps

`core-promises` and `scalar-review` each run one evidence step that needs no ledger. [step-run.py](../../scripts/proofs/step-run.py) writes the record after the last command. It has the commit, the step, the digest of the compiler, the state of the pins of the step, and the digest of each file that the step judges without a pin. For `scalar-review` these are the signed source part of the review and the nine sources that it signs. A step that changed a tracked file, or that has a pin that does not fit its file, gets no record. The last job reads the record again in the tested checkout.

To keep a green run, run `python3 -B scripts/pending_evidence.py --renew STEP --run NUMBER` within 3 days, then `--base REV --hold REASON` to take the verified pins off the list. [The refresh guide](evidence-refresh.md#a-run-on-github) says what the first command refuses.

- A run reads nothing for a person. A pin whose file changed stops the step before its work, and no run can renew that step until somebody has read the change and written the new digest.
- An entry with the reason `held source awaits reading` stays open after a green run.
- The record does not say that the step ran. `result.json` says it, with the exit code of each command.
- `core-promises` takes its kernels from the pinned Lean toolchain and compares the promises of Lean only. Python compares the nine texts.

## The record of usual-network

The [call list](../../scripts/proofs/usual_plan.py) specifies seven deployments, twelve successful calls and two refusals. Two voters vote before the count. One escrow pays the seller before the deadline. The other keeps a proved release until the deadline, then tries those same bytes before the buyer asks for a refund. The second refusal sends the finalized mint again.

The clock starts at the best block after key generation and wallet setup. The trial allows 1,200 seconds. The release must be sealed with more than 49 seconds left. A late trial fails and needs a fresh node. The delayed submission waits for both the best and finalized clocks. The check requires a guaranteed read mismatch on the same release across the boundary. A timeout or error 104 alone fails.

The node runs ledger 10.1.0.0-rc.0. The proof producer uses ledger 10.1.0.0-rc.2 and ZKIR 4.0.0-rc.2. The target ledger is 10.1.0.0-rc.2. A green run covers only the listed calls on the development node. The host and proof supply the result type, atoms and committed words. The node supplies no plaintext return. The run replays finalized transactions to check for one empty `Paused` log at `pause` and no other contract log.

With the proving parameters in `build/verified-params`, run these checks at the tested commit.

```sh
source scripts/noctium-dev-env.sh
python3 -B scripts/proofs/replay-usual-localnet.py --offline
python3 -B scripts/proofs/replay-usual-localnet.py --check usual-live.json
```

The first command after setup proves the planned calls without a node. The second rebuilds the keys, decodes saved transactions, states and logs and compares the transcripts and commitments. The part runs this native check before upload. The last job runs [usual-trace.py](../../scripts/proofs/usual-trace.py) on the downloaded record to compare the commit, sources, hashes, clocks and outcomes. Neither offline check authenticates finality or repeats the node's proof verification.

The last command of the suite compares the record with Compact's JavaScript. `sealed.program` holds the public reads and writes of each finalized transaction, and the native check decodes them from the transaction again. For each call the program loads the state bytes that the node had stored before it, makes the call in Compact at the time of the block, and compares the outcome, the result, the public reads and writes, the events and the stored state. It refuses the record of another commit. Any difference makes the run red, and so does any refusal by Compact other than the one that [the call list](../../scripts/proofs/usual_plan.py) expects. The sealed mint that is sent again has no counterpart in Compact, so the program only requires that the node refused it and kept the state.

To compare a downloaded record, check out its commit and run these commands. With `--write` the result goes to [compact-ledger.json](../compatibility/compact-ledger.json), which gives an entry the ledger level on [the side-by-side page](../compatibility/compact-side-by-side.md#on-a-ledger).

```sh
python3 -B scripts/compact_tools.py --install
python3 -B scripts/proofs/compare-usual-ledger.py usual-live.json
```

## The record of client-network

This suite uses the same transactions, deadlines, refusal checks and ledger versions as `usual-network`. The [Node host](../../scripts/proofs/usual-client.mjs) imports the nine TypeScript files from `noctium compile --bindings typescript` unchanged. Six deployments include two escrows. Ten calls include two votes. The native runner keeps the delayed release, duplicate transaction and separate Pausable example.

For `M.mint` the host runs [the owner example](../../sdk/typescript/examples/owner.mts). After the first mint, Rust checks a second request with a different secret against the resulting state. The compiled circuit must refuse before funding. The check compares `capture.clients["M.mint"].owner` with the recipient balance, the missing key result, the invalid input code and the contract assertion text. This adds no transaction to the chain.

For each deployment or call the generated client sends the encoded arguments to Rust. Rust proves and submits the operation, checks the finalized receipt against the node and returns the receipt to Node. The client reads every map key and value from the serialized contract state. The record links each read to the address, entry, generated file digest, state digest and finalized block hash. The part checks the map against the native state from the receipt and transaction replay. The join checks the record against the same nine file digests and the call list.

With Node 24 and the same parameters as `usual-network`, run the offline proofs or check a downloaded record at the tested commit.

```sh
source scripts/noctium-dev-env.sh
npm ci --prefix sdk/typescript --ignore-scripts --no-audit --no-fund
npm ci --prefix scripts/compact-reference --ignore-scripts --no-audit --no-fund
python3 -B scripts/proofs/replay-usual-localnet.py --client --offline
python3 -B scripts/proofs/replay-usual-localnet.py --client --check client-live.json
```

The offline run reads local execution states. Only the live run checks finality with the development node.

## The record of host-recovery

| Case | What happens |
| --- | --- |
| App on Node, app in Chrome | A deployment, a call and a second call. The first call is finished before the restart: the journal says `Committed`. A new process or worker reads it again and must not store it a second time |
| The same two, the answer is lost | The host program drops the answer to the first call after the node took it. At the restart the journal says `Uncertain`. A new process or worker recovers the call |
| Rust, restart | The same compiled contract runs in our own Rust host, not in the generated app. The client is dropped before it gets the answer. A new one reads the journal |
| Chrome, restart | A new worker takes over while the call is pending |
| Two Chrome workers | Both finish one call |

The record holds the commit, the target, the version that the node reports, the tools, the digests of the build and these counts:

| Count | Who counts | Expected |
| --- | --- | --- |
| Broadcasts | [A counter](../../scripts/localnet/broadcast_counter.py) between the hosts and the node. Each one must be one finalized transaction of the node | 3 for the app, 2 for the others |
| Sent after a refusal | The host, for a call whose signature was declined | 0 |
| Second attempts to store | The host. After the private value was stored it stores again, which must change nothing. These are no private updates and no broadcasts | 2 for the app, 1 for Rust and for Chrome after a restart, at least 1 for two workers |
| Private updates for the first call | The host, from the private store | 1 |
| Private updates for the second call | The runner subtracts the store revision after the first call from the revision after the second call and recovery | 1 for each app case |
| Stale writes refused | The host. The app tries one old journal write and two old private writes | 3 for the app, 1 for two workers |
| Writes after the recovery | Both Chrome workers, after one of them finished the call. Both must report, and the numbers are added | 0 |

The app workers read the private namespace after each call and its retries. The checker expects revisions 2 and 3 in the Node journal, 1 and 2 in Chrome IndexedDB. Deployment starts the Node namespace at revision 1. The Chrome app uses a separate namespace for deployment.

The runner compares the installed SDK with the package archive before and after the run. Node records module and native addon loads. The restarted Chrome worker lists its script and WebAssembly resources. The runner hashes the served files before and after each Chrome case. The record keeps package paths and SHA-256 digests for each case.

A count that a host did not report is `unconfirmed`. [The check](../../scripts/localnet/check-host-run.py) refuses a record with such a count, and with a missing, doubled or other count, another commit, another state on one host, or other app files on Node than in Chrome. It also refuses these:

- A broadcast that belongs to no case. The run waits for open requests at the end of a case, and keeps the whole log of each counter.
- A request that the counter could not pass on or could not count, such as a chunked one. The host gets an error that names the counter, and the case fails.
- An app case whose worker names another host, or found another state of the call in its journal when it started again, than the case says.
- A receipt of a host that differs from the finalized transaction of the node.
- A missing or extra package file, or a digest different from the archive.
- A missing or repeated private update, even when the reported count is one.
- A recovery of another commit, another build or another Chrome, or a private result other than the one of the fixture.

The table of a good run stands on the page of the run.

- The compiler writes the client of the app, and the run uses that file unchanged. The program around it, [app.ts](../../sdk/typescript/test/proof/app.ts), is ours. Node and Chrome load the same bundled files.
- The run measures the digest of its own contract bundle. It compares no kept receipt, signature or review.
- Rust does not try a stale write. No ticket asks for it, so the table says `not asked`.
- The node is built from another ledger release than our target. The table names both.

The run says nothing after its record is deleted. To keep the numbers of a green run, download `host-run.json` and use `python3 -B scripts/host-results.py keep host-run.json LINK_OF_THE_RUN COMMIT`, then `python3 -B scripts/host-results.py write`. The first command starts the check again. [The kept run](../compatibility/host-run.json) holds the digest of the full record.

On your own machine, `bash scripts/localnet/run-hosts.sh --offline RECORD` builds and checks everything and starts no node. It needs Chrome, `wasm-bindgen` and the proving parameters in `build/verified-params`.

## Results

Each part uploads `result.json` and `details.json`, kept for 3 days. They hold the commit, the suite, the part, each command with its exit code and minutes, and the memory. `peakMemoryMiB` is the most memory that the whole machine used, read once a second. `largestProcessMiB` is the peak of the largest single process. A command that did not run or did not finish has the exit code `null`.

The last job is green only when every part ran every command with exit code 0. For `random-contracts` each seed must also stand in exactly one part and have a verdict. For `lean-files` each part uploads `lean-files.json`, and a last step names every file without a right result and the ten files with the highest memory. For `planted-faults` each part also uploads `faults.json`, and a last step prints one row for each fault and names every fault that no test caught or that did not run. It accepts finished parts of an earlier run of the same sources.

Logs and results are public. So the output of `random-contracts.py` is not shown, and a failure is named by its seed and a digest of its message. Words stand beside the digest only when the message is about the test itself, such as `no change tried`. Repeat the seed on your own machine to read it:

```sh
python3 scripts/random-contracts.py --seed SEED --count 1
```

A result says what the commit did on that machine. The code of the commit runs beside the program that writes the result, so read the change first when you do not trust its author.
