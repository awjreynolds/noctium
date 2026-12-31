# Results of the Rust, Node and Chrome hosts

`python3 -B scripts/host-results.py write` writes this page. Do not edit it by hand.

The results come from [one run](https://github.com/awjreynolds/noctium/actions/runs/53003611823) of commit `ac18d8d5219c`. Confirmed means: the check passed in that run. [Its numbers](host-run.json) stay here.

Another target, pinned node, circuit or key withdraws every result, and so does a commit outside this history. Later edits of a host or the compiler do not. To see them: `python3 -B scripts/host-results.py since`.

It cannot be known offline that the link, the commit and the digest belong together. `gh run view 53003611823 --json displayTitle,conclusion` must give `long-checks host-recovery ac18d8d5219cb19e98ec5c2ba5eb5597441d0dee` and `success`. For three days after the run, `gh run download 53003611823` gets `host-run.json`. Its SHA-256 must be `535dbde53f0957f404ac46b4a77a9ce280426ee8f12ac8adb0451d8fd55f1a81`. After that only a copy of that file shows it.

| Host | Program | Build | Operation | Confirmed |
| --- | --- | --- | --- | --- |
| Rust | our Rust host, not the generated app | bundle `2c96f0dc247c` | [`ScalarWitness.claim`](../../contracts/WitnessSource.lean) | 9 of 9 |
| Node | the generated app | bundle `2c96f0dc247c`, package `c09c9a017950`, client `a4bbfae7dae7` | [`ScalarWitness.claim`](../../contracts/WitnessSource.lean) | 14 of 15 |
| Chrome | the generated app; our test page around the browser client | bundle `2c96f0dc247c`, package `c09c9a017950`, client `a4bbfae7dae7` | [`ScalarWitness.claim`](../../contracts/WitnessSource.lean) | 20 of 21 |

To repeat all hosts: `gh workflow run long-checks.yml -f commit=FULL_ID -f suite=host-recovery`. [What each case does](../development/long-checks.md#the-record-of-host-recovery).

| Result | Issue | Rust | Node | Chrome | Check |
| --- | --- | --- | --- | --- | --- |
| One package archive, with the same digest before and after the run | [#2673](https://github.com/awjreynolds/noctium/issues/2673) | not asked | confirmed | confirmed | [run-hosts.py](../../scripts/localnet/run-hosts.py) |
| The package files that each host loaded | [#2673](https://github.com/awjreynolds/noctium/issues/2673) | not asked | confirmed | confirmed | [check-host-run.py](../../scripts/localnet/check-host-run.py) |
| The generated client is the unchanged output of the compiler | [#2673](https://github.com/awjreynolds/noctium/issues/2673) | not asked | confirmed | confirmed | [check-host-run.py](../../scripts/localnet/check-host-run.py) |
| The same app files in all four app cases | [#2673](https://github.com/awjreynolds/noctium/issues/2673) | not asked | confirmed | confirmed | [check-host-run.py](../../scripts/localnet/check-host-run.py) |
| The callbacks in the expected order | [#2673](https://github.com/awjreynolds/noctium/issues/2673) | confirmed | confirmed | confirmed | [app.ts](../../sdk/typescript/test/proof/app.ts), [check-host-recovery.py](../../scripts/localnet/check-host-recovery.py) |
| A declined approval is a refusal | [#2673](https://github.com/awjreynolds/noctium/issues/2673) | confirmed | confirmed | confirmed | [replay_evidence.py](../../sdk/typescript/test/replay_evidence.py), [check-host-recovery.py](../../scripts/localnet/check-host-recovery.py) |
| Nothing is sent after the refusal | [#2673](https://github.com/awjreynolds/noctium/issues/2673) | confirmed | confirmed | confirmed | [check-host-run.py](../../scripts/localnet/check-host-run.py) |
| A normal answer: each call is final on the node | [#2673](https://github.com/awjreynolds/noctium/issues/2673) | not asked | confirmed | confirmed | [check-host-run.py](../../scripts/localnet/check-host-run.py) |
| A lost answer: each call is final on the node | [#2673](https://github.com/awjreynolds/noctium/issues/2673) | confirmed | confirmed | confirmed | [check-host-run.py](../../scripts/localnet/check-host-run.py) |
| After a restart the host finds its call again | [#2673](https://github.com/awjreynolds/noctium/issues/2673) | confirmed | confirmed | confirmed | [check-host-run.py](../../scripts/localnet/check-host-run.py), [check-host-recovery.py](../../scripts/localnet/check-host-recovery.py) |
| Old writes are refused | [#2673](https://github.com/awjreynolds/noctium/issues/2673) | not asked | confirmed | confirmed | [check-host-run.py](../../scripts/localnet/check-host-run.py) |
| One private update for the first call | [#2673](https://github.com/awjreynolds/noctium/issues/2673) | confirmed | confirmed | confirmed | [check-host-run.py](../../scripts/localnet/check-host-run.py) |
| One private update for the second call of the app | [#2673](https://github.com/awjreynolds/noctium/issues/2673) | not asked | confirmed | confirmed | [check-host-run.py](../../scripts/localnet/check-host-run.py) |
| A person reviewed the run | [#2673](https://github.com/awjreynolds/noctium/issues/2673) | not asked | unconfirmed | unconfirmed | none |
| The circuit size comes from the bundle | [#1657](https://github.com/awjreynolds/noctium/issues/1657) | confirmed | not asked | confirmed | [record-host-recovery.py](../../scripts/localnet/record-host-recovery.py) |
| The rows of the node agree with the receipts | [#1657](https://github.com/awjreynolds/noctium/issues/1657) | confirmed | not asked | confirmed | [check-host-recovery.py](../../scripts/localnet/check-host-recovery.py) |
| The same final states: deployment and first call on all hosts, second call on Node and Chrome | [#1657](https://github.com/awjreynolds/noctium/issues/1657) | confirmed | confirmed | confirmed | [check-host-run.py](../../scripts/localnet/check-host-run.py) |
| Two workers: one broadcast and one private update | [#1657](https://github.com/awjreynolds/noctium/issues/1657) | not asked | not asked | confirmed | [check-host-recovery.py](../../scripts/localnet/check-host-recovery.py) |
| Two workers: the sealed bytes stay the same | [#1657](https://github.com/awjreynolds/noctium/issues/1657) | not asked | not asked | confirmed | [check-host-recovery.py](../../scripts/localnet/check-host-recovery.py) |
| Two workers: the old writer is refused | [#1657](https://github.com/awjreynolds/noctium/issues/1657) | not asked | not asked | confirmed | [check-host-recovery.py](../../scripts/localnet/check-host-recovery.py) |
| Two workers: a cached receipt, no second broadcast, no new private commit | [#1657](https://github.com/awjreynolds/noctium/issues/1657) | not asked | not asked | confirmed | [check-host-run.py](../../scripts/localnet/check-host-run.py), [check-host-recovery.py](../../scripts/localnet/check-host-recovery.py) |

## Without a check

- A person reviewed the run. The run is linked. No review of it by a person is recorded.

## Limits

- Rust runs the same compiled contract through our own Rust host. It does not run the generated app. Only Node and Chrome run that app.
- The counter outside the hosts counted broadcasts. The app workers read private store revisions after each call and its retries. The runner subtracts the first revision from the second.
- A second attempt to store is a repeat after the private value was stored. It changes nothing, and it counts neither as a private update nor as a broadcast.
- This is a local node with a public development wallet, not a public network.
- In the two normal app cases the call was finished before the restart. The new process or worker finds it committed and must not store it a second time.
- In the two app cases with a lost answer the host program drops the answer after the node took the call. The connection stays up. The new process or worker finds the call uncertain.
- Node records module and addon loads. Chrome lists resources from the restarted app worker. The runner compares SHA-256 digests of the loaded Node files and served Chrome files with the archive.
- The run shows that it worked once. It proves nothing about other calls.
- The node ran ledger 10.1.0.0-rc.0, not the target 10.1.0.0-rc.2.
- Paused and not counted: swift, android, cpp. [Paused hosts](../development/paused-hosts.md).
