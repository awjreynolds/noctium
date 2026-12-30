# Long checks on GitHub's machines

[long-checks.yml](../../.github/workflows/long-checks.yml) runs our long checks on GitHub's free Linux machines. A person starts it. No push, pull request or schedule does. Start `published-theorems` before each step from `next` to `main`: no check of a pull request does this.

```sh
gh workflow run long-checks.yml -f commit=FULL_ID -f suite=build
```

`commit` is the full id of a commit on a branch of this repository. A commit that only a fork or a deleted branch holds is refused.

| Suite | Parts | What it runs |
| --- | --- | --- |
| `build` | 1 | The Lean library, `noctium`, short tests, the [reviewed compiler output](../../scripts/proofs/reviewed-emissions.json), the Rust programs, and `cargo check` over every Rust target |
| `random-contracts` | 12 | Seeds 1001 to 3400 of the [random contracts](../designs/random-contracts.md), 200 in each part |
| `stop-proof` | 1 | [replay-either-key.sh](../../scripts/proofs/replay-either-key.sh) and [check-either-key-plan.sh](../../scripts/proofs/check-either-key-plan.sh), both with `--kernel`. Together they are the eight parts of [the check of the emergency stop](../guide/emergency-stop.md). Then [replay-either-key-hostile.sh](../../scripts/proofs/replay-either-key-hostile.sh) puts false values before its constraints |
| `release-network` | 1 | [replay-either-key-localnet.sh](../../scripts/proofs/replay-either-key-localnet.sh) with `--release`: a local Midnight node in Docker, on which the two-code release is installed twice and attacked. First it downloads two public images and compares the running node with [its pins](../../scripts/check-development-node.py). The pinned development chain belongs to the arm64 image, so QEMU runs the node. The money is the test money of the local node. The part also uploads `release-live.json`, the record of the run |
| `call-replays` | 2 | Part 1: [replay-cell-calls.sh](../../scripts/proofs/replay-cell-calls.sh), with the kernel proofs of the two-code release. Part 2: [replay-effect-calls.sh](../../scripts/proofs/replay-effect-calls.sh), the whole-call check. Both with `--kernel` |
| `published-theorems` | 1 | Lean compares the [published theorems](../proofs.md#what-each-theorem-assumes) and every definition below them with their list. Then planted changes of a statement must be refused |
| `all-tests` | 1 | Every Python and Node test file without a step in a pull request, after a build of `noctium`, every module below `Noctium/`, the replay program and the check-in app. This suite has the whole Git history. A red file that lacks a build, a proving parameter or a commit is `NOT PREPARED`, with the name of what is missing. Of the others only the files in [known-red-tests.json](../../tests/known-red-tests.json) may be red |
| `planted-faults` | 12 | Every planted compiler fault of [lean-mutations.py](../../scripts/lean-mutations.py), dealt in turn |
| `lean-files` | 12 | Every Lean file of the repository, one at a time, with [check-unrun-lean.py](../../scripts/check-unrun-lean.py): files that must compile and files that must fail with their listed errors. Each part also builds every module below `Noctium/`. The files that only `stop-proof` and `call-replays` compile, files that need a script's preparation, and the solutions of the exercises are not in it |

[long-checks.py](../../scripts/long-checks.py) holds the commands. `MACHINES` there is the only place for the number of machines of a wide suite.

`build` does not compile the Lean files outside `Noctium/`, except one test. It checks that the Rust tests compile and runs none of them. It does not run Clippy.

## Limits

- At most 16 machines work at once. `random-contracts`, `planted-faults` and `lean-files` are wide: one of them runs at a time, on 12 machines. The other suites need one or two machines, and one of them runs at a time beside it. A run waits for the earlier runs of its own group. None is cancelled for another.
- A part ends after 90 minutes.
- The workflow has no secret, no write permission and no cache. Each part builds everything again, so a tested commit cannot leave a file that a later run of `main` reads.

## Results

Each part uploads `result.json` and `details.json`, kept for 3 days. They hold the commit, the suite, the part, each command with its exit code and minutes, and the memory. `peakMemoryMiB` is the most memory that the whole machine used, read once a second. `largestProcessMiB` is the peak of the largest single process. A command that did not run or did not finish has the exit code `null`.

The last job is green only when every part ran every command with exit code 0. For `random-contracts` each seed must also stand in exactly one part and have a verdict. For `lean-files` each part uploads `lean-files.json`, and a last step names every file without a right result and the ten files with the highest memory. For `planted-faults` each part also uploads `faults.json`, and a last step prints one row for each fault and names every fault that no test caught or that did not run. It accepts finished parts of an earlier run of the same sources.

Logs and results are public. So the output of `random-contracts.py` is not shown, and a failure is named by its seed and a digest of its message. Words stand beside the digest only when the message is about the test itself, such as `no change tried`. Repeat the seed on your own machine to read it:

```sh
python3 scripts/random-contracts.py --seed SEED --count 1
```

A result says what the commit did on that machine. The code of the commit runs beside the program that writes the result, so read the change first when you do not trust its author.
