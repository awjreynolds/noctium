# Archived Midnight applications

[Issue 2667](https://github.com/awjreynolds/noctium/issues/2667) uses two archived
applications. The replay checks original TypeScript, dependency locks and tests
against simulator modules built from Noctium plans.

| Application | Archived revision | Ledger | Compact runtime |
| --- | --- | --- | --- |
| [Counter](https://github.com/midnightntwrk/example-counter/tree/273f083ab36a52407f16ec9a9796d902226e05d6) | 273f083a | 8.0.3 | 0.15.0 |
| [BBoard](https://github.com/midnightntwrk/example-bboard/tree/28b5603602e62934edabdcf027ff180968b7cdf7) | 28b56036 | 8.1.0 | 0.16.0 |

## Status

| Check | Result |
| --- | --- |
| Original contract tests, 3 for Counter and 9 for BBoard | Passed in the Ledger 8 simulator |
| Duplicate posts and unauthorized removal | Refused in the simulator |
| Counter CLI, original preview entry point | Started, showed its wallet menu and exited |
| BBoard CLI, original `run` function | Started, showed its wallet menu and exited |
| BBoard UI | Type checked and built. Not started for the retained record |
| Proof generation, Ledger 9 deployment, transactions and finalized state | Not run |

The [retained record](evidence.json) holds the source, artifact and harness
digests, every test result and the tool versions. The
[pins](archives.json) cover every tracked file of both archives and list each
dependency lock and contract test file.

## Replay

Use Node 24, npm 11, Python 3 and Git. Run from the repository root.

```sh
lake build noctium
mkdir -p build/experiments
bash sdk/midnight/check.sh --record build/experiments/midnight-apps
python3 -B sdk/midnight/evidence.py check \
  --replay build/experiments/midnight-apps/evidence.json
```

The first script needs a new directory. It clones the two archives, installs
their locked dependencies with `npm ci --ignore-scripts` and leaves the
directory for inspection. It compares both checkouts with their pinned digests
before installation and after the last test. It never starts Chrome. The CLI
starts run with a [guard](no-network.mjs) that stops the process on any
connection attempt.

To reuse local Git repositories named `counter` and `bboard` and a populated
npm cache, set `NOCTIUM_ARCHIVE_ROOT=/path/to/archives` and
`npm_config_offline=true`.

Run `bash sdk/midnight/check.sh` without arguments to include the Chrome check
and remove the copies afterwards. The retained record does not cover it.

Check the record and its rejection tests without building anything.

```sh
python3 -B sdk/midnight/evidence.py check
python3 -B sdk/midnight/test_evidence.py
```

The check fails when the record, a Lean source, the target profile, a pin or a
harness file changes. The record names the compiler's Git tree, but a later
compiler does not make the record fail by itself. A fresh replay does, if any
artifact differs. The
[manual workflow](../../.github/workflows/midnight-apps-replay.yml) repeats the
replay on Ubuntu 24.04. It has not run yet.

## What the replay shows

The compiler reads [Counter](../../examples/midnight/Counter.lean) and
[BBoard](../../examples/midnight/BBoard.lean) with the Ledger 9 ZKIR 3.2.1
target. The [installer](install.mjs) pins both manifests and all three Impact
plans. The check rejects a changed Ledger profile, doubled increment and
missing occupancy or ownership guard. The adapters translate this subset into
Ledger 8 simulator operations and refuse access to proving interfaces.

Counter checks the original tests, the wallet menu and the CLI state reader
for rounds 0 through 3. BBoard runs the original tests and CLI menu. An
[added check](bboard/check.mjs) covers two rounds and records four refusals in
each.

- Removal from an empty board and duplicate posts, by the owner or another
  user, fail on occupancy before requesting a private key.
- Removal by another user requests one key and fails on ownership. The owner's
  key then removes the same message.

Each refusal must report its exact error and leave the board unchanged. The
check also compares the stored owner with a separately computed hash.

The optional Chrome check loads the original entry point. An additional
local entry point supplies the original React application and API with
in-memory providers to post and remove two messages. Closing the page
discards the simulation. Chrome blocks external requests and WebSockets.
Vite reports an undefined WebSocket import in the archived indexer provider.
The local provider uses in-memory state and does not exercise the indexer.

## What it does not show

- Both archived locks use Ledger 8. Neither accepts Ledger 9 deployment assets,
  and the replay changes neither application. No contract was deployed.
- The JavaScript adapter evaluates the guards in the compiled plans and
  supplies the applications' original error text. No circuit, proof or ledger
  node enforced the refusals.
- The replay excludes Counter's Docker-backed `test-api`, the original BBoard
  launchers, wallets, proof generation, submission and finalized state.
- The adapters serve these two applications only. The
  [unified SDK](../typescript/README.md) has a separate Ledger 9 qualification.
