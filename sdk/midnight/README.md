# Archived Midnight applications

[Issue 2667](https://github.com/awjreynolds/noctium/issues/2667) uses two archived
applications. The replay checks original TypeScript, dependency locks and tests
against simulator modules built from Noctium plans.

| Application | Archived revision | Ledger | Compact runtime |
| --- | --- | --- | --- |
| [Counter](https://github.com/midnightntwrk/example-counter/tree/273f083ab36a52407f16ec9a9796d902226e05d6) | 273f083a | 8.0.3 | 0.15.0 |
| [BBoard](https://github.com/midnightntwrk/example-bboard/tree/28b5603602e62934edabdcf027ff180968b7cdf7) | 28b56036 | 8.1.0 | 0.16.0 |

## Replay

Use Node 24, npm 11, Git and Chrome. Run from the repository root.

```sh
lake build noctium
bash sdk/midnight/check.sh
```

By default the script clones the two archives and installs their locked
dependencies. To reuse local Git repositories named `counter` and `bboard`
and a populated npm cache, run the following command.

```sh
NOCTIUM_ARCHIVE_ROOT=/path/to/archives npm_config_offline=true bash sdk/midnight/check.sh
```

The script checks out both commits in a disposable directory, uses
`npm ci --legacy-peer-deps` for the pinned peer dependency layout and disables
install scripts. Each replay checks for changes to tracked files. The cleanup
trap removes only the disposable directory.

## Evidence scope

The compiler reads [Counter](../../examples/midnight/Counter.lean) and
[BBoard](../../examples/midnight/BBoard.lean) with the Ledger 9 ZKIR 3.2.1
target. The [installer](install.mjs) pins both manifests and all three Impact
plans. The check rejects a changed Ledger profile, doubled increment and
missing occupancy or ownership guard. The adapters translate this subset into
Ledger 8 simulator operations and refuse access to proving interfaces.

Counter checks the original tests, the wallet menu and the CLI state reader
for rounds 0 through 3. BBoard runs the original tests and CLI menu. Vacant
removal and duplicate posting must each fail before requesting a private key.
The check rejects unauthorized removal and verifies the owner hash across
two rounds. Chrome first loads the original entry point. An additional
local entry point supplies the original React application and API with
in-memory providers to post and remove two messages. Closing the page
discards the simulation. Chrome blocks external requests and WebSockets.
Vite reports an undefined WebSocket import in the archived indexer provider.
The local provider uses in-memory state and does not exercise the indexer.

Both archived locks use Ledger 8. Neither accepts Ledger 9 deployment assets.
The replay excludes Counter's Docker-backed `test-api`, remote wallet flows,
proof generation, submission and finalized state. The adapters serve these
two tests only. The [unified SDK](../typescript/README.md) has a separate
Ledger 9 qualification.
