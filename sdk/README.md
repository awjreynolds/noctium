# Clients for applications

Each client calls the [Rust host](../runtime/README.md). None contains compiler code.

| Part | State | Content |
| --- | --- | --- |
| [`typescript/`](typescript/README.md) | Active | The shared TypeScript client |
| [`node/`](node/README.md) | Active | The Rust host in Node.js. It completes a call only on the local development network. |
| [`web/`](web/README.md) | Active | The Rust host in a browser worker (WASM) |
| `swift/` | [Paused](../docs/development/paused-hosts.md) | macOS and iOS |
| `android/` | [Paused](../docs/development/paused-hosts.md) | Kotlin |
| `bridge/` | [Paused](../docs/development/paused-hosts.md) | Checks that the Swift and Kotlin clients share |

Start with the [TypeScript client](typescript/README.md).

See [`backup.md`](backup.md) for recovery after losing a machine.
