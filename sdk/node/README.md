# Node.js development binding

This optional package drives Noctium's Rust C ABI from Node.js. The Rust compiler,
runtime and browser SDK do not depend on Node. The package is private while
host qualification is underway.

Run bash sdk/node/build.sh with Node 24 and a C++17 compiler. The script writes
the addon to build/node-sdk/noctium_node.node. Build the Rust cdylib separately
with the intended ZKIR profile and localnet feature. Pass absolute addon and
runtime library paths to openNoctium. No ambient library path or wallet is
selected.

The binding exposes Target, Witness, Client and Localnet. Inputs and outputs
are Buffers so the host keeps the exact bytes and pins. Handles use BigInt
inside the addon. close() releases them. A failed client detach leaves the
handle available for retry. A successful witness start consumes its state
token. A successful client start consumes its witness token.
The addon rejects SharedArrayBuffer-backed inputs because another thread could
change their bytes during a Rust call.

Client.resolve(pending, localnet, options) rechecks the exact pending request,
obtains a checked reply from the loopback development adapter, and frees request
and reply tokens if a rejected resume leaves them live. A successful resume
consumes both tokens in Rust. Signing needs approveSigning: true plus fresh
32-byte host entropy. Funding also needs fresh 32-byte host entropy. The binding
does not select entropy, sign silently, or create checked replies from arbitrary
JavaScript objects. Use Client.recoveryContext() and Client.recover() for the
existing Rust recovery protocol. Protect the returned private Buffer and clear
it when no longer needed.

For local qualification, Client.resolveWithDroppedSubmitAcknowledgement(pending,
localnet) sends the pending transaction through the development adapter, discards
the real submission reply, and gives the client a host failure. The method rejects
every operation except chain submission. Use it only to check recovery after a
lost submission acknowledgement.

Every call is synchronous. Run proof and network calls on a Node worker thread.
The caller supplies authenticated artifact and SRS pins, a development wallet,
endpoint policy and durable journal. The generic C ABI has no checked-reply
constructor for a custom JavaScript chain or wallet adapter. This package does
not qualify a production Node host.

The focused binding test uses a small native fixture. It checks Buffer and handle
admission, pending request binding, explicit signing entropy, private result
copying, consumed handles, and retry after a failed detach. A real
witness-to-finalized-receipt replay is an opt-in local qualification. Set
NOCTIUM_REPLAY_ADDON, NOCTIUM_REPLAY_RUNTIME, NOCTIUM_REPLAY_FIXTURE,
NOCTIUM_REPLAY_PARAMETERS and NOCTIUM_REPLAY_ENDPOINT, then run
tests/localnet-replay.mjs. The endpoint must use 127.0.0.1. The script checks
the pinned fixture, exercises an altered artifact rejection, then recovers an
interrupted submission in a fresh Node process and verifies the finalized
receipt and exact state bytes. It does not run in the package's default test
command.
