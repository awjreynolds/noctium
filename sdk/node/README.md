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

Every call is synchronous. Run proof and network calls on a Node worker thread.
The caller supplies authenticated artifact and SRS pins, a development wallet,
endpoint policy and durable journal. The generic C ABI has no checked-reply
constructor for a custom JavaScript chain or wallet adapter. This package does
not qualify a production Node host.

The focused binding test uses a small native fixture. It checks Buffer and handle
admission, pending request binding, explicit signing entropy, private result
copying, consumed handles, and retry after a failed detach. A real
witness-to-finalized-receipt Node replay remains open.
