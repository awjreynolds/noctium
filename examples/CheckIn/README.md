# Check in once

The app lives in examples/CheckIn/app.ts. A visitor checks in once on a
fresh deployment. The contract records the visitor number in a public cell.
Zero means nobody checked in. The contract refuses a second check-in.

Use the Lean compiler's TypeScript binding and the SDK's codecs.
The existing generated client expects a transaction receipt. The persistent
project host returns a public view instead. Add a project adapter to the
generated client so authors need no receipt conversion or journal access.

Use openProject, the existing build helpers, locked authority, the managed
local node and Rust's DirectoryJournal. Only the Node host sees paths,
approvals and deployment bundles. Chrome runs the same bundle through a
private debugging pipe to the host. No listening app server, extension,
second journal, framework or new package.

Keep the public address from deployment. Check the project address before
a call and on every returned view. After a lost reply, read only. Rust
checks the original attempt against finalized history and finishes pending
work. The client compares the approved transaction with the last committed
transaction and checks visitor 42. If a later transaction appears, the
approved call might also have landed. Keep the approved transaction ID
and do not repeat the call. The client pauses one second between unsettled
reads and stops recovery after five minutes. A fresh process reads public state
without claiming who approved the transaction. Pending reads carry the
same random call ID. The host keeps up to 64 approvals in memory and
consumes the matching approval on recovery. Plain reads carry none.
The source digest identifies the same snapshot used to generate the app.
The host checks the revision again under the writer lock before approval.

## Run from the checkout root with Node 24

Use the checkout's normal local node prerequisites, Chrome, verified
parameters and sdk/typescript development packages. Build with

    lake build
    cargo +1.100.0 build --manifest-path runtime/Cargo.toml --locked --offline --features localnet --bin noctium-replay --bin noctium-bundle --example native_client
    .lake/build/bin/noctium test examples/CheckIn
    sh examples/CheckIn/build.sh
    node --test tests/check-in.test.mjs tests/check-in-recovery.test.mjs
    node tests/check-in-bundle.mjs

Start the managed node once. Approve each exact transaction at the terminal.
Replace ADDRESS with the printed public address. Choose node or chrome on
any line. Chrome runs headless in a disposable profile without extensions.

    noctium node start
    node examples/CheckIn/run.mjs node deploy
    node examples/CheckIn/run.mjs chrome arrive ADDRESS
    node examples/CheckIn/run.mjs node read ADDRESS

After a crash run read ADDRESS. If the node stopped, restart the same node
and read again. If source changed, restore the deployed Contract.lean.
Run deploy in a fresh project directory for a separate check-in.
The check-in records a public value, without authenticating a visitor.

The offline tests check request order and decoding only. On a dedicated,
fresh managed network, node tests/check-in-live.mjs runs two new projects.
The test approves local locked transactions, stops its own native client
after forwarding and drops a second project's reply after inclusion.
