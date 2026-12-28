# Keep one project deployment between commands

From the project directory, use the contract in Contract.lean. For a counter with a zero-argument increment, run

    noctium node start
    noctium node status
    noctium deploy --authority locked
    noctium call increment
    noctium read
    noctium node stop

One node serves all projects on this machine. Stop affects every attached project. Start detaches the pinned node on loopback and waits for its genesis and first finalized block. Status reports stopped, starting, ready or incompatible, with the finalized height. Stop shuts down only the managed instance, removes its containers and networks, and retains its volume. The two containers together use at most 2 CPUs and 1.4 GB. Repeated start or stop leaves the requested state alone. A running node outlives the shell. `noctium localnet .` stays a test runner. It shares the container setup and the build with an isolated temporary volume and journal. Never attach the disposable run to the persistent node.

Local is the only network. One optional noctium.networks.json at the project root contains data, never executable configuration. The built-in entry follows.

    {"networks":{"local":{
      "genesis":"1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf",
      "rpc":"http://127.0.0.1:9944",
      "ledger":"10.1.0.0-rc.2","zkir":"4.0.0-rc.2"
    }}}

The native adapter replays finalized blocks from one endpoint and proves locally. Reject unknown keys, duplicate keys, credentials, redirects and unpinned destinations. Reject every other network before opening a connection with “Only local is enabled.” Match the managed node, genesis, runtime spec, transaction version and trusted Ledger and ZKIR build identities before preparing or signing. A profile string alone proves nothing about a node. The [node pin](../../midnight-releases.json) uses Ledger 10.1.0.0-rc.0. Check its runtime code and metadata hashes separately from the rc.2 host pins. This combination gives no rc.2 chain qualification. Refuse missing evidence.

Deploy and call use the public fee account dev-genesis. Display “LOCAL DEVELOPMENT ONLY” with the public account name. Refuse other accounts and all development accounts outside local. Take constructor and operation inputs as one JSON object on a pipe on descriptor 3 or through an SDK buffer. Keep secrets out of configuration, arguments, environment, output and errors. Require an explicit authority on each deployment. Choose `locked`, `1 dev-owner` or a threshold followed by distinct public keys. The local test owner differs from the fee account. Show who controls replacement, the DUST cost and cap. Require approval for the exact transaction before dispatch. A changed quote needs fresh approval. Show a public contract assertion verbatim. Hide other preparation details.

The [live sequence](../../scripts/persistent-local-smoke.sh) needs a fresh LocalnetToken project session and an interactive terminal for approvals. Expect supply 100 and balance 100 for account 7 on both sides of restart. The transfer should leave 65 and 35 for accounts 7 and 8. Sequence 2 requires the private nonce from mint. The [recovery run](../../scripts/persistent-local-recovery.py) continues from there. It kills the client and then the node after a call was sent, starts again and counts the finalized calls.

## One writer and one record

The host selects an owner-only directory under ~/.noctium/projects/ named by SHA-256 of the canonical UTF-8 project path, a zero byte and local. A copy has an independent lock and must never run as a second writer. Hold an OS writer lock for the full command, including recovery. Rust's DirectoryJournal stores the network, account, exact bundle digest, authority, address, deployment transaction, attempt IDs, finalized anchors, recovery context, private revisions and receipts. Never use a separate address cache to select a contract. A changed bundle blocks calls. Deploy saves the public contract bundle in the session directory. Call and read load it by the recorded digest and never rebuild, even after source edits. Call refuses edited source. A rejected first deploy leaves the next build free to deploy. A changed account or chain fails closed. Check the original deployment and latest finalized checkpoint against canonical history even on read. A normal restart with matching history resumes. Missing history, rollback or a reset with identical genesis but different blocks retires access. After reset or edits to a locked contract, use `noctium deploy --new --authority locked`. This renames the old directory, prints its archive path and starts a fresh session. No command deletes the archive. An unanswered attempt on a live chain blocks archival. Missing history alone never proves reset.

Checkpoint before broadcast. After a lost reply, run read to settle the original transaction. Never rebroadcast. A write waits until the finalized block is current, because the head is old after a stop or a sleeping computer. A transaction expires after five minutes. When the node loses it, read reports the rejection after that time and a new call can start. Cancel a prepared attempt with no dispatch permission. From Submitted onward, wait for correlated finality, then finish the private compare-and-exchange once. An unknown outcome blocks new work. Record partial acceptance, merged or superseded calls and private conflicts separately. Stop for reconciliation unless finalized evidence establishes no effect on the contract. After 256 attempts retain the journal for reads and refuse new writes. Return fresh finalized public state only after reconciliation. Keep the protected directory intact and back up independent secrets separately. No portable restore or second writer until the [backup design](private-state-backup.md) has independent ownership and freshness checks.

Each revision records the source and bundle digests, authority keys, threshold, counter, transaction and block. A verifier update keeps current map entries and coin balances. Refuse malformed storage and changes to sealed values. The audit pack exports public revisions from the journal. The [Node SDK](../../sdk/node/project.mjs) opens the same Rust session by project identity, with the same locks, checks and an approval callback. The commands use this SDK. It returns the public deployment and its state. Recovery bytes stay inside the native host process.

[Hardhat](https://hardhat.org/docs) separates named networks and a long-running node. [Ignition](https://hardhat.org/ignition/docs/getting-started) keeps deployment artifacts per deployment and journals progress. Take those boundaries and skip deployment modules for a single contract. Midnight's [mnkit](https://github.com/midnightntwrk/midnight-examples/tree/main/packages/mnkit) offers a direct deploy command and keeps local records out of Git. Follow its short workflow and Midnight's separation of public chain data from private application state. Store the local deployment alongside the private journal so recovery has one source of truth.
