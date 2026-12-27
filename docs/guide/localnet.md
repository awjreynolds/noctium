# Deploy the faucet on a disposable node

Use the installed tools from inside `Faucet`. Keep the last test named `six claims`. Use synthetic inputs only. The public development seed pays fees. The node runs older development rules, so this test gives no qualification for an rc.2 network.

Start Docker Desktop with at least 3 GiB for the node and leave 2 GiB free on the temporary volume. Use a local Docker socket. The tool checks both pinned images before starting a container. If one is missing, run the exact `docker pull` command printed and retry. The release includes the faucet’s proving parameters. A missing parameter prints its byte count and download command. The next run checks the digest. Leave `LEDGER_PORT` unset for a free loopback port.

```sh
noctium authority . locked
noctium localnet . --save-evidence
```

Choose `locked` once. Nobody will be able to replace the verifier on this deployment. The command refuses a missing choice or a signer committee. For a repeat run, omit the authority command and `--save-evidence`. Each run creates a new chain.

Localnet runs the last test in `Tests.lean`. Put one sequence starting at `deploy` there. Earlier tests often start from different deployments. Run `noctium test` for the whole suite. Localnet accepts one contract with one operation, scalar cells and at most one scalar map. The registry pair, wallet witnesses, sets and counters fall outside this slice.

Compare the ledger lines with [the six claims](testing.md). Deployment starts at 100 with no balances. Claim 1 leaves 88 and stores 12 for account 7. The client discards the submission reply, reopens the journal and waits for the same transaction. Claims 2, 3 and 4 fail locally before submission. Claim 5 spends the last 88 on account 8. Claim 6 fails locally. Account 9 stays absent. Only claims 1 and 5 get proofs and reach the ledger.

Keep the address, heights, transaction IDs and public values from `localnet.txt` with `keys/Token.claim.verifier`. Saving requires both paths to be fresh. The command removes its node, journal and proving key. The text alone proves no finality to a reviewer.

[Next, hand over the contract](audit.md)
