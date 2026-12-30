# Change a deployed contract on the local network

Use the [lasting project network](persistent-local.md). Start the node from the project directory. The example below uses [LocalnetToken](../../tests/LocalnetToken/Contract.lean).

```sh
noctium node start
printf '%s\n' '{"cap_":"100","Wallet_nonce":"0"}' | noctium deploy --authority 1 dev-owner 3<&0 </dev/tty
printf '%s\n' '{"recipient":"7","amount":"100","sequence":"1"}' | noctium call mint 3<&0 </dev/tty
```

Edit one or more entry bodies in Contract.lean. Run these commands in the same directory.

```sh
noctium upgrade --authority 1 dev-owner
noctium read
```

The prompt lists changed operations, old and new verifier digests, resulting authority, counter, transaction and DUST cost. When an operation takes or answers other values than before, the prompt also says `CALLER INTERFACE CHANGED` and names each change, for example `mint input amount: UInt 32 became UInt 16`. The upgrade is still possible. Check every program that calls the contract. A wider number or another order of named inputs may need no change there. The check compares inputs and answers, not rules: a new rule can refuse a call that passed before, and only you can judge that. Type `yes` to dispatch. With no verifier difference the command stops before dispatch. Restore the recorded source before calling again.

The development owner is public. Anyone who knows the development setup has the same signing power. Use only local test assets. An owner has the power to replace every rule, including rules about moving coins and writing sealed fields. Choose `deploy --authority locked` for a contract nobody changes. The deployment command also accepts explicit public committees. This upgrade command supports only the single development owner. Handovers, locking after deployment and multiple signers are outside this slice.

## Which changes fit

The [project adapter](../../runtime/src/localnet_store/live_project.rs) compares the raw JSON values from every compiled plan, including the target and profile, state layout, ordered state declarations and constructor. The target file, contract name, opaque byte codec, operation names and private cell names and types must also agree. Keep the same declarations or use `deploy --new --authority ...` to archive the session and start a separate contract. A changed verifier alone never runs the constructor again. Equal types cannot establish equal meanings. Check units, commitments and the interpretation of earlier values before approving.

The [planner](../../runtime/src/proof/project_target.rs) authenticates the original deployment and latest committed attempt, checks the finalized operation map and complete authority including counter, decodes current fields and checks sealed values against deployment. New keys must derive from their circuits. One signed maintenance action removes all changed keys and inserts all replacements. The expected state copies the finalized data and balance, including earlier map writes and coin movements. The counter advances once. The maximum unsigned 32-bit counter has no successor. The project journal needs every prior revision and holds at most 256 attempts, including deployment and calls. Even without calls, one deployment leaves room for at most 255 upgrades.

Ledger 10 signs the contract address, updates and counter. The signature excludes the network, stored data and transaction expiry. A disclosed signature stays usable until the counter changes. A refused transaction still risks a fee. See the [ledger update rules](https://github.com/midnightntwrk/midnight-ledger/blob/e95ea686c5c586be7607af360b24f8e296cf6114/ledger/src/semantics.rs#L1624-L1740).

## Recovery and recheck

The [session writer](../../runtime/src/localnet_store/project_session.rs) holds the project lock through approval and settlement. The new public bundle is retained before submission. A pending attempt blocks another write. Run `noctium read` after interruption. Recovery cancels a prepared attempt, observes a possibly sent transaction and resumes the private journal commit after full acceptance. Only then does the revision list advance. Recovery never resubmits the update. A failed or partial outcome follows the same reconciliation rules as a call.

For a deployed project or portable pack, `noctium report <project> --check <report.json>` requires the managed local node and the proving parameters. After the local evidence matches, the command uses the same compiled files as replay, checks the assembly inputs against the reviewed source, target profile, operation list, plans and circuits, derives the operation keys and reads the report address at a finalized block. Every operation, the owner list in order, threshold and counter must match. Replacing a key and putting the old key back still advances the counter. The result names the observed block. A later block might differ. The check does not replay the historical deployment transactions, verify business meaning or inspect private values. Reports without a deployment still check offline.

[The live exercise](../../tests/project-upgrade.py) requires a running project node and built tools. The treasury deposits 17 unshielded units, upgrades, spends 7 back to itself and checks the balance again. The token exercise changes two operations after a map write and checks the original report before replacement, after replacement and after restoration. The journal fault tests cover interrupted writes separately. Only a live ledger run provides contract evidence.
