# Preview wallet preparation

`wallet.mjs` creates a Noctium-only wallet and prints its public Preview address. It never prints the seed or connects to a network.

Install and run:

```sh
npm ci --prefix scripts/preview --ignore-scripts
node scripts/preview/wallet.mjs
```

The default wallet directory is `/private/tmp/noctium-preview-wallet`, with directory mode `0700` and seed mode `0600`. Set `NOCTIUM_WALLET_DIR` to a durable private directory before the first invocation if the wallet must survive temporary-directory cleanup. Reuse the same directory for every run. Do not copy the seed into the repository.

The faucet is <https://midnight-tmnight-preview.nethermind.dev/>. Submit the printed `mn_addr_preview` address and complete its CAPTCHA. The official procedure requires an unshielded address. After funding, NIGHT still needs registration for DUST generation before contract deployment. `wallet.mjs` does not register.

`wallet-full.mjs` reads the balances and registers DUST with the same seed:

```sh
node scripts/preview/wallet-full.mjs
node scripts/preview/wallet-full.mjs --register-dust
```

It pins Wallet SDK `3.0.0-rc.0` and `ledger-v10` `1.0.0-rc.2`, because the SDK asks for `1.0.0-rc.0`. It uses the SDK's fork schedule (Ledger 10 from protocol `3000000`) and contacts the public Preview node and indexer. It has a prover for Ledger 10 only, so it cannot register DUST while Preview still runs Ledger 9. An empty `balances` object means no confirmed unshielded tokens.

The first command only synchronizes and prints the balances. The second submits registration only when funded unregistered NIGHT UTXOs exist, after the SDK estimates the fee and waits for enough retroactive DUST. Keep a local proof server running, with `NOCTIUM_PROOF_SERVER` set if its URL differs from `http://127.0.0.1:16300`. The Preview wallet must finish its full history sync before registration. On 2026-11-16, with Wallet SDK 2.0.0, the empty project wallet reached protocol `2001100`, with zero NIGHT and DUST. Registration and deployment were not attempted.

The same code runs on the [local Ledger 10 stack](../localnet10/README.md), without a public network:

```sh
npm ci --prefix scripts/preview --ignore-scripts
node scripts/localnet10/stack.mjs run node scripts/preview/wallet-local.mjs
```

`wallet-local.mjs` makes a new identity in memory, funds it from the public genesis wallet, registers its NIGHT for DUST and waits until DUST is available. It also checks that a wallet without NIGHT and a wallet with registered NIGHT register nothing. On 2026-12-24 this passed on `midnight-node` `3.0.0-beta.1` at protocol `3000000`. The genesis identity is published. Never use it on Preview or another public network.

Sources: [Preview endpoints](https://docs.midnight.network/relnotes/network), [funding and DUST registration](https://docs.midnight.network/guides/acquire-tokens), and [Wallet SDK 3.0.0-rc.0](https://github.com/midnightntwrk/midnight-wallet/releases/tag/%40midnightntwrk%2Fwallet-sdk%403.0.0-rc.0). Some funding-guide code examples pin older SDK versions. Use the installed interfaces rather than copying those examples unchanged.

Read-only readiness checks use the existing project wallet without creating a seed, registering DUST, or submitting transactions:

```sh
node scripts/preview/preflight.mjs --toolkit-identity --artifacts /path/to/compiled/contract
```

The preflight checks Preview RPC and indexer connectivity, loopback proof-server health, key artifact presence, the existing wallet's exact NIGHT asset balance and DUST balance. The optional toolkit identity check mounts the seed file read-only into the pinned toolkit with networking disabled and compares only its public unshielded address against the SDK address. The secret never enters host command arguments or output. Docker access is required for this optional check. The overall operation has a 120 second deadline.

On 2026-11-16, with Wallet SDK 2.0.0 and Ledger 9, the preflight verified matching SDK/toolkit addresses, synchronized the full wallet to protocol `2001100`, and observed no confirmed NIGHT and zero DUST. [The public result](../../docs/development/preview-preflight-2026-11-16.json) records the checks. It is a historical result, and no preflight has run against the current target. Funding must precede DUST registration and generation. Preview transaction building, fee estimation, submission, and receipt verification still need to run with the funded identity. A successful health check or positive balance does not establish successful deployment.

Toolkit root seeds and SDK master seeds both enter BIP32 derivation. The reviewed native [HD helper](https://github.com/midnightntwrk/midnight-node/blob/2d855f597c6b4de9630cab69d8b55ad39d71663a/ledger/helpers/unsafe/src/ledger_9/wallet/hd.rs) places Schnorr NIGHT at `m/44'/2400'/0'/0/0`, DUST at role 2, and Zswap at role 3. The installed SDK follows the same default account and role paths. On 2026-12-24 the SDK and the toolkit image of `midnight-node` `3.0.0-beta.1` gave the same address for a throwaway seed, without a network. The pinned-image public-address comparison verifies the NIGHT identity rather than assuming compatibility from similar APIs.
