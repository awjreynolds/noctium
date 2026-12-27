import { WalletFacade } from '@midnightntwrk/wallet-sdk/facade';
import { ShieldedWallet } from '@midnightntwrk/wallet-sdk/shielded';
import { DustWallet } from '@midnightntwrk/wallet-sdk/dust';
import { PublicKey, UnshieldedWallet } from '@midnightntwrk/wallet-sdk/unshielded';
import { NoOpTransactionHistoryStorage, ProtocolVersion } from '@midnightntwrk/wallet-sdk-abstractions';
import { distinctUntilChanged, map, throttleTime } from 'rxjs';
import { pathToFileURL } from 'node:url';
import { resolve } from 'node:path';
import { loadPreviewIdentity } from './wallet.mjs';
import { WebSocket } from 'ws';

export function localProofServerUrl(value = process.env.NOCTIUM_PROOF_SERVER ?? 'http://127.0.0.1:16300') {
  const url = new URL(value);
  if (!['http:', 'https:'].includes(url.protocol) || !['localhost', '127.0.0.1', '[::1]'].includes(url.hostname) || url.username || url.password) {
    throw new Error('Proof server must use loopback HTTP(S). Remote proving needs explicit authorization.');
  }
  return url;
}

export const preview = {
  networkId: 'preview',
  relayURL: new URL('wss://rpc.preview.midnight.network'),
  indexerClientConnection: {
    indexerHttpUrl: 'https://indexer.preview.midnight.network/api/v4/graphql',
    indexerWsUrl: 'wss://indexer.preview.midnight.network/api/v4/graphql/ws',
  },
};

export async function buildWallet({ seeds, keystore }, network, proofServer = localProofServerUrl()) {
  globalThis.WebSocket = WebSocket;
  return await WalletFacade.init({
    configuration: {
      ...network,
      forks: ProtocolVersion.NativeForkSchedule,
      provers: { v10: { kind: 'server', url: proofServer } },
      txHistoryStorage: new NoOpTransactionHistoryStorage(),
      costParameters: { additionalFeeOverhead: 0n, feeBlocksMargin: 5 },
    },
    shielded: (cfg) => ShieldedWallet(cfg).startWithSeed(seeds.shielded),
    unshielded: (cfg) => UnshieldedWallet(cfg).startWithPublicKey(PublicKey.fromKeyStore(keystore)),
    dust: (cfg) => DustWallet(cfg).startWithSeed(seeds.dust),
  });
}

export const unregisteredNight = ({ unshielded }) =>
  unshielded.availableCoins.filter((coin) => coin.meta?.registeredForDustGeneration !== true);

export async function registerDust(wallet, keystore) {
  const unregistered = unregisteredNight(await wallet.waitForSyncedState());
  if (unregistered.length === 0) return undefined;
  const { fee } = await wallet.estimateRegistration(unregistered);
  await wallet.waitForGeneratedDust(unregistered, fee, { timeoutMs: 60_000 });
  const recipe = await wallet.registerNightUtxosForDustGeneration(unregistered, keystore.getPublicKey(), keystore.signDataAsync);
  return await wallet.submitTransaction(await wallet.finalizeRecipe(recipe));
}

const text = (value) => JSON.stringify(value, (_key, item) => typeof item === 'bigint' ? item.toString() : item);

async function main() {
  const timeout = setTimeout(() => { console.error('Full wallet operation timed out after 120 seconds'); process.exit(2); }, 120_000);
  const identity = await loadPreviewIdentity();
  const wallet = await buildWallet(identity, preview);
  const progress = wallet.state().pipe(throttleTime(10_000), map((state) => text({
    stage: 'wallet-progress', synced: state.isSynced,
    shielded: state.shielded.progress, unshielded: state.unshielded.progress, dust: state.dust.progress,
  })), distinctUntilChanged()).subscribe((value) => console.log(value));
  try {
    await wallet.start(identity.seeds);
    const state = await wallet.waitForSyncedState();
    console.log(text({ synced: state.isSynced, protocolVersion: state.activeProtocolVersion,
      balances: state.unshielded.balances, dust: state.dust.balance(new Date()) }));
    if (process.argv.includes('--register-dust')) {
      const transactionId = await registerDust(wallet, identity.keystore);
      console.log(text(transactionId ? { registered: true, transactionId }
        : { registered: false, reason: 'No unregistered funded NIGHT UTXOs available' }));
    }
  } finally {
    clearTimeout(timeout);
    progress.unsubscribe();
    await wallet.stop();
  }
}

if (process.argv[1] && pathToFileURL(resolve(process.argv[1])).href === import.meta.url) await main();
