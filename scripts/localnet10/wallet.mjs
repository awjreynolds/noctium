import { randomBytes } from 'node:crypto';
import { fileURLToPath } from 'node:url';
import { buildWallet } from '../preview/wallet-full.mjs';
import { deriveIdentity, unshieldedAddress } from '../preview/wallet.mjs';
import { checkGenesis, endpoints, graphql, height, rpc, waitFor } from './stack.mjs';

export const NIGHT = '0'.repeat(64);
export const genesis = Buffer.alloc(32);
genesis[31] = 1;
const amount = 1_000_000n;
const network = {
  networkId: 'undeployed',
  relayURL: new URL(endpoints.nodeWs),
  indexerClientConnection: { indexerHttpUrl: endpoints.indexer, indexerWsUrl: endpoints.indexerWs },
};

export async function open(master) {
  const identity = deriveIdentity(master, network.networkId);
  const wallet = await buildWallet(identity, network, new URL(endpoints.proof));
  await wallet.start(identity.seeds);
  return { ...identity, wallet };
}

const total = (balances) => Object.values(balances).reduce((sum, value) => sum + value, 0n);

export async function settled(identifier) {
  const query = `query($id: HexEncoded!) { transactions(offset: {identifier: $id}) {
    hash protocolVersion block { height hash }
    ... on RegularTransaction { transactionResult { status } } } }`;
  const [found] = await waitFor(async () => {
    const { transactions } = await graphql(query, { id: identifier });
    return transactions.length ? transactions : undefined;
  }, 'the transaction in the indexer');
  if (found.transactionResult.status !== 'SUCCESS') throw new Error(`Transaction ended as ${found.transactionResult.status}`);
  await waitFor(async () => await height(await rpc('chain_getFinalizedHead')) >= found.block.height, 'finality');
  if (await rpc('chain_getBlockHash', [found.block.height]) !== `0x${found.block.hash.replace(/^0x/, '')}`)
    throw new Error('The indexed block is not the one of the node');
  return { identifier, ...found };
}

export async function send({ wallet, keystore }, transfer) {
  const recipe = await wallet.transferTransaction([transfer], { ttl: new Date(Date.now() + 30 * 60_000) });
  const signed = await wallet.signRecipe(recipe, keystore.signDataAsync);
  const finalized = await wallet.finalizeRecipe(signed);
  return { kind: transfer.type, ...await settled(await wallet.submitTransaction(finalized)) };
}

export function fundingTarget([command, networkId, address, ...extra]) {
  if (command !== 'fund' || !address || extra.length)
    throw new Error('Usage: node scripts/localnet10/wallet.mjs fund undeployed ADDRESS');
  if (networkId !== network.networkId) throw new Error('Funding requires undeployed');
  return unshieldedAddress(address, network.networkId);
}

async function fund(receiverAddress) {
  checkGenesis(await rpc('chain_getBlockHash', [0]));
  const sender = await open(genesis);
  try {
    await sender.wallet.waitForSyncedState();
    const night = 1_000_000_000_000n;
    const sent = await send(sender, { type: 'unshielded', outputs: [{ type: NIGHT, receiverAddress, amount: night }] });
    console.log(JSON.stringify({ networkId: network.networkId, night: String(night), sent,
      next: 'Register the received NIGHT for DUST generation in the receiving wallet and wait for DUST to accrue.' }));
  } finally {
    await sender.wallet.stop();
  }
}

async function main() {
  if (process.argv.length > 2) return fund(fundingTarget(process.argv.slice(2)));
  const sender = await open(genesis);
  const receiver = await open(randomBytes(32));
  try {
    const before = await sender.wallet.waitForSyncedState();
    const empty = await receiver.wallet.waitForSyncedState();
    if (total(empty.unshielded.balances) + total(empty.shielded.balances) !== 0n) throw new Error('Receiver is not empty');
    const sent = [await send(sender, { type: 'unshielded',
      outputs: [{ type: NIGHT, receiverAddress: empty.unshielded.address, amount }] })];
    const [token] = Object.entries(before.shielded.balances).find(([, value]) => value >= amount) ?? [];
    if (token) sent.push(await send(sender, { type: 'shielded',
      outputs: [{ type: token, receiverAddress: empty.shielded.address, amount }] }));
    const after = await waitFor(async () => {
      const state = await receiver.wallet.waitForSyncedState();
      return state.unshielded.balances[NIGHT] === amount && (!token || state.shielded.balances[token] === amount) && state;
    }, 'the amounts in the receiving wallet');
    console.log(JSON.stringify({
      protocolVersion: before.activeProtocolVersion, senderBefore: { unshielded: before.unshielded.balances,
        shielded: before.shielded.balances, dust: before.dust.balance(new Date()) },
      sent, received: { unshielded: after.unshielded.balances, shielded: after.shielded.balances },
    }, (_key, value) => typeof value === 'bigint' ? value.toString() : value, 2));
  } finally {
    await Promise.all([sender.wallet.stop(), receiver.wallet.stop()]);
  }
}

if (process.argv[1] === fileURLToPath(import.meta.url)) await main();
