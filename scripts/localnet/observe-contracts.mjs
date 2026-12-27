import { callEntries } from './call-entries.mjs';
import { createHash } from 'node:crypto';
import { createRequire } from 'node:module';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { partialAddress } from './partial-call.mjs';

const addressTag = Buffer.from('midnight:contract-address[v2]:').toString('hex');
const [endpoint, genesis, after] = process.argv.slice(2);
if (!after) throw new Error('Usage: node observe-contracts.mjs ENDPOINT GENESIS AFTER_HEIGHT');
if (new URL(endpoint).hostname !== '127.0.0.1') {
  throw new Error('Expected a loopback development node');
}
const packages = process.env.NOCTIUM_WALLET_DEPENDENCIES
  ?? fileURLToPath(new URL('../preview/', import.meta.url));
const require = createRequire(join(resolve(packages), 'package.json'));
const { ApiPromise, WsProvider } = require('@polkadot/api');
const provider = new WsProvider(endpoint.replace(/^http/, 'ws'), 1000, {}, 20_000);
const api = await ApiPromise.create({ provider, noInitWarn: true });
const plain = (value) => value.replace(/^0x/, '');

async function contractState(address, blockHash) {
  const encoded = await provider.send('midnight_contractState', [address, blockHash]);
  const bytes = Buffer.from(plain(encoded), 'hex');
  const stateSha256 = createHash('sha256').update(bytes).digest('hex');
  return { contractAddress: address, stateBytes: bytes.length, stateSha256 };
}

function addressIn(record) {
  const [fields] = record.event.data.toJSON();
  const address = fields?.contractAddress ?? fields?.contract_address;
  return address && plain(address).replace(addressTag, '');
}

async function transactionsAt(height) {
  const blockHash = (await api.rpc.chain.getBlockHash(height)).toHex();
  const records = [...await (await api.at(blockHash)).query.system.events()]
    .filter((record) => record.phase.isApplyExtrinsic && record.event.section === 'midnight');
  const { block } = await api.rpc.chain.getBlock(blockHash);
  const found = [];
  for (const record of records) {
    const [fields] = record.event.data.toJSON();
    const extrinsicIndex = record.phase.asApplyExtrinsic.toNumber();
    const beside = records.filter((other) =>
      other.phase.asApplyExtrinsic.toNumber() === extrinsicIndex);
    const address = addressIn(record);
    const alone = record.event.method === 'TxPartialSuccess' && !beside.some(addressIn);
    if (!address && !alone) continue;
    const outcomes = beside.filter((other) =>
      ['TxApplied', 'TxPartialSuccess'].includes(other.event.method));
    if (outcomes.length !== 1) throw new Error(`Block ${height} has no single outcome`);
    const transactionId = plain(fields.txHash ?? fields.tx_hash);
    const target = address || partialAddress(block.extrinsics[extrinsicIndex], transactionId);
    const applied = record.event.method === 'ContractCall' && outcomes[0].event.method === 'TxApplied';
    found.push({
      event: record.event.method,
      outcome: outcomes[0].event.method,
      height,
      blockHash: plain(blockHash),
      extrinsicIndex,
      extrinsicHash: plain(block.extrinsics[extrinsicIndex].hash.toHex()),
      transactionId,
      ...applied && { entryPoints: callEntries(require('@midnightntwrk/ledger-v10'),
        block.extrinsics[extrinsicIndex].toHex(), transactionId, address) },
      ...await contractState(target, blockHash),
    });
  }
  return { hash: plain(blockHash), found };
}

try {
  const first = await api.rpc.chain.getBlockHash(0);
  if (plain(first.toHex()) !== genesis) throw new Error('Unexpected genesis');
  const finalized = await api.rpc.chain.getHeader(await api.rpc.chain.getFinalizedHead());
  const height = finalized.number.toNumber();
  const version = await api.rpc.state.getRuntimeVersion();
  const transactions = [];
  const blockHashes = {};
  for (let block = Number(after) + 1; block <= height; block++) {
    const { hash, found } = await transactionsAt(block);
    blockHashes[block] = hash;
    transactions.push(...found);
  }
  console.log(JSON.stringify({
    genesis,
    specVersion: version.specVersion.toNumber(),
    transactionVersion: version.transactionVersion.toNumber(),
    finalizedHeight: height,
    blockHashes,
    transactions,
  }));
} finally {
  await api.disconnect();
}
