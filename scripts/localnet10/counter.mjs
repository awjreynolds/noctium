// Deploy a counter with keys and proofs of the pinned rc.2 crates, refuse two bad proofs, and call it.
import { randomBytes } from 'node:crypto';
import { promisify } from 'node:util';
import { execFile, execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { ContractState } from '@midnightntwrk/ledger-v10';
import { checkout, graphql, nodeLog, params, rpc, waitFor } from './stack.mjs';
import { registerDust } from '../preview/wallet-full.mjs';
import { NIGHT, open, settled } from './wallet.mjs';

const here = `${checkout}/scripts/localnet10`;
const compactcSha256 = '82966099f0a6f09615636968de80397fb4c5443c91bec0ec05a42a4c7c7c1059';
const run = (command, args, options = {}) =>
  execFileSync(command, args, { cwd: checkout, stdio: ['ignore', 'inherit', 'inherit'], ...options });

/** The circuit as our own compiler wrote it, with the digest in its metadata. */
function compile(work) {
  run('lake', ['exe', 'noctium', 'compile', 'examples/midnight/Counter.lean', '--output', `${work}/noctium`]);
  const metadata = JSON.parse(readFileSync(`${work}/noctium/noctium.json`, 'utf8'));
  const [entry] = metadata.contracts.find(({ name }) => name === 'Counter').entrypoints;
  const file = `${work}/noctium/${entry.nativeCircuitFile}`;
  const { major, minor } = JSON.parse(readFileSync(file)).version;
  if (major !== 4 || minor !== 0)
    throw new Error(`The compiler wrote ZKIR ${major}.${minor} for ${metadata.target}. This stack needs ZKIR 4.0.`);
  console.log(`Noctium circuit: ${entry.nativeCircuitFile}, ZKIR ${major}.${minor}, used unchanged`);
  return { file, sha256: entry.nativeCircuitSha256 ?? '' };
}

function prepare() {
  mkdirSync(`${checkout}/build/experiments/l10`, { recursive: true });
  const work = mkdtempSync(`${checkout}/build/experiments/l10/counter-`);
  const manifest = `${here}/counter/Cargo.toml`;
  const target = `${checkout}/build/experiments/l10/target`;
  run('cargo', ['+1.100.0', 'build', '--locked', '--manifest-path', manifest], { env: { ...process.env, CARGO_TARGET_DIR: target } });
  const sources = readFileSync(`${here}/counter/Cargo.lock`, 'utf8').matchAll(/git\+https:\/\/github\.com\/midnightntwrk\/([\w-]+)\?[^#"\s)]*#(\w{40})/g);
  for (const source of new Set([...sources].map(([, repository, commit]) => `${repository} ${commit}`))) console.log(source);
  const circuits = { compactc: { file: `${here}/counter/counter.compactc.zkir`, sha256: compactcSha256 }, noctium: compile(work) };
  writeFileSync(`${work}/run.json`, JSON.stringify({ program: `${target}/debug/localnet10-counter`, circuits }));
  return work;
}

const round = async (address) => {
  const bytes = Buffer.from((await rpc('midnight_contractState', [address])).replace(/^0x/, ''), 'hex');
  const [atom] = ContractState.deserialize(bytes).data.state.asArray()[0].asCell().value;
  return Number(`0x${Buffer.from(atom).reverse().toString('hex') || 0}`);
};

const rejections = async () =>
  [...(await nodeLog()).matchAll(/Rejected transaction \w+ from mempool: (.*)/g)].map(([, reason]) => reason.trim());

async function contract(name, { file: circuit, sha256 }, { program, work, chain, wallet, keystore }) {
  const files = `${work}/${name}-transactions`;
  run(program, [circuit, sha256, name === 'compactc' ? 'cached' : 'uncached', params, chain, files]);
  const address = readFileSync(`${files}/address`, 'utf8');
  const submit = async (file) => {
    const transaction = wallet.adoptTransaction(readFileSync(`${files}/${file}.tx`), 'Finalized');
    const options = { ttl: new Date(Date.now() + 30 * 60_000), tokenKindsToBalance: ['dust'] };
    const signed = await wallet.signRecipe(await wallet.balanceFinalizedTransaction(transaction, options), keystore.signDataAsync);
    const finalized = await wallet.finalizeRecipe(signed);
    const before = (await rejections()).length;
    try {
      return await wallet.submitTransaction(finalized);
    } catch (cause) {
      const reason = await waitFor(async () => (await rejections())[before], 'the reason of the refusal', 10);
      if (reason.endsWith('Malformed(InvalidProof)')) await wallet.revert(finalized, reason);
      throw new Error(`${name}: the node refused the ${file} transaction: ${reason}`, { cause });
    }
  };
  const expectRound = async (expected) => {
    const found = await round(address);
    if (found !== expected) throw new Error(`${name}: the counter is ${found}, not ${expected}`);
    return found;
  };
  const refused = async (file) => {
    const reason = await submit(file).then(() => 'none, it was accepted', (error) => error.message);
    if (!reason.endsWith('Malformed(InvalidProof)')) throw new Error(`${name}: ${file} proof, wrong outcome: ${reason}`);
    return reason;
  };
  const deployed = await settled(await submit('deploy'));
  const start = await expectRound(0);
  const altered = await refused('altered');
  const foreign = await refused('foreign');
  const unchanged = await expectRound(0);
  const called = await settled(await submit('call'));
  const end = await expectRound(1);
  console.log(JSON.stringify({ circuit: name, sha256, address, deployed: deployed.block, start, altered, foreign, unchanged, called: called.block, end }, null, 2));
}

async function submitAll(work) {
  const { program, circuits } = JSON.parse(readFileSync(`${work}/run.json`, 'utf8'));
  const chain = `${work}/chain.params`;
  const { block } = await graphql('{block{ledgerParameters}}');
  writeFileSync(chain, Buffer.from(block.ledgerParameters.replace(/^0x/, ''), 'hex'));
  const { wallet, keystore, address } = await open(randomBytes(32));
  try {
    const empty = await wallet.waitForSyncedState();
    if (empty.unshielded.balances[NIGHT] || empty.dust.balance(new Date())) throw new Error('Expected an empty wallet');
    const { stdout } = await promisify(execFile)(process.execPath, [`${here}/wallet.mjs`, 'fund', 'undeployed', address]);
    const { sent, night } = JSON.parse(stdout);
    await waitFor(async () => (await wallet.waitForSyncedState()).unshielded.balances[NIGHT] === BigInt(night), 'funding');
    const registration = await settled(await registerDust(wallet, keystore));
    const dust = await waitFor(async () => (await wallet.waitForSyncedState()).dust.balance(new Date()), 'DUST');
    console.log(JSON.stringify({ address, night, funding: sent.block, registration: registration.block, dust: String(dust) }));
    for (const [name, circuit] of Object.entries(circuits)) await contract(name, circuit, { program, work, chain, wallet, keystore });
  } finally { await wallet.stop(); }
}

const [mode, work] = process.argv.slice(2);
if (mode === 'submit') {
  await submitAll(work);
  process.exit(0);
}
if (mode) throw new Error('Usage: node scripts/localnet10/counter.mjs');
const directory = prepare();
const { status } = spawnSync(process.execPath,
  [`${here}/stack.mjs`, 'run', process.execPath, fileURLToPath(import.meta.url), 'submit', directory], { stdio: 'inherit' });
rmSync(directory, { recursive: true });
process.exit(status ?? 1);
