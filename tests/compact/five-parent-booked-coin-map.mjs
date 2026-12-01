import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeDirectoryArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectoryArgument,
  'usage: node tests/compact/five-parent-booked-coin-map.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
  /^0\.36\.1 \(7fa3a117c/);
const runtimeDirectory = resolve(runtimeDirectoryArgument);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtimePackage.version, '0.21.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1616-five-parent-map-'));

try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, [
    '--skip-zk', join(projectRoot, 'tests/compact/FiveParentBookedCoinMap.compact'), generated,
  ], { encoding: 'utf8', timeout: 180_000 });
  assert.equal(compile.error, undefined,
    `pinned Compact compilation failed to start or exceeded 180 seconds: ${compile.error}`);
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);

  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const own = '07'.repeat(32);
  const selectedOwner = new Uint8Array(32).fill(1);
  const siblingOwner = new Uint8Array(32).fill(2);
  const absentOwner = new Uint8Array(32).fill(3);
  const group = new Uint8Array(32).fill(9);
  const selectedKey = new Uint8Array(32).fill(3);
  const siblingKey = new Uint8Array(32).fill(4);
  const recipient = new Uint8Array(32).fill(7);
  const wrongRecipient = new Uint8Array(32).fill(10);
  const coin = nonce => ({
    nonce: new Uint8Array(32).fill(nonce),
    color: new Uint8Array(32).fill(8),
    value: 5n,
  });
  let state = (await contract.initialState(runtime.createConstructorContext(null, wallet)))
    .currentContractState.data;
  const contextFor = name => runtime.createCircuitContext({
    circuitId: name, contractAddress: own, coinPublicKeyOrZswapState: wallet,
    contractState: state, privateState: null,
  });
  const mapAt = owner => ledger(state).coins.lookup(owner).lookup(group).lookup(group)
    .lookup(group).lookup(group);
  const stateBytes = value => {
    const contractState = new runtime.ContractState();
    contractState.data = value;
    return Buffer.from(contractState.serialize());
  };
  const setup = async owner => {
    const { context } = await contract.circuits.setup(contextFor('setup'), owner, group);
    state = context.callContext.currentQueryContext.state;
  };
  const invoke = (owner, key, value, book = true, address = recipient) =>
    contract.circuits.store(contextFor('store'), owner, group, key, value, book, address);
  const store = async (owner, key, value) => {
    const { context } = await invoke(owner, key, value);
    assert.equal(context.callContext.currentZswapLocalState.outputs.length, 1);
    assert.equal(context.callContext.currentZswapLocalState.currentIndex, 1n);
    state = context.callContext.currentQueryContext.state;
  };

  await setup(selectedOwner);
  await setup(siblingOwner);
  await store(siblingOwner, siblingKey, coin(20));
  const sibling = mapAt(siblingOwner).lookup(siblingKey);
  assert.deepEqual(sibling, { ...coin(20), mt_index: 0n });
  await store(selectedOwner, selectedKey, coin(30));
  assert.deepEqual(mapAt(selectedOwner).lookup(selectedKey), { ...coin(30), mt_index: 0n });
  assert.deepEqual(mapAt(siblingOwner).lookup(siblingKey), sibling);
  await store(selectedOwner, selectedKey, coin(31));
  assert.deepEqual(mapAt(selectedOwner).lookup(selectedKey), { ...coin(31), mt_index: 0n });
  assert.deepEqual(mapAt(siblingOwner).lookup(siblingKey), sibling);
  assert.equal(mapAt(selectedOwner).member(selectedKey), true);

  const beforeFailure = stateBytes(state);
  for (const [owner, book, address] of [
    [selectedOwner, false, recipient],
    [selectedOwner, true, wrongRecipient],
    [absentOwner, true, recipient],
  ]) {
    const failed = contextFor('store');
    await assert.rejects(contract.circuits.store(
      failed, owner, group, selectedKey, coin(32), book, address,
    ));
    assert.deepEqual(stateBytes(failed.callContext.currentQueryContext.state), beforeFailure);
  }
  assert.deepEqual(mapAt(siblingOwner).lookup(siblingKey), sibling);
  console.log('Compact 0.36.1 matched five-parent booked insertion and same-key overwrite at index 0');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
