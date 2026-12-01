import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/ordinary-indexed-reset.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
  /^0\.36\.1 \(7fa3a117c/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtimePackage.version, '0.21.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments/1618');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'compact-ordinary-indexed-'));

try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, [
    '--skip-zk', join(projectRoot, 'tests/compact/OrdinaryIndexedReset.compact'), generated,
  ]);
  const runtimeLink = join(generated, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const key = '00'.repeat(32);
  const owner = new Uint8Array(32).fill(7);
  const adjacent = new Uint8Array(32).fill(8);
  const hash = new Uint8Array(32).fill(1);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, key));
  let state = currentContractState.data;
  const invoke = (name, ...args) => contract.circuits[name](runtime.createCircuitContext({
    circuitId: name, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: key, contractState: state, privateState: null,
  }), ...args);
  const apply = async (name, ...args) => {
    state = (await invoke(name, ...args)).context.callContext.currentQueryContext.state;
  };
  const snapshot = (who) => {
    const tree = ledger(state).ordinary.lookup(who);
    return { root: tree.root().field.toString(), cursor: tree.firstFree().toString() };
  };
  const stateBytes = () => {
    const contractState = new runtime.ContractState();
    contractState.data = state;
    return Buffer.from(contractState.serialize());
  };

  await apply('setup', owner);
  await apply('setup', adjacent);
  await apply('seedAdjacent', adjacent, 9n);
  const adjacentBefore = {
    root: '32523408379149808358889668876048890612289254413277665160154548678954358565515',
    cursor: '1',
  };
  assert.deepEqual(snapshot(adjacent), adjacentBefore);
  const initialBytes = stateBytes();
  const steps = [
    ['sparseHash', [owner, 3n, hash],
      '10452680645904796123390721677728708388797954792558339208556227626794351905918'],
    ['overwrite', [owner, 3n, 256n],
      '42461770989093077189077489492328073742759247043559568169565801638199728456676'],
    ['defaultIndex', [owner, 3n],
      '47354459476585361182113146871063476059659029307970663891983824495447019402387'],
  ];
  let previousRoot = '0';
  for (const [name, args, root] of steps) {
    await apply(name, ...args);
    assert.deepEqual(snapshot(owner), { root, cursor: '4' });
    assert.deepEqual(snapshot(adjacent), adjacentBefore);
    assert.deepEqual((await invoke('inspect', owner, { field: BigInt(root) })).result, [true, true]);
    assert.deepEqual((await invoke('inspect', owner, { field: BigInt(previousRoot) })).result,
      [false, true]);
    previousRoot = root;
  }

  const beforeInvalid = stateBytes();
  await assert.rejects(async () => invoke('sparseHash', owner, 4n, hash));
  assert.deepEqual(stateBytes(), beforeInvalid);
  assert.deepEqual(snapshot(adjacent), adjacentBefore);

  await apply('fullReset', owner);
  assert.deepEqual(snapshot(owner), { root: '0', cursor: '0' });
  assert.deepEqual(snapshot(adjacent), adjacentBefore);
  assert.deepEqual(stateBytes(), initialBytes);
  assert.deepEqual((await invoke('inspect', owner, { field: 0n })).result, [true, false]);
  assert.deepEqual((await invoke('inspect', owner, { field: BigInt(previousRoot) })).result,
    [false, false]);
  console.log(JSON.stringify({ steps: steps.map(([name, , root]) => ({ name, root })),
    adjacent: adjacentBefore, reset: snapshot(owner) }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
