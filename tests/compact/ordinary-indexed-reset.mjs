import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/ordinary-indexed-reset.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimePath);
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
  /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments/1618');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'compact-ordinary-indexed-'));

try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, [
    '--feature-ledger-10', '--skip-zk', join(projectRoot, 'tests/compact/OrdinaryIndexedReset.compact'), generated,
  ]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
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
  const contextFor = name => runtime.createCircuitContext({
    circuitId: name, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: key, contractState: state, privateState: null,
  });
  const invoke = (name, ...args) => contract.circuits[name](contextFor(name), ...args);
  const apply = async (name, ...args) => {
    state = (await invoke(name, ...args)).context.callContext.currentQueryContext.state;
  };
  const snapshot = (who) => {
    const tree = ledger(state).ordinary.lookup(who);
    return { root: tree.root().field.toString(), cursor: tree.firstFree().toString() };
  };
  const stateBytes = (queryState) => {
    const contractState = new runtime.ContractState();
    contractState.data = queryState;
    return Buffer.from(contractState.serialize());
  };
  const inspect = async (root, expected) => {
    const predecessor = state;
    const before = stateBytes(predecessor);
    const inspection = await invoke('inspect', owner, { field: BigInt(root) });
    assert.deepEqual(inspection.result, expected);
    assert.deepEqual(stateBytes(predecessor), before, 'inspect mutated its predecessor state');
    assert.deepEqual(stateBytes(inspection.context.callContext.currentQueryContext.state), before,
      'inspect returned different ledger bytes');
  };

  await apply('setup', owner);
  await apply('setup', adjacent);
  await apply('seedAdjacent', adjacent, 9n);
  const adjacentBefore = {
    root: '32523408379149808358889668876048890612289254413277665160154548678954358565515',
    cursor: '1',
  };
  assert.deepEqual(snapshot(adjacent), adjacentBefore);
  const initialBytes = stateBytes(state);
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
    if (name === 'sparseHash') {
      assert.notDeepEqual(stateBytes(state), initialBytes, 'sparse write must change ledger bytes');
    }
    assert.deepEqual(snapshot(owner), { root, cursor: '4' });
    assert.deepEqual(snapshot(adjacent), adjacentBefore);
    await inspect(root, [true, true]);
    await inspect(previousRoot, [false, true]);
    previousRoot = root;
  }

  const beforeInvalid = stateBytes(state);
  const ownerBeforeInvalid = snapshot(owner);
  const submitted = contextFor('sparseHash');
  await assert.rejects(async () => contract.circuits.sparseHash(submitted, owner, 4n, hash),
    /structure bounds/);
  assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), beforeInvalid);
  assert.deepEqual(stateBytes(state), beforeInvalid);
  assert.deepEqual(snapshot(owner), ownerBeforeInvalid);
  assert.deepEqual(snapshot(adjacent), adjacentBefore);

  await apply('fullReset', owner);
  assert.deepEqual(snapshot(owner), { root: '0', cursor: '0' });
  assert.deepEqual(snapshot(adjacent), adjacentBefore);
  assert.deepEqual(stateBytes(state), initialBytes);
  await inspect('0', [true, false]);
  await inspect(previousRoot, [false, false]);
  console.log(JSON.stringify({ steps: steps.map(([name, , root]) => ({ name, root })),
    adjacent: adjacentBefore, reset: snapshot(owner) }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
