import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/nested-record-set-reset.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'nested-record-set-reset-'));

try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', join(root, 'tests/compact/NestedRecordSetReset.compact'), generated]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const ownerA = new Uint8Array(32).fill(0x11);
  const ownerB = new Uint8Array(32).fill(0x22);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  const context = (name, state) => runtime.createCircuitContext({
    circuitId: name, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: state, privateState: null,
  });
  const call = async (state, name, ...args) => {
    const { result, context: next } = await contract.circuits[name](context(name, state), ...args);
    return { result, state: next.callContext.currentQueryContext.state };
  };
  const stateBytes = state => {
    const copy = new runtime.ContractState();
    copy.data = state;
    return Buffer.from(copy.serialize());
  };
  const snapshot = state => {
    const buckets = ledger(state).buckets;
    const values = owner => [...buckets.lookup(owner)]
      .map(({ active, amount }) => `${active}:${amount}`).sort();
    return {
      owners: buckets.size().toString(),
      initializedA: buckets.member(ownerA),
      a: values(ownerA), b: values(ownerB),
      countA: buckets.lookup(ownerA).size().toString(),
      countB: buckets.lookup(ownerB).size().toString(),
    };
  };
  let state = currentContractState.data;
  for (const owner of [ownerA, ownerB]) state = (await call(state, 'initOwner', owner)).state;
  for (const [owner, active, amount] of [
    [ownerA, true, 513n], [ownerA, false, 513n], [ownerB, true, 514n],
  ]) state = (await call(state, 'seed', owner, active, amount)).state;
  const seeded = snapshot(state);
  assert.deepEqual(seeded, {
    owners: '2', initializedA: true, a: ['false:513', 'true:513'],
    b: ['true:514'], countA: '2', countB: '1',
  });
  const disabledA = await call(state, 'resetSelected', ownerA, false, true, 513n);
  assert.deepEqual(disabledA.result, [true, 2n]);
  assert.deepEqual(snapshot(disabledA.state), seeded);
  const disabledB = await call(disabledA.state, 'resetSelected', ownerB, false, true, 514n);
  assert.deepEqual(disabledB.result, [true, 1n]);
  assert.deepEqual(snapshot(disabledB.state), seeded);
  const cleared = await call(disabledB.state, 'resetSelected', ownerA, true, true, 513n);
  assert.deepEqual(cleared.result, [false, 0n]);
  const clearedSnapshot = snapshot(cleared.state);
  assert.deepEqual(clearedSnapshot, {
    owners: '2', initializedA: true, a: [], b: ['true:514'], countA: '0', countB: '1',
  });
  const absent = await call(cleared.state, 'resetSelected', ownerA, false, false, 513n);
  assert.deepEqual(absent.result, [false, 0n]);
  assert.deepEqual(snapshot(absent.state), clearedSnapshot);
  const reinserted = await call(absent.state, 'seed', ownerA, true, 515n);
  const finalSnapshot = snapshot(reinserted.state);
  assert.deepEqual(finalSnapshot, {
    owners: '2', initializedA: true, a: ['true:515'], b: ['true:514'],
    countA: '1', countB: '1',
  });
  const beforeRejected = stateBytes(reinserted.state);
  const submitted = context('resetSelected', reinserted.state);
  await assert.rejects(
    async () => contract.circuits.resetSelected(submitted, new Uint8Array(31).fill(0x11), true, true, 515n),
    /type error: resetSelected argument 1 .*expected value of type Bytes<32>/,
  );
  assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), beforeRejected,
    'wrong-width reset changed the submitted query state');
  assert.deepEqual(stateBytes(reinserted.state), beforeRejected, 'wrong-width reset changed the predecessor');
  assert.deepEqual(snapshot(reinserted.state), finalSnapshot);

  const validReset = await call(reinserted.state, 'resetSelected', ownerA, true, true, 515n);
  assert.deepEqual(validReset.result, [false, 0n]);
  assert.notDeepEqual(stateBytes(validReset.state), beforeRejected, 'valid reset must change ledger bytes');
  assert.deepEqual(snapshot(validReset.state), clearedSnapshot);

  console.log(JSON.stringify({ compiler, runtime: runtime.versionString,
    seeded, disabledA: ['true', '2'], disabledB: ['true', '1'],
    cleared: clearedSnapshot, clearedResult: ['false', '0'],
    reinserted: finalSnapshot, wrongWidthRejected: true }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
