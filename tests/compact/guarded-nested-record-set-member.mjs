import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/guarded-nested-record-set-member.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimeArgument);
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(), /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1586-guarded-record-set-'));
try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc,
    ['--feature-ledger-10', '--skip-zk', join(root, 'tests/compact/GuardedNestedRecordSetMember.compact'), generated],
    { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const ownerA = new Uint8Array(32).fill(0x11);
  const ownerB = new Uint8Array(32).fill(0x22);
  const missing = new Uint8Array(32).fill(0x33);
  const context = (circuitId, state) => runtime.createCircuitContext({
    circuitId, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: state, privateState: null,
  });
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const stateBytes = (state) => {
    const snapshot = new runtime.ContractState();
    snapshot.data = state;
    return Buffer.from(snapshot.serialize());
  };
  const inspect = async (state, owner, active, amount, enabled) => {
    const before = stateBytes(state);
    const observed = await contract.circuits.inspect(context('inspect', state), owner, active, amount, enabled);
    assert.deepEqual(stateBytes(state), before, 'inspect changed the predecessor state');
    assert.deepEqual(stateBytes(observed.context.callContext.currentQueryContext.state), before,
      'inspect returned different ledger bytes');
    return observed;
  };
  const rejectMissingOwner = async (state) => {
    const before = stateBytes(state);
    const submitted = context('inspect', state);
    await assert.rejects(async () => contract.circuits.inspect(submitted, missing, true, 513n, true));
    assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), before,
      'rejected inspect changed the submitted query state');
    assert.deepEqual(stateBytes(state), before, 'rejected inspect changed the predecessor state');
  };
  const seed = async (state, owner, active, amount) =>
    contract.circuits.seed(context('seed', state), owner, active, amount);
  let state = currentContractState.data;
  assert.equal((await inspect(state, missing, true, 513n, false)).result, false);
  await rejectMissingOwner(state);
  const beforeFirstSeed = stateBytes(state);
  for (const [owner, active, amount] of [
    [ownerA, true, 513n], [ownerB, true, 513n], [ownerB, false, 514n],
  ]) {
    const next = await seed(state, owner, active, amount);
    assert.deepEqual(next.result, []);
    state = next.context.callContext.currentQueryContext.state;
    if (owner === ownerA) {
      assert.notDeepEqual(stateBytes(state), beforeFirstSeed, 'first seed must change ledger bytes');
    }
  }
  const recordList = (owner, value = state) => [...ledger(value).buckets.lookup(owner)]
    .map((record) => `${record.active}:${record.amount}`).sort();
  const snapshot = (value) => ({
    owners: ledger(value).buckets.size().toString(),
    a: recordList(ownerA, value), b: recordList(ownerB, value),
  });
  const expected = { owners: '2', a: ['true:513'], b: ['false:514', 'true:513'] };
  assert.deepEqual(snapshot(state), expected);
  for (const [owner, active, amount, present] of [
    [ownerA, true, 513n, true],
    [ownerA, false, 514n, false],
    [ownerA, true, 514n, false],
    [ownerB, true, 513n, true],
    [ownerB, false, 514n, true],
  ]) {
    const observed = await inspect(state, owner, active, amount, true);
    assert.equal(observed.result, present);
    assert.deepEqual(snapshot(observed.context.callContext.currentQueryContext.state), expected);
  }
  const skipped = await inspect(state, missing, true, 513n, false);
  assert.equal(skipped.result, false);
  assert.deepEqual(snapshot(skipped.context.callContext.currentQueryContext.state), expected);
  await rejectMissingOwner(state);
  assert.deepEqual(snapshot(state), expected);
  console.log(JSON.stringify({ fixture: 'guarded-nested-record-set-member',
    presentA: true, absentAWithSiblingPresent: false, presentB: true,
    disabledMissingOwner: false, enabledMissingOwnerRejected: true,
    stateUnchanged: true, owners: 2 }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
