import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/root-fixed-byte-record-map.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'root-fixed-byte-record-map-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/RootFixedByteRecordMap.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { ContractState, createCircuitContext, createConstructorContext, dummyContractAddress } = await import(
    pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href,
  );
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(createConstructorContext(null, wallet));
  const tag = new Uint8Array([7]);
  const firstId = new Uint8Array(33).fill(3);
  const lateId = new Uint8Array(firstId);
  lateId[32] = 4;
  const firstValue = 101n;
  const lateValue = 303n;
  const contextFor = (circuitId, state) => createCircuitContext({
    circuitId, contractAddress: dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: state, privateState: null,
  });
  const stateOf = context => context.callContext.currentQueryContext.state;
  const stateBytes = state => {
    const snapshot = new ContractState();
    snapshot.data = state;
    return Buffer.from(snapshot.serialize());
  };

  const initial = currentContractState.data;
  assert.equal(ledger(initial).memos.size(), 0n);
  const key = id => ({ tag, id });
  const inserted = await contract.circuits.insertPair(
    contextFor('insertPair', initial), tag, firstId, lateId, firstValue, lateValue,
  );
  assert.deepEqual(inserted.result, []);
  const insertPairState = stateOf(inserted.context);
  const insertedMemos = ledger(insertPairState).memos;
  assert.equal(insertedMemos.size(), 2n);
  const compareBytes = (left, right) => {
    for (let index = 0; index < Math.min(left.length, right.length); index += 1) {
      if (left[index] !== right[index]) return left[index] - right[index];
    }
    return left.length - right.length;
  };
  const recordMapPageEntries = [...insertedMemos]
    .map(([recordKey, value]) => ({
      key: {
        tag: { kind: 'bytes', values: Array.from(recordKey.tag) },
        id: { kind: 'bytes', values: Array.from(recordKey.id) },
      },
      value: value.toString(),
    }))
    .sort((left, right) => compareBytes(left.key.tag.values, right.key.tag.values)
      || compareBytes(left.key.id.values, right.key.id.values));
  const firstIdBytes = Array(33).fill(3);
  const lateIdBytes = [...Array(32).fill(3), 4];
  assert.deepEqual(recordMapPageEntries, [
    {
      key: {
        tag: { kind: 'bytes', values: [7] },
        id: { kind: 'bytes', values: firstIdBytes },
      },
      value: firstValue.toString(),
    },
    {
      key: {
        tag: { kind: 'bytes', values: [7] },
        id: { kind: 'bytes', values: lateIdBytes },
      },
      value: lateValue.toString(),
    },
  ]);
  const absentId = new Uint8Array(firstId);
  absentId[32] = 5;
  assert.equal(insertedMemos.member(key(firstId)), true);
  assert.equal(insertedMemos.lookup(key(firstId)), firstValue);
  assert.equal(insertedMemos.member(key(lateId)), true);
  assert.equal(insertedMemos.lookup(key(lateId)), lateValue);
  assert.equal(insertedMemos.member(key(absentId)), false);
  assert.throws(() => insertedMemos.lookup(key(absentId)));

  const beforeRejected = stateBytes(insertPairState);
  const submitted = contextFor('update', insertPairState);
  await assert.rejects(
    async () => contract.circuits.update(submitted, tag, firstId.slice(0, 32), lateId, firstValue, lateValue),
    /type error: update argument 2 .*expected value of type Bytes<33>/,
  );
  assert.deepEqual(stateBytes(stateOf(submitted)), beforeRejected, 'rejection changed the submitted query state');
  assert.deepEqual(stateBytes(insertPairState), beforeRejected, 'rejection changed the two-entry predecessor');

  const beforeUpdate = stateBytes(insertPairState);
  const updated = await contract.circuits.update(
    contextFor('update', insertPairState), tag, firstId, lateId, firstValue, lateValue,
  );
  const state = stateOf(updated.context);
  assert.notDeepEqual(stateBytes(state), beforeUpdate, 'valid update must change ledger bytes');
  assert.deepEqual(updated.result, [true, true, firstValue, lateValue, false, true, lateValue]);
  const memos = ledger(state).memos;
  assert.equal(memos.size(), 1n);
  assert.equal(memos.member(key(firstId)), false);
  assert.equal(memos.member(key(lateId)), true);
  assert.equal(memos.lookup(key(lateId)), lateValue);

  console.log(JSON.stringify({
    fixture: 'RootFixedByteRecordMap',
    compact: compilerVersion,
    runtime: runtimePackage.version,
    key: { tag: [7], firstId: '03'.repeat(33), lateId: '03'.repeat(32) + '04' },
    insertedValues: { first: firstValue.toString(), late: lateValue.toString() },
    outputs: {
      first: true,
      late: true,
      firstValueResult: firstValue.toString(),
      lateValueResult: lateValue.toString(),
      firstRemaining: false,
      lateRemaining: true,
      retained: lateValue.toString(),
    },
    remainingEntries: 1,
    wrongKeyWidthRejected: true,
    recordMapPageEntries,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
