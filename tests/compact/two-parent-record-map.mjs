import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeDirectoryArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectoryArgument,
  'usage: node tests/compact/two-parent-record-map.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
  /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimeDirectoryArgument);
const packageJson = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(packageJson.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(packageJson.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1615-two-parent-record-map-'));
try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, [
    '--feature-ledger-10', '--skip-zk', join(projectRoot, 'tests/compact/TwoParentRecordMap.compact'), generated,
  ]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const owner = byte => new Uint8Array(32).fill(byte);
  const first = owner(1);
  const other = owner(2);
  const absent = owner(3);
  const group = owner(10);
  const siblingGroup = owner(11);
  const missingGroup = owner(12);
  const key = { active: true, amount: 513n };
  let state = (await contract.initialState(runtime.createConstructorContext(null, wallet)))
    .currentContractState.data;
  const contextFor = name => runtime.createCircuitContext({
    circuitId: name, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: state, privateState: null,
  });
  const invoke = async (name, ...args) => {
    const { context, result } = await contract.circuits[name](contextFor(name), ...args);
    state = context.callContext.currentQueryContext.state;
    return result;
  };
  const bucket = (o, g) => ledger(state).memos.lookup(o).lookup(g);
  const stateBytes = value => {
    const contractState = new runtime.ContractState();
    contractState.data = value;
    return Buffer.from(contractState.serialize());
  };

  await invoke('setup', first, group);
  await invoke('setup', first, siblingGroup);
  await invoke('setup', other, group);
  assert.equal(bucket(first, group).member(key), false);
  await invoke('upsert', first, siblingGroup, true, 513n, true, 22n, true);
  await invoke('upsert', other, group, true, 513n, true, 99n, true);
  const sibling = bucket(first, siblingGroup).lookup(key);
  const otherOwner = bucket(other, group).lookup(key);
  assert.deepEqual(sibling, { accepted: true, code: 22n });
  assert.deepEqual(otherOwner, { accepted: true, code: 99n });

  const beforeInactive = stateBytes(state);
  assert.deepEqual(await invoke('defaultMemo', first, group, true, 513n, false), [false, false]);
  assert.deepEqual(await invoke('upsert', first, group, true, 513n, true, 41n, false),
    [false, false]);
  assert.deepEqual(stateBytes(state), beforeInactive);

  const beforeDefault = stateBytes(state);
  assert.deepEqual(await invoke('defaultMemo', first, group, true, 513n, true), [false, true]);
  assert.notDeepEqual(stateBytes(state), beforeDefault, 'accepted default insert must change ledger bytes');
  assert.deepEqual(bucket(first, group).lookup(key), { accepted: false, code: 0n });
  assert.deepEqual(await invoke('inspect', first, group, true, 513n), [true, false, 0n]);
  const beforeOverwrite = stateBytes(state);
  assert.deepEqual(await invoke('upsert', first, group, true, 513n, true, 41n, true),
    [true, true]);
  assert.notDeepEqual(stateBytes(state), beforeOverwrite, 'overwrite must change ledger bytes');
  assert.deepEqual(await invoke('inspect', first, group, true, 513n), [true, true, 41n]);
  assert.deepEqual(bucket(first, group).lookup(key), { accepted: true, code: 41n });
  assert.deepEqual(bucket(first, siblingGroup).lookup(key), sibling);
  assert.deepEqual(bucket(other, group).lookup(key), otherOwner);

  const beforeInvalid = stateBytes(state);
  await assert.rejects(() => invoke('inspect', first, group, true, 514n));
  const missingParents = [
    [absent, group, () => ledger(state).memos.member(absent), /tried to idx, only map, array, and bmt are supported/],
    [first, missingGroup, () => ledger(state).memos.lookup(first).member(missingGroup),
      /attempted to check membership, only map is supported/],
  ];
  for (const [ownerKey, groupKey, parentExists, diagnostic] of missingParents) {
    const beforeRejected = stateBytes(state);
    const submitted = contextFor('defaultMemo');
    await assert.rejects(async () =>
      contract.circuits.defaultMemo(submitted, ownerKey, groupKey, true, 513n, true), diagnostic);
    assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), beforeRejected);
    assert.deepEqual(stateBytes(state), beforeRejected);
    assert.equal(parentExists(), false);
    assert.deepEqual(bucket(first, siblingGroup).lookup(key), sibling);
    assert.deepEqual(bucket(other, group).lookup(key), otherOwner);
  }
  for (const [ownerKey, groupKey, parentExists] of missingParents) {
    const beforeRejected = stateBytes(state);
    const submitted = contextFor('upsert');
    await assert.rejects(async () =>
      contract.circuits.upsert(submitted, ownerKey, groupKey, true, 513n, true, 41n, true));
    assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), beforeRejected);
    assert.deepEqual(stateBytes(state), beforeRejected);
    assert.equal(parentExists(), false);
  }
  assert.deepEqual(stateBytes(state), beforeInvalid);
  console.log('Compact 0.38.0 matched two-parent record default, overwrite and strict read');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
