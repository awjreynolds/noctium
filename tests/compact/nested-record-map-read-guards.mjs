import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/nested-record-map-read-guards.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compactVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compactVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const testsDirectory = dirname(fileURLToPath(import.meta.url));
const experiments = resolve(testsDirectory, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'nested-record-map-read-guards.'));

try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc,
    ['--feature-ledger-10', '--skip-zk', join(testsDirectory, 'NestedRecordMapReadGuards.compact'), generated],
    { encoding: 'utf8' });
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { ContractState, createCircuitContext, createConstructorContext, dummyContractAddress } =
    await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);

  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const address = dummyContractAddress();
  const { currentContractState } = await contract.initialState(createConstructorContext(null, wallet));
  const emptyOwner = new Uint8Array(32).fill(0x11);
  const populatedOwner = new Uint8Array(32).fill(0x22);
  const missingOwner = new Uint8Array(32).fill(0x33);
  const invoke = async (entrypoint, state, ...args) => contract.circuits[entrypoint](createCircuitContext({
    circuitId: entrypoint,
    contractAddress: address,
    coinPublicKeyOrZswapState: wallet,
    contractState: state,
    privateState: null,
  }), ...args);
  const nextState = ({ context }) => context.callContext.currentQueryContext.state;
  const stateBytes = data => {
    const snapshot = new ContractState();
    snapshot.data = data;
    return snapshot.serialize();
  };

  const state = nextState(await invoke('seed', currentContractState.data, emptyOwner, populatedOwner));
  const memos = ledger(state).memos;
  assert.equal(memos.size(), 2n);
  assert.equal(memos.lookup(emptyOwner).size(), 0n);
  assert.equal(memos.lookup(populatedOwner).lookup({ active: true, amount: 513n }), 17n);
  assert.equal(memos.lookup(populatedOwner).lookup({ active: false, amount: 513n }), 23n);
  const before = stateBytes(state);
  const observations = {};
  for (const [name, owner, enabled, empty, count] of [
    ['emptyEnabled', emptyOwner, true, true, 0n],
    ['populatedEnabled', populatedOwner, true, false, 2n],
    ['emptyInactive', emptyOwner, false, false, 0n],
    ['populatedInactive', populatedOwner, false, false, 0n],
    ['missingInactive', missingOwner, false, false, 0n],
  ]) {
    const call = await invoke('inspect', state, owner, enabled);
    assert.deepEqual(call.result, [empty, count], name);
    assert.deepEqual(stateBytes(nextState(call)), before, name);
    observations[name] = { empty, count: String(count) };
  }
  await assert.rejects(() => invoke('inspect', state, missingOwner, true));
  assert.deepEqual(stateBytes(state), before);

  console.log(JSON.stringify({
    compactVersion, runtime: runtimePackage.version, observations,
    stateUnchanged: true, missingRejected: true,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
