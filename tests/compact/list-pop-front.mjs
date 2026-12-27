import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/list-pop-front.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');

const runtimeDirectory = resolve(runtimeArgument);
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/, `expected pinned Compact 0.38.0 compiler, got ${compilerVersion}`);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0', 'expected pinned Compact runtime 0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(projectRoot, 'tests/compact/ListPopFront.compact');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '749-compact-'));

try {
  const generated = join(scratch, 'generated');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const walletKey = '00'.repeat(32);
  const owner = new Uint8Array(32).fill(7);
  const firstMemo = Uint8Array.from({ length: 128 }, (_, index) => index);
  const secondMemo = Uint8Array.from({ length: 128 }, (_, index) => index + 128);
  const zeroMemo = new Uint8Array(128);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, walletKey));
  const contextFor = (name, state) => runtime.createCircuitContext({
    circuitId: name,
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: walletKey,
    contractState: state,
    privateState: null,
  });
  const invoke = async (name, state, ...args) => {
    const call = await contract.circuits[name](contextFor(name, state), ...args);
    return [call.result, call.context.callContext.currentQueryContext.state];
  };
  const stateBytes = (state) => {
    const contractState = new runtime.ContractState();
    contractState.data = state;
    return Buffer.from(contractState.serialize());
  };
  const expectStandalone = async (state, length, present, value) => {
    const [result] = await invoke('inspectStandalone', state);
    assert.deepEqual(result, [length, present, value]);
  };
  const expectNested = async (state, length, present, value) => {
    const [result] = await invoke('inspectNested', state, owner);
    assert.deepEqual(result, [length, present, value]);
  };
  const ledgerFields = (state) => {
    const fields = state.state.asArray();
    assert.ok(fields, 'expected a two-field contract state array');
    assert.equal(fields.length, 2);
    return fields;
  };
  const nestedEntries = (state) => {
    const nestedMap = ledgerFields(state)[1].asMap();
    assert.ok(nestedMap, 'expected nested ledger field to be a Map');
    return nestedMap.keys().map((key) => nestedMap.get(key).type());
  };

  const [, initializedRoot] = await invoke('initializeStandalone', currentContractState.data);
  const beforeSkippedStandalone = stateBytes(initializedRoot);
  const [, inactiveRoot] = await invoke('popStandalone', initializedRoot, false);
  assert.deepEqual(stateBytes(inactiveRoot), beforeSkippedStandalone,
    'skipped standalone pop changed the returned query state');
  assert.deepEqual(stateBytes(initializedRoot), beforeSkippedStandalone,
    'skipped standalone pop changed the predecessor');
  await expectStandalone(inactiveRoot, 0n, false, 0n);

  const beforeSkippedNested = stateBytes(initializedRoot);
  const [, inactiveAbsentNested] = await invoke('popNested', initializedRoot, owner, false);
  assert.deepEqual(stateBytes(inactiveAbsentNested), beforeSkippedNested,
    'skipped nested pop changed the returned query state');
  assert.deepEqual(stateBytes(initializedRoot), beforeSkippedNested,
    'skipped nested pop changed the predecessor');
  const [absent] = await invoke('hasNested', inactiveAbsentNested, owner);
  assert.equal(absent, false);

  const beforeActiveStandalone = stateBytes(initializedRoot);
  const [, activeEmptyRoot] = await invoke('popStandalone', initializedRoot, true);
  assert.deepEqual(stateBytes(activeEmptyRoot), beforeActiveStandalone,
    'active empty standalone pop changed the state');
  await expectStandalone(activeEmptyRoot, 0n, false, 0n);

  const [, initializedEmpty] = await invoke('initializeNested', activeEmptyRoot, owner);
  assert.deepEqual(nestedEntries(initializedEmpty), ['array']);
  await expectNested(initializedEmpty, 0n, false, zeroMemo);
  const beforeActiveNested = stateBytes(initializedEmpty);
  const [, activeEmptyNested] = await invoke('popNested', initializedEmpty, owner, true);
  assert.deepEqual(stateBytes(activeEmptyNested), beforeActiveNested,
    'active empty nested pop changed the state');
  await expectNested(activeEmptyNested, 0n, false, zeroMemo);
  const beforeRejectedNested = stateBytes(initializedRoot);
  const submitted = contextFor('popNested', initializedRoot);
  await assert.rejects(async () => contract.circuits.popNested(submitted, owner, true), /tried to idx/);
  assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), beforeRejectedNested,
    'absent-owner pop changed the submitted query state');
  assert.deepEqual(stateBytes(initializedRoot), beforeRejectedNested,
    'absent-owner pop changed the predecessor');
  const [ownerAfterRejection] = await invoke('hasNested', initializedRoot, owner);
  assert.equal(ownerAfterRejection, false);

  let [, populated] = await invoke('pushBoth', activeEmptyNested, owner, 5n, firstMemo);
  [, populated] = await invoke('pushBoth', populated, owner, 300n, secondMemo);
  const [, rootPopped] = await invoke('popStandalone', populated, true);
  await expectStandalone(rootPopped, 1n, true, 5n);
  await expectNested(rootPopped, 2n, true, secondMemo);
  const [, nestedPopped] = await invoke('popNested', rootPopped, owner, true);
  await expectStandalone(nestedPopped, 1n, true, 5n);
  await expectNested(nestedPopped, 1n, true, firstMemo);

  console.log('Compact 0.38.0 List.popFront: active empty pops change nothing, guarded calls preserve state, and nonempty pops remove one item');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
