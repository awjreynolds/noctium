import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/record-list-head-maybe.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');

const absoluteRuntimeDirectory = resolve(runtimeDirectory);

const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/,
  `expected pinned Compact 0.38.0 compiler, got ${version}`);
const runtimePackage = JSON.parse(readFileSync(join(absoluteRuntimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0', 'expected pinned Compact runtime 0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(projectRoot, 'tests/compact/RecordListHeadMaybe.compact');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'record-list-head-maybe-'));

try {
  const generated = join(scratch, 'generated');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(absoluteRuntimeDirectory, runtimeLink, 'dir');

  const runtimeUrl = pathToFileURL(join(absoluteRuntimeDirectory, 'dist/index.js')).href;
  const contractUrl = pathToFileURL(join(generated, 'contract/index.js')).href;
  const { ContractState, createCircuitContext, createConstructorContext, dummyContractAddress } = await import(runtimeUrl);
  const { Contract, ledger } = await import(contractUrl);

  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(createConstructorContext(null, wallet));
  const invoke = async (name, state) => {
    const context = createCircuitContext({
      circuitId: name,
      contractAddress: dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet,
      contractState: state,
      privateState: null,
    });
    const call = await contract.circuits[name](context);
    return [call.result, call.context.callContext.currentQueryContext.state];
  };
  const stateBytes = (state) => {
    const snapshot = new ContractState();
    snapshot.data = state;
    return Buffer.from(snapshot.serialize());
  };
  const peek = async (state) => {
    const before = stateBytes(state);
    const [result, returnedState] = await invoke('peek', state);
    assert.deepEqual(stateBytes(state), before, 'peek changed the predecessor state');
    assert.deepEqual(stateBytes(returnedState), before, 'peek returned different ledger bytes');
    return result;
  };

  const initialState = currentContractState.data;
  const empty = await peek(initialState);
  assert.deepEqual(Object.keys(empty), ['is_some', 'value']);
  assert.deepEqual(empty, { is_some: false, value: { first: 0n, second: 0n } });

  const beforeSeed = stateBytes(initialState);
  const [, seededState] = await invoke('seed', initialState);
  assert.notDeepEqual(stateBytes(seededState), beforeSeed, 'seed must change ledger bytes');
  const seededMemo = { first: 17n, second: 23n };
  assert.deepEqual([...ledger(seededState).inbox], [seededMemo]);
  const present = await peek(seededState);
  assert.deepEqual(Object.keys(present), ['is_some', 'value']);
  assert.deepEqual(present, { is_some: true, value: seededMemo });

  const render = ({ is_some, value }) => ({
    is_some,
    value: { first: value.first.toString(), second: value.second.toString() },
  });
  console.log(JSON.stringify({ empty: render(empty), present: render(present) }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
